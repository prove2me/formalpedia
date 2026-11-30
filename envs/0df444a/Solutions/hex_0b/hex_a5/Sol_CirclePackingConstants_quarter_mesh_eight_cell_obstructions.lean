-- Prove2me | solution 1 for CirclePackingConstants.quarter_mesh_eight_cell_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T04:31:09.419934+00:00
-- url     : https://prove2.me/submissions/a21b75d6-f91a-410a-9bc1-d8dd7ace9bdf

import Definitions.hex_6b.hex_35.Def_CirclePackingConstants
import Mathlib.Data.Int.Sqrt
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false

namespace CirclePackingTileIntervals

/-- Integer intervals for a mesh projection. -/
structure Span where
  lo : ℤ
  hi : ℤ
  deriving Repr, DecidableEq, Inhabited

def Span.Holds (r : Span) (z : ℤ) : Prop := r.lo ≤ z ∧ z ≤ r.hi

def Span.diameterAcross (a b : Span) : ℤ := max (a.hi - b.lo) (b.hi - a.lo)

theorem Span.abs_sub_le {a b : Span} {x y : ℤ} (hx : a.Holds x) (hy : b.Holds y) :
    |x-y| ≤ a.diameterAcross b := by
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  apply abs_le.mpr
  constructor <;> unfold diameterAcross <;> omega

/-- A separated pair of centered labels admits an outer estimate on the rotated axes. -/
theorem diagonal_separation (dx dy d : ℤ)
    (h : d^2 < (|dx|+1)^2 + (|dy|+1)^2) :
    2*d^2 < (|dx+dy|+2)^2 + (|dx-dy|+2)^2 := by
  have hx : |2*dx| ≤ |dx+dy| + |dx-dy| := by
    convert abs_add_le (dx+dy) (dx-dy) using 1 <;> congr 1 <;> ring
  have hy : |2*dy| ≤ |dx+dy| + |dx-dy| := by
    simpa only [show 2*dy = (dx+dy)-(dx-dy) by ring] using
      (abs_sub (dx+dy) (dx-dy))
  have hsum : |dx| + |dy| ≤ |dx+dy| + |dx-dy| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℤ) ≤ 2)] at hx hy
    linarith
  nlinarith only [h, hsum, sq_abs dx, sq_abs dy, sq_abs (dx+dy), sq_abs (dx-dy)]

/-- A candidate lower bound for separation on one axis is certified by one squared inequality. -/
theorem projection_gap {u v e p D k : ℤ}
    (he : 0 ≤ e) (hp : |v| ≤ p) (h : D < (|u|+e)^2 + (|v|+e)^2)
    (hk : 0 < k) (hcheck : (k-1+e)^2 + (p+e)^2 ≤ D) : k ≤ |u| := by
  by_contra! hbad
  have hu : |u|+e ≤ k-1+e := by omega
  have hv : |v|+e ≤ p+e := by omega
  have hu2 : (|u|+e)^2 ≤ (k-1+e)^2 := by
    gcongr
  have hv2 : (|v|+e)^2 ≤ (p+e)^2 := by
    gcongr
  omega

/-- A failed orientation leaves a forced bound on both labels. -/
theorem oriented_gap {a b : Span} {x y k : ℤ} (hx : a.Holds x) (hy : b.Holds y)
    (hgap : k ≤ |x-y|) (hwrong : a.hi-b.lo < k) :
    x ≤ b.hi-k ∧ a.lo+k ≤ y := by
  obtain ⟨hxl,hxh⟩ := hx
  obtain ⟨hyl,hyh⟩ := hy
  rcases le_total 0 (x-y) with h | h
  · rw [abs_of_nonneg h] at hgap
    omega
  · rw [abs_of_nonpos h] at hgap
    omega

end CirclePackingTileIntervals

set_option autoImplicit false

namespace CirclePackingTileOctagons
open CirclePackingTileIntervals

abbrev Point := ℤ × ℤ

inductive Axis | x | y | sum | diff deriving DecidableEq, Repr
inductive Direction | pos (axis : Axis) | neg (axis : Axis) deriving DecidableEq, Repr

def Axis.atPoint : Axis → Point → ℤ
  | .x, p => p.1
  | .y, p => p.2
  | .sum, p => p.1+p.2
  | .diff, p => p.1-p.2

def Axis.other : Axis → Axis
  | .x => .y
  | .y => .x
  | .sum => .diff
  | .diff => .sum

def Axis.slack : Axis → ℤ
  | .x | .y => 1
  | .sum | .diff => 2

def Direction.atPoint : Direction → Point → ℤ
  | .pos a, p => a.atPoint p
  | .neg a, p => -a.atPoint p

def Direction.coeff (u : Direction) : Point := (u.atPoint (1,0), u.atPoint (0,1))

theorem Direction.linear (u : Direction) (p : Point) :
    u.atPoint p = u.coeff.1 * p.1 + u.coeff.2 * p.2 := by
  rcases u with a | a <;> cases a <;> simp [coeff,atPoint,Axis.atPoint] <;> ring

structure Box where
  x : Span
  y : Span
  sum : Span
  diff : Span
  deriving DecidableEq, Inhabited, Repr

def Box.span (b : Box) : Axis → Span
  | .x => b.x
  | .y => b.y
  | .sum => b.sum
  | .diff => b.diff

def Box.upper (b : Box) : Direction → ℤ
  | .pos a => (b.span a).hi
  | .neg a => -(b.span a).lo

def Box.holds (b : Box) (p : Point) := ∀ u : Direction, u.atPoint p ≤ b.upper u

theorem Box.holds_span {b : Box} {p : Point} (h : b.holds p) (a : Axis) :
    (b.span a).Holds (a.atPoint p) := by
  have hl := h (.neg a)
  have hr := h (.pos a)
  simp only [Direction.atPoint,Box.upper] at hl hr
  exact ⟨by omega,hr⟩

def Box.change (b : Box) (a : Axis) (r : Span) : Box :=
  match a with
  | .x => {b with x:=r}
  | .y => {b with y:=r}
  | .sum => {b with sum:=r}
  | .diff => {b with diff:=r}

def Box.limit (b : Box) (v : Direction) (t : ℤ) : Box :=
  match v with
  | .pos a => b.change a {(b.span a) with hi:=min (b.span a).hi t}
  | .neg a => b.change a {(b.span a) with lo:=max (b.span a).lo (-t)}

theorem Box.limit_sound {b : Box} {p : Point} {v : Direction} {t : ℤ}
    (hb : b.holds p) (h : v.atPoint p ≤ t) : (b.limit v t).holds p := by
  intro u
  have hbase := hb u
  rcases u with a | a <;> rcases v with c | c <;> cases a <;> cases c <;>
    simp_all [limit,change,upper,span,Direction.atPoint] <;> omega

/-- All within-point projections used by the interval engine are obtained by
adding two signed linear bounds and outward division by one or two. -/
def linearEdit (b : Box) (target left right : Direction) (k t : ℤ) : Box :=
  if 0 < k ∧ k*target.coeff.1 = left.coeff.1+right.coeff.1 ∧
      k*target.coeff.2 = left.coeff.2+right.coeff.2 ∧
      b.upper left+b.upper right < k*(t+1) then b.limit target t else b

theorem linearEdit_sound {b : Box} {p : Point} (hb : b.holds p)
    (target left right : Direction) (k t : ℤ) : (linearEdit b target left right k t).holds p := by
  unfold linearEdit
  split
  next h =>
    obtain ⟨hk,hx,hy,hnum⟩ := h
    apply Box.limit_sound hb
    have he : k * target.atPoint p = left.atPoint p + right.atPoint p := by
      rw [Direction.linear target,Direction.linear left,Direction.linear right]
      linear_combination p.1*hx + p.2*hy
    by_contra! hn
    have hmul : k*(t+1) ≤ k*target.atPoint p :=
      mul_le_mul_of_nonneg_left (by omega) hk.le
    have hleft := hb left
    have hright := hb right
    omega
  next => exact hb

def separated (d : ℤ) (p q : Point) :=
  d^2 < (|p.1-q.1|+1)^2 + (|p.2-q.2|+1)^2

theorem separated_projection {d : ℤ} {p q : Point} (h : separated d p q) (a : Axis) :
    a.slack*d^2 < (|a.atPoint p-a.atPoint q|+a.slack)^2 +
      (|a.other.atPoint p-a.other.atPoint q|+a.slack)^2 := by
  have hd := diagonal_separation (p.1-q.1) (p.2-q.2) d h
  have s : p.1-q.1+(p.2-q.2) = p.1+p.2-(q.1+q.2) := by ring
  have t : p.1-q.1-(p.2-q.2) = p.1-p.2-(q.1-q.2) := by ring
  rw [s,t] at hd
  cases a <;> simp only [Axis.slack,Axis.atPoint,Axis.other,one_mul]
  · exact h
  · simpa only [separated,add_comm] using h
  · exact hd
  · simpa only [add_comm] using hd

/-- A directional cut moves the upper face of the first box and the lower
face of the second when strict separation rules out the opposite ordering. -/
def pairEdit (d : ℤ) (a : Axis) (b c : Box) (g : ℤ) : Box × Box :=
  let e := a.slack
  let p := (b.span a.other).diameterAcross (c.span a.other)
  if 0 < g ∧ (g-1+e)^2 + (p+e)^2 ≤ e*d^2 ∧ (b.span a).hi-(c.span a).lo < g then
    (b.limit (.pos a) ((c.span a).hi-g), c.limit (.neg a) (-((b.span a).lo+g)))
  else (b,c)

theorem pairEdit_sound {d : ℤ} {p q : Point} {b c : Box} (hb : b.holds p) (hc : c.holds q)
    (hs : separated d p q) (a : Axis) (g : ℤ) :
    (pairEdit d a b c g).1.holds p ∧ (pairEdit d a b c g).2.holds q := by
  unfold pairEdit
  dsimp only
  split
  next h =>
    obtain ⟨hg,hnum,hwrong⟩ := h
    have hother := Span.abs_sub_le (Box.holds_span hb a.other) (Box.holds_span hc a.other)
    have he : 0 ≤ a.slack := by cases a <;> decide
    have hd := projection_gap he hother (separated_projection hs a) hg hnum
    obtain ⟨hl,hr⟩ := oriented_gap (Box.holds_span hb a) (Box.holds_span hc a) hd hwrong
    exact ⟨Box.limit_sound hb hl,Box.limit_sound hc (by change -a.atPoint q ≤ -(_+_); omega)⟩
  next => exact ⟨hb,hc⟩

inductive Edit (n : ℕ) where
  | linear (i : Fin n) (target left right : Direction) (k bound : ℤ)
  | pair (i j : Fin n) (axis : Axis) (gap : ℤ)
  deriving Repr

def perform {n : ℕ} (d : ℤ) (s : Vector Box n) : Edit n → Vector Box n
  | .linear i t l r k b => s.set i.val (linearEdit s[i.val] t l r k b) i.isLt
  | .pair i j axis g =>
    if i=j then s else
    let (left,right) := pairEdit d axis s[i.val] s[j.val] g
    (s.set i.val left i.isLt).set j.val right j.isLt

def fits {n : ℕ} (s : Vector Box n) (p : Fin n → Point) :=
  ∀ i : Fin n, (s[i.val]).holds (p i)

def mutuallySeparated {n : ℕ} (d : ℤ) (p : Fin n → Point) :=
  ∀ i j, i ≠ j → separated d (p i) (p j)

theorem perform_sound {n : ℕ} {d : ℤ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (hd : mutuallySeparated d p) (e : Edit n) : fits (perform d s e) p := by
  cases e with
  | linear i t l r k b =>
    intro a
    by_cases he : i=a
    · subst a
      simpa [perform] using linearEdit_sound (hs i) t l r k b
    · have hval : i.val ≠ a.val := fun h => he (Fin.ext h)
      simpa [perform,Vector.getElem_set_ne _ _ hval] using hs a
  | pair i j axis gap =>
    by_cases he : i=j
    · simpa [perform,he] using hs
    · have hij : i.val ≠ j.val := fun h => he (Fin.ext h)
      have hpair := pairEdit_sound (hs i) (hs j) (hd _ _ he) axis gap
      intro a
      by_cases hi : i=a
      · subst a
        simpa [perform,he,Vector.getElem_set_ne _ _ hij.symm] using hpair.1
      · by_cases hj : j=a
        · subst a
          simpa [perform,he] using hpair.2
        · have hivi : i.val ≠ a.val := fun h => hi (Fin.ext h)
          have hivj : j.val ≠ a.val := fun h => hj (Fin.ext h)
          simpa [perform,he,Vector.getElem_set_ne _ _ hivi,Vector.getElem_set_ne _ _ hivj] using hs a

theorem edits_sound {n : ℕ} {d : ℤ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (hd : mutuallySeparated d p) (edits : List (Edit n)) :
    fits (edits.foldl (perform d) s) p := by
  induction edits generalizing s with
  | nil => exact hs
  | cons e es ih => exact ih (perform_sound hs hd e)

def lowerBranch {n : ℕ} (s : Vector Box n) (i : Fin n) (a : Axis) (cut : ℤ) :=
  s.set i.val ((s[i.val]).limit (.pos a) cut) i.isLt

def upperBranch {n : ℕ} (s : Vector Box n) (i : Fin n) (a : Axis) (cut : ℤ) :=
  s.set i.val ((s[i.val]).limit (.neg a) (-(cut+1))) i.isLt

theorem branch_choice {n : ℕ} {s : Vector Box n} {p : Fin n → Point}
    (hs : fits s p) (i : Fin n) (a : Axis) (cut : ℤ) :
    fits (lowerBranch s i a cut) p ∨ fits (upperBranch s i a cut) p := by
  by_cases h : a.atPoint (p i) ≤ cut
  · left
    intro j
    by_cases hj : i=j
    · subst j
      simpa [lowerBranch] using Box.limit_sound (hs i) (v:=.pos a) h
    · have hv : i.val ≠ j.val := fun e => hj (Fin.ext e)
      simpa [lowerBranch,Vector.getElem_set_ne _ _ hv] using hs j
  · right
    intro j
    by_cases hj : i=j
    · subst j
      have hneg : (Direction.neg a).atPoint (p i) ≤ -(cut+1) := by
        change -a.atPoint (p i) ≤ -(cut+1)
        omega
      simpa [upperBranch] using Box.limit_sound (hs i) hneg
    · have hv : i.val ≠ j.val := fun e => hj (Fin.ext e)
      simpa [upperBranch,Vector.getElem_set_ne _ _ hv] using hs j

inductive Trace (n : ℕ) where
  | close (steps : List (Edit n)) (i : Fin n) (a : Axis)
  | branch (steps : List (Edit n)) (i : Fin n) (a : Axis) (cut : ℤ) (left right : Trace n)

def Trace.check {n : ℕ} (d : ℤ) (s : Vector Box n) : Trace n → Bool
  | .close es i a =>
    let b := ((es.foldl (perform d) s)[i.val]).span a
    decide (b.hi < b.lo)
  | .branch es i a cut l r =>
    let t := es.foldl (perform d) s
    l.check d (lowerBranch t i a cut) && r.check d (upperBranch t i a cut)

theorem Trace.sound {n : ℕ} {d : ℤ} {s : Vector Box n} (t : Trace n) (hc : t.check d s = true) :
    ¬ ∃ p : Fin n → Point, fits s p ∧ mutuallySeparated d p := by
  induction t generalizing s with
  | close es i a =>
    rintro ⟨p,hs,hd⟩
    have h := Box.holds_span ((edits_sound hs hd es) i) a
    simp only [check,decide_eq_true_eq] at hc
    obtain ⟨hl,hh⟩ := h
    omega
  | branch es i a cut l r ihl ihr =>
    rintro ⟨p,hs,hd⟩
    simp only [check,Bool.and_eq_true] at hc
    rcases branch_choice (edits_sound hs hd es) i a cut with h | h
    · exact ihl hc.1 ⟨p,h,hd⟩
    · exact ihr hc.2 ⟨p,h,hd⟩

def initialBox (tile : ℤ) (x y : ℤ) : Box :=
  ⟨⟨x,x+tile⟩,⟨y,y+tile⟩,⟨x+y,x+y+2*tile⟩,⟨x-y-tile,x-y+tile⟩⟩

theorem initial_holds {tile x y : ℤ} {p : Point}
    (hx : x ≤ p.1 ∧ p.1 ≤ x+tile) (hy : y ≤ p.2 ∧ p.2 ≤ y+tile) :
    (initialBox tile x y).holds p := by
  intro dir
  obtain ⟨xl,xh⟩ := hx
  obtain ⟨yl,yh⟩ := hy
  rcases dir with a | a <;> cases a <;>
    simp only [Direction.atPoint,Axis.atPoint,initialBox,Box.upper,Box.span] <;> omega

end CirclePackingTileOctagons

set_option autoImplicit false
namespace CirclePackingQuarterTransport
open CirclePackingTileOctagons

def inTile (t p : Point) : Prop :=
  960*t.1 ≤ p.1 ∧ p.1 ≤ 960*(t.1+1) ∧ 960*t.2 ≤ p.2 ∧ p.2 ≤ 960*(t.2+1)

def gridBox (t : Point) : Box :=
  ⟨⟨960*t.1,960*(t.1+1)⟩,⟨960*t.2,960*(t.2+1)⟩,
   ⟨960*(t.1+t.2),960*(t.1+t.2+2)⟩,⟨960*(t.1-t.2-1),960*(t.1-t.2+1)⟩⟩

theorem gridBox_holds {t p : Point} (h : inTile t p) : (gridBox t).holds p := by
  obtain ⟨hx,hX,hy,hY⟩ := h
  rintro (a|a) <;> cases a <;> simp [gridBox, Box.upper, Box.span,
    Direction.atPoint, Axis.atPoint] <;> omega

structure Motion where
  swap : Bool
  flipX : Bool
  flipY : Bool
  dx : ℤ
  dy : ℤ

def unswap (s : Bool) (x y : ℤ) : Point := if s then (y,x) else (x,y)
def undoTile (s : Bool) (u x : ℤ) := if s then u-x else x-u
def undoCoord (s : Bool) (u x : ℤ) := if s then 960*(u+1)-x else x-960*u
def Motion.tile (m : Motion) (t : Point) :=
  unswap m.swap (undoTile m.flipX m.dx t.1) (undoTile m.flipY m.dy t.2)
def Motion.point (m : Motion) (p : Point) :=
  unswap m.swap (undoCoord m.flipX m.dx p.1) (undoCoord m.flipY m.dy p.2)

theorem Motion.tile_sound (m : Motion) {t p : Point} (h : inTile t p) :
    inTile (m.tile t) (m.point p) := by
  obtain ⟨s,rx,ry,u,v⟩ := m
  obtain ⟨hx,hX,hy,hY⟩ := h
  cases s <;> cases rx <;> cases ry <;>
    simp [inTile,Motion.tile,Motion.point,unswap,undoTile,undoCoord] <;> omega

theorem undo_abs (s : Bool) (u x y : ℤ) :
    |undoCoord s u x - undoCoord s u y| = |x-y| := by
  cases s
  · simp [undoCoord]
  · simp only [undoCoord,if_true]
    rw [show 960*(u+1)-x-(960*(u+1)-y) = -(x-y) by ring, abs_neg]

theorem Motion.separation (m : Motion) {p q : Point} {d : ℤ} (h : separated d p q) :
    separated d (m.point p) (m.point q) := by
  obtain ⟨s,rx,ry,u,v⟩ := m
  cases s <;> simp only [separated,Motion.point,unswap,Bool.false_eq_true,
    if_false,if_true,undo_abs] at * <;> omega

def site (i : Fin 16) : Point := (i.val % 4,i.val / 4)

def Realizes (b : BitVec 16) : Prop :=
  ∃ q : Fin 16 → Point, (∀ i, b.getLsbD i.val = true → inTile (site i) (q i)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      separated 1536 (q i) (q j)

theorem forbids_transformed {b mask : BitVec 16} {n : ℕ} {initial : Vector Box n}
    (m : Motion) (indices : Vector (Fin 16) n)
    (distinct : Function.Injective indices.get)
    (marked : ∀ i : Fin n, mask.getLsbD (indices.get i).val = true)
    (boxes : ∀ i : Fin n, initial[i.val] = gridBox (m.tile (site (indices.get i))))
    (exclusion : ¬ ∃ p : Fin n → Point, fits initial p ∧ mutuallySeparated 1536 p)
    (real : Realizes b) : (b &&& mask) ≠ mask := by
  obtain ⟨q,hq,hd⟩ := real
  intro eq
  have hb (i : Fin n) : b.getLsbD (indices.get i).val = true := by
    have hh := congrArg (fun v : BitVec 16 => v.getLsbD (indices.get i).val) eq
    simpa [BitVec.getLsbD_and,marked i] using hh
  apply exclusion
  refine ⟨fun i => m.point (q (indices.get i)), ?_, ?_⟩
  · intro i
    rw [boxes i]
    exact gridBox_holds (m.tile_sound (hq _ (hb i)))
  · intro i j hij
    exact m.separation (hd _ _ (hb i) (hb j) (fun he => hij (distinct he)))

theorem popcount_sum {w : ℕ} (b : BitVec w) :
    b.cpop.toNat = ∑ i : Fin w, (b.getLsbD i.val).toNat := by
  have loop (n : ℕ) : b.cpopNatRec n 0 = ∑ i : Fin n, (b.getLsbD i.val).toNat := by
    induction n with
    | zero => simp [BitVec.cpopNatRec]
    | succ n ih =>
      rw [BitVec.cpopNatRec_succ, Fin.sum_univ_castSucc,
        BitVec.cpopNatRec_eq (acc := 0 + (b.getLsbD n).toNat), ih]
      simp
  rw [BitVec.toNat_cpop,loop]

end CirclePackingQuarterTransport

set_option autoImplicit false
namespace CirclePackingSignedBounds
open CirclePackingTileOctagons CirclePackingTileIntervals

def Upper (p : Point) (u : Direction) (b : ℤ) := u.atPoint p ≤ b

theorem combine {p : Point} {u v : Direction} {l r : ℤ} (t : Direction) (k z : ℤ)
    (left : Upper p u l) (right : Upper p v r)
    (valid : 0< k ∧ k*t.coeff.1=u.coeff.1+v.coeff.1 ∧
      k*t.coeff.2=u.coeff.2+v.coeff.2 ∧ l+r< k*(z+1)) : Upper p t z := by
  obtain ⟨positive,hx,hy,hbound⟩ := valid
  have he : k*t.atPoint p=u.atPoint p+v.atPoint p := by
    rw [Direction.linear t,Direction.linear u,Direction.linear v]
    linear_combination p.1*hx + p.2*hy
  unfold Upper at *
  by_contra! hn
  have hmul : k*(z+1)≤ k*t.atPoint p := mul_le_mul_of_nonneg_left (by omega) positive.le
  omega

theorem order {p q : Point} (a : Axis) (g : ℤ) {u v pl pu ql qu : ℤ}
    (hd : separated 1536 p q)
    (wrongP : Upper p (.pos a) u) (wrongQ : Upper q (.neg a) v)
    (pupp : Upper p (.pos a.other) pu) (plow : Upper p (.neg a.other) pl)
    (qupp : Upper q (.pos a.other) qu) (qlow : Upper q (.neg a.other) ql)
    (valid : 0< g ∧ u+v< g ∧ (g-1+a.slack)^2+(max (pu+ql) (qu+pl)+a.slack)^2 ≤ a.slack*1536^2) :
    g ≤ a.atPoint q-a.atPoint p := by
  obtain ⟨hg,hwrong,hsq⟩ := valid
  simp only [Upper,Direction.atPoint] at wrongP wrongQ pupp plow qupp qlow
  have habs : |a.other.atPoint p-a.other.atPoint q|≤ max (pu+ql) (qu+pl) := by
    apply abs_le.mpr
    omega
  have he : 0≤ a.slack := by cases a <;> decide
  have cut := projection_gap he habs (separated_projection hd a) hg hsq
  rcases le_total (a.atPoint p) (a.atPoint q) with h | h
  · rw [abs_of_nonpos (by omega)] at cut
    omega
  · rw [abs_of_nonneg (by omega)] at cut
    omega

theorem left_bound {p q : Point} {a : Axis} {g b : ℤ} (h : g≤ a.atPoint q-a.atPoint p)
    (hq : Upper q (.pos a) b) : Upper p (.pos a) (b-g) := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem right_bound {p q : Point} {a : Axis} {g b : ℤ} (h : g≤ a.atPoint q-a.atPoint p)
    (hp : Upper p (.neg a) b) : Upper q (.neg a) (b-g) := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem contradiction {p : Point} {a : Axis} {l u : ℤ}
    (hi : Upper p (.pos a) u) (lo : Upper p (.neg a) l) (bad : u+l<0) : False := by
  simp only [Upper,Direction.atPoint] at *
  omega

theorem alternatives (p : Point) (a : Axis) (t : ℤ) :
    Upper p (.pos a) t ∨ Upper p (.neg a) (-(t+1)) := by
  simp only [Upper,Direction.atPoint]
  omega

end CirclePackingSignedBounds

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingSignedBounds CirclePackingTileOctagons

inductive Fact (n : ℕ) where
  | bound (i : Fin n) (u : Direction) (z : ℤ)
  | gap (i j : Fin n) (a : Axis) (g : ℤ)
  | impossible
  deriving DecidableEq, Inhabited

def Fact.Holds {n : ℕ} (p : Fin n → Point) : Fact n → Prop
  | .bound i u z => Upper (p i) u z
  | .gap i j a g => g ≤ a.atPoint (p j)-a.atPoint (p i)
  | .impossible => False

inductive Rule (n : ℕ) where
  | base (i : Fin n) (u : Direction)
  | given (f : Fact n)
  | linear (i : Fin n) (t l r : Direction) (k z L R : ℤ)
  | sep (i j : Fin n) (a : Axis) (g u v pu pl qu ql : ℤ)
  | upper (i j : Fin n) (a : Axis) (g b : ℤ)
  | lower (i j : Fin n) (a : Axis) (g b : ℤ)
  | close (i : Fin n) (a : Axis) (u l : ℤ)

def Rule.conclusion {n : ℕ} (s : Vector Box n) : Rule n → Fact n
  | .base i u => .bound i u (s[i.val].upper u)
  | .given f => f
  | .linear i t _ _ _ z _ _ => .bound i t z
  | .sep i j a g .. => .gap i j a g
  | .upper i _ a g b => .bound i (.pos a) (b-g)
  | .lower _ j a g b => .bound j (.neg a) (b-g)
  | .close .. => .impossible

def Rule.premises {n : ℕ} : Rule n → List (Fact n)
  | .base .. | .given .. => []
  | .linear i _ l r _ _ L R => [.bound i l L,.bound i r R]
  | .sep i j a _ u v pu pl qu ql => [.bound i (.pos a) u,.bound j (.neg a) v,
      .bound i (.pos a.other) pu,.bound i (.neg a.other) pl,
      .bound j (.pos a.other) qu,.bound j (.neg a.other) ql]
  | .upper i j a g b => [.gap i j a g,.bound j (.pos a) b]
  | .lower i j a g b => [.gap i j a g,.bound i (.neg a) b]
  | .close i a u l => [.bound i (.pos a) u,.bound i (.neg a) l]

def Rule.valid {n : ℕ} (h : List (Fact n)) : Rule n → Bool
  | .base .. | .upper .. | .lower .. => true
  | .given f => decide (f ∈ h)
  | .linear _ t l r k z L R => decide (0< k ∧ k*t.coeff.1=l.coeff.1+r.coeff.1 ∧
      k*t.coeff.2=l.coeff.2+r.coeff.2 ∧ L+R< k*(z+1))
  | .sep i j a g u v pu pl qu ql => decide (i≠j ∧ 0< g ∧ u+v< g ∧
      (g-1+a.slack)^2+(max (pu+ql) (qu+pl)+a.slack)^2 ≤ a.slack*1536^2)
  | .close _ _ u l => decide (u+l<0)

theorem Rule.sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    (r : Rule n) (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (v : r.valid extra=true)
    (given : ∀ f ∈ r.premises, f.Holds p) : (r.conclusion s).Holds p := by
  cases r with
  | base i u => exact hs i u
  | given f => exact he _ (of_decide_eq_true v)
  | linear i t l r k z L R =>
    apply combine t k z (l:=L) (r:=R) (u:=l) (v:=r)
    · exact given (.bound i l L) (by simp [premises])
    · exact given (.bound i r R) (by simp [premises])
    · exact of_decide_eq_true v
  | sep i j a g u w pu pl qu ql =>
    obtain ⟨hne,hnum⟩ := of_decide_eq_true v
    apply order a g (hd i j hne) (u:=u) (v:=w) (pu:=pu) (pl:=pl) (qu:=qu) (ql:=ql)
    · exact given (.bound i (.pos a) u) (by simp [premises])
    · exact given (.bound j (.neg a) w) (by simp [premises])
    · exact given (.bound i (.pos a.other) pu) (by simp [premises])
    · exact given (.bound i (.neg a.other) pl) (by simp [premises])
    · exact given (.bound j (.pos a.other) qu) (by simp [premises])
    · exact given (.bound j (.neg a.other) ql) (by simp [premises])
    · exact hnum
  | upper i j a g b =>
    apply left_bound (p:=p i) (q:=p j) (a:=a) (b:=b) (g:=g)
    · exact given (.gap i j a g) (by simp [premises])
    · exact given (.bound j (.pos a) b) (by simp [premises])
  | lower i j a g b =>
    apply right_bound (p:=p i) (q:=p j) (a:=a) (b:=b) (g:=g)
    · exact given (.gap i j a g) (by simp [premises])
    · exact given (.bound i (.neg a) b) (by simp [premises])
  | close i a u l =>
    apply CirclePackingSignedBounds.contradiction (p:=p i) (a:=a) (l:=l) (u:=u)
    · exact given (.bound i (.pos a) u) (by simp [premises])
    · exact given (.bound i (.neg a) l) (by simp [premises])
    · exact of_decide_eq_true v

structure Entry (n : ℕ) where
  rule : Rule n
  refs : List ℕ

def references {n : ℕ} (s : Vector Box n) (ops : Array (Entry n)) (limit : ℕ) :
    List ℕ → List (Fact n) → Bool
  | [],[] => true
  | j::js,f::fs => match ops[j]? with
    | none => false
    | some pre => decide (j< limit) && decide (pre.rule.conclusion s=f) && references s ops limit js fs
  | _,_ => false

theorem references_sound {n : ℕ} {s : Vector Box n} {p : Fin n → Point}
    {ops : Array (Entry n)} {lim : ℕ} (prev : ∀ j < lim, ∀ e, ops[j]?=some e → (e.rule.conclusion s).Holds p)
    {js : List ℕ} {fs : List (Fact n)} (h : references s ops lim js fs = true) :
    ∀ f ∈ fs, f.Holds p := by
  induction js generalizing fs with
  | nil => cases fs <;> simp_all [references]
  | cons j js ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      cases hr : ops[j]? with
      | none => simp [references,hr] at h
      | some e =>
        simp only [references,hr,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with ⟨⟨hj,he⟩,ht⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          rw [←he]
          exact prev j hj e hr
        · exact ih ht _ tail

def accepted {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (ops : Array (Entry n)) (i : ℕ) :=
  match ops[i]? with
  | none => false
  | some e => e.rule.valid extra && references s ops i e.refs e.rule.premises

def verifies {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (ops : Array (Entry n)) (last : ℕ) :=
  (List.range ops.size).all (accepted s extra ops) &&
  match ops[last]? with
  | some e => decide (e.rule.conclusion s = .impossible)
  | none => false

theorem verifies_sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    {ops : Array (Entry n)} {last : ℕ} (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (h : verifies s extra ops last=true) : False := by
  unfold verifies at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨checks,finalCheck⟩ := h
  have sound (i : ℕ) : ∀ e, ops[i]?=some e → (e.rule.conclusion s).Holds p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro e hit
      have ib : i< ops.size := (Array.getElem?_eq_some_iff.mp hit).choose
      have entry := List.all_eq_true.mp checks i (List.mem_range.mpr ib)
      simp only [accepted,hit,Bool.and_eq_true] at entry
      exact e.rule.sound hs hd he entry.1 (references_sound ih entry.2)
  cases hit : ops[last]? with
  | none => simp [hit] at finalCheck
  | some e =>
    simp only [hit,decide_eq_true_eq] at finalCheck
    have valid := sound last e hit
    rw [finalCheck] at valid
    exact valid

end CirclePackingDeductionTable

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingTileOctagons

private def field (v pos bits : ℕ) := (v >>> pos) &&& ((1 <<< bits)-1)
private def ax (v : ℕ) : Axis := match v with | 0=>.x | 1=>.y | 2=>.sum | _=>.diff
private def dir (v : ℕ) : Direction :=
  if (v &&& 1)==0 then .pos (ax (v >>> 1)) else .neg (ax (v >>> 1))
private def signed (v : ℕ) : ℤ :=
  if (v &&& 1)==0 then (v >>> 1 : ℕ) else -((v >>> 1 : ℕ):ℤ)-1

/-- Decode data only. Every resulting arithmetic deduction and its dependencies are checked by `verifies`. -/
def decode {n : ℕ} (hn : 0< n) (v : ℕ) : Entry n :=
  let tag := field v 0 3
  let i : Fin n := ⟨(field v 3 6)%n,Nat.mod_lt _ hn⟩
  let j : Fin n := ⟨(field v 9 6)%n,Nat.mod_lt _ hn⟩
  let a := ax (field v 15 3)
  let t := dir (field v 15 3)
  let z (k : ℕ) := signed (field v (24+16*k) 16)
  let ref (skip k : ℕ) := field v (24+16*(skip+k)) 16
  match tag with
  | 0 => ⟨.base i t,[]⟩
  | 1 => ⟨.given (.bound i t (z 0)),[]⟩
  | 2 => ⟨.linear i t (dir (field v 18 3)) (dir (field v 21 3)) (z 0) (z 1) (z 2) (z 3),[ref 4 0,ref 4 1]⟩
  | 3 => ⟨.sep i j a (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) (z 6),[ref 7 0,ref 7 1,ref 7 2,ref 7 3,ref 7 4,ref 7 5]⟩
  | 4 => ⟨.upper i j a (z 0) (z 1),[ref 2 0,ref 2 1]⟩
  | 5 => ⟨.lower i j a (z 0) (z 1),[ref 2 0,ref 2 1]⟩
  | _ => ⟨.close i a (z 0) (z 1),[ref 2 0,ref 2 1]⟩

end CirclePackingDeductionTable

set_option autoImplicit false
namespace CirclePackingDeductionTable
open CirclePackingTileOctagons

/-- Small literal pages avoid evaluating the entire table when checking one reference. -/
inductive Pages where
  | page (codes : Array ℕ)
  | branch (even odd : Pages)

def Pages.word (p : Pages) (j pos : ℕ) : Option ℕ :=
  match p with
  | .page vals => if j=0 then vals[pos]? else none
  | .branch l r => if j%2=0 then l.word (j/2) pos else r.word (j/2) pos

def Pages.read {n : ℕ} (p : Pages) (hn : 0< n) (index : ℕ) : Option (Entry n) :=
  (p.word (index/16) (index%16)).map (decode hn)

abbrev Reader (n : ℕ) := ℕ → Option (Entry n)

def localRefs {n : ℕ} (s : Vector Box n) (read : Reader n) (limit : ℕ) :
    List ℕ → List (Fact n) → Bool
  | [],[] => true
  | j::js,f::fs => match read j with
    | none => false
    | some e => decide (j< limit) && decide (e.rule.conclusion s=f) && localRefs s read limit js fs
  | _,_ => false

theorem localRefs_sound {n : ℕ} {s : Vector Box n} {p : Fin n → Point} {read : Reader n}
    {lim : ℕ} (prev : ∀ j < lim, ∀ e, read j=some e → (e.rule.conclusion s).Holds p)
    {js : List ℕ} {fs : List (Fact n)} (h : localRefs s read lim js fs=true) :
    ∀ f ∈ fs, f.Holds p := by
  induction js generalizing fs with
  | nil => cases fs <;> simp_all [localRefs]
  | cons j js ih =>
    cases fs with
    | nil => simp
    | cons f fs =>
      cases hr : read j with
      | none => simp [localRefs,hr] at h
      | some e =>
        simp only [localRefs,hr,Bool.and_eq_true,decide_eq_true_eq] at h
        rcases h with ⟨⟨hj,he⟩,ht⟩
        intro z hz
        rcases List.mem_cons.mp hz with eq | tail
        · subst z
          rw [←he]
          exact prev j hj e hr
        · exact ih ht _ tail

def atIndex {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (read : Reader n) (i : ℕ) :=
  match read i with
  | none => false
  | some e => e.rule.valid extra && localRefs s read i e.refs e.rule.premises

def Segment {n : ℕ} (s : Vector Box n) (extra : List (Fact n)) (read : Reader n) (lo hi : ℕ) :=
  ∀ i, lo≤ i → i< hi → atIndex s extra read i=true

theorem segment_of_test {n : ℕ} {s : Vector Box n} {extra : List (Fact n)} {read : Reader n}
    (lo count : ℕ) (h : (List.range count).all (fun k => atIndex s extra read (lo+k))=true) :
    Segment s extra read lo (lo+count) := by
  intro i low high
  have good := List.all_eq_true.mp h (i-lo) (List.mem_range.mpr (by omega))
  rwa [show lo+(i-lo)=i by omega] at good

theorem append_segment {n : ℕ} {s : Vector Box n} {extra : List (Fact n)} {read : Reader n}
    {l m r : ℕ} (a : Segment s extra read l m) (b : Segment s extra read m r) :
    Segment s extra read l r := by
  intro i low high
  by_cases h : i< m
  · exact a i low h
  · exact b i (by omega) high

def closes {n : ℕ} (s : Vector Box n) (read : Reader n) (last : ℕ) : Bool :=
  match read last with
  | some e => decide (e.rule.conclusion s = Fact.impossible (n:=n))
  | none => false

theorem segments_sound {n : ℕ} {p : Fin n → Point} {s : Vector Box n} {extra : List (Fact n)}
    {read : Reader n} {last : ℕ} (hs : fits s p) (hd : mutuallySeparated 1536 p)
    (he : ∀ f ∈ extra, f.Holds p) (checked : Segment s extra read 0 (last+1))
    (finalCheck : closes s read last=true) : False := by
  have sound (i : ℕ) : i≤ last → ∀ e, read i=some e → (e.rule.conclusion s).Holds p := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro small e hit
      have entry := checked i (by omega) (by omega)
      simp only [atIndex,hit,Bool.and_eq_true] at entry
      exact e.rule.sound hs hd he entry.1 (localRefs_sound (fun j hj => ih j hj (by omega)) entry.2)
  cases hit : read last with
  | none => simp [closes,hit] at finalCheck
  | some e =>
    simp only [closes,hit,decide_eq_true_eq] at finalCheck
    have valid := sound last (by omega) e hit
    rw [finalCheck] at valid
    exact valid

end CirclePackingDeductionTable

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000000030E0D
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v5 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v6 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v7 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v8 : Box := ⟨⟨1920,2485⟩,⟨0,722⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v9 : Box := ⟨⟨3275,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v10 : Box := ⟨⟨960,1682⟩,⟨960,1682⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v11 : Box := ⟨⟨2158,2485⟩,⟨1198,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v12 : Box := ⟨⟨3513,3840⟩,⟨1198,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v13 : Box := ⟨⟨0,722⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v14 : Box := ⟨⟨1198,1920⟩,⟨2158,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v15 : Box := ⟨⟨1920,2386⟩,⟨0,493⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v16 : Box := ⟨⟨3374,3840⟩,⟨0,493⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v17 : Box := ⟨⟨960,1287⟩,⟨960,1682⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v18 : Box := ⟨⟨2158,2386⟩,⟨1427,1908⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v19 : Box := ⟨⟨3612,3840⟩,⟨1427,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v20 : Box := ⟨⟨0,693⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v21 : Box := ⟨⟨1198,1891⟩,⟨2399,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v22 : Box := ⟨⟨0,960⟩,⟨0,846⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v23 : Box := ⟨⟨1920,2386⟩,⟨0,445⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v24 : Box := ⟨⟨3374,3840⟩,⟨0,457⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v25 : Box := ⟨⟨960,1179⟩,⟨960,1340⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v26 : Box := ⟨⟨2167,2371⟩,⟨1528,1908⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v27 : Box := ⟨⟨3636,3840⟩,⟨1463,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v28 : Box := ⟨⟨0,693⟩,⟨1943,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v29 : Box := ⟨⟨1198,1644⟩,⟨2399,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v30 : Box := ⟨⟨0,430⟩,⟨0,357⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v31 : Box := ⟨⟨1920,2374⟩,⟨0,445⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v32 : Box := ⟨⟨3386,3840⟩,⟨0,453⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v33 : Box := ⟨⟨960,1133⟩,⟨983,1286⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v34 : Box := ⟨⟨2198,2371⟩,⟨1587,1890⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v35 : Box := ⟨⟨3636,3840⟩,⟨1467,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v36 : Box := ⟨⟨0,428⟩,⟨1943,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v37 : Box := ⟨⟨1216,1644⟩,⟨2518,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v38 : Box := ⟨⟨0,295⟩,⟨0,250⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v39 : Box := ⟨⟨960,1070⟩,⟨1036,1286⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v40 : Box := ⟨⟨2254,2364⟩,⟨1587,1861⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v41 : Box := ⟨⟨3674,3840⟩,⟨1467,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v42 : Box := ⟨⟨0,266⟩,⟨2019,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v43 : Box := ⟨⟨1271,1537⟩,⟨2606,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v44 : Box := ⟨⟨0,167⟩,⟨0,140⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v45 : Box := ⟨⟨960,1070⟩,⟨1101,1241⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v46 : Box := ⟨⟨2254,2356⟩,⟨1656,1794⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v47 : Box := ⟨⟨3738,3840⟩,⟨1467,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v48 : Box := ⟨⟨0,87⟩,⟨2137,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v49 : Box := ⟨⟨1343,1430⟩,⟨2742,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v50 : Box := ⟨⟨960,986⟩,⟨1101,1156⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v51 : Box := ⟨⟨2373,2340⟩,⟨1742,1794⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v52 : Box := ⟨⟨3830,3840⟩,⟨1467,1519⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v53 : Box := ⟨⟨1343,1310⟩,⟨2742,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
def initial : Vector Box 8 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7],rfl⟩
private def e1 : List (Edit 8) := [.pair 1 2 .x 1198,.pair 1 4 .y 1198,.pair 3 4 .x 1198,.pair 2 5 .y 1198,.pair 4 5 .x 1355,.pair 3 7 .y 1198,.pair 6 7 .x 1198,.pair 1 2 .x 1355]
private def s1 : Vector Box 8 := ⟨#[v0,v8,v9,v10,v11,v12,v13,v14],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 8) := [.pair 1 4 .y 1427,.pair 3 4 .x 1198,.pair 2 5 .y 1427,.pair 4 5 .x 1454,.pair 7 4 .x 495,.pair 4 7 .y 972,.pair 6 7 .x 1198,.pair 1 2 .x 1454]
private def s2 : Vector Box 8 := ⟨#[v0,v15,v16,v17,v18,v19,v20,v21],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 8) := [.pair 0 3 .y 836,.pair 1 4 .y 1463,.pair 3 4 .x 1207,.pair 3 4 .y 568,.pair 2 5 .y 1463,.pair 4 5 .x 1469,.pair 3 6 .y 983,.pair 7 4 .x 727]
private def s3 : Vector Box 8 := ⟨#[v22,v23,v24,v25,v26,v27,v28,v29],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
private def e4 : List (Edit 8) := [.pair 4 7 .y 990,.pair 6 7 .x 1216,.pair 1 2 .x 1466,.pair 0 3 .x 749,.pair 0 3 .y 983,.pair 3 4 .x 1238,.pair 3 4 .y 604,.pair 2 5 .y 1467]
private def s4 : Vector Box 8 := ⟨#[v30,v31,v32,v33,v34,v35,v36,v37],rfl⟩
private theorem c4 : e4.foldl (perform 1536) s3 = s4 := by decide +kernel
private def e5 : List (Edit 8) := [.pair 4 5 .x 1476,.pair 3 6 .y 1036,.pair 7 4 .x 827,.pair 4 7 .y 1019,.pair 6 7 .x 1271,.pair 0 3 .x 838,.pair 0 3 .y 1036,.pair 3 4 .x 1294]
private def s5 : Vector Box 8 := ⟨#[v38,v31,v32,v39,v40,v41,v42,v43],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private def e6 : List (Edit 8) := [.pair 3 4 .y 620,.pair 4 5 .x 1484,.pair 3 6 .y 1101,.pair 7 4 .x 926,.pair 4 7 .y 1086,.pair 6 7 .x 1343,.pair 0 3 .x 903,.pair 0 3 .y 1101]
private def s6 : Vector Box 8 := ⟨#[v44,v31,v32,v45,v46,v47,v48,v49],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def e7 : List (Edit 8) := [.pair 3 4 .x 1370,.pair 3 4 .y 638,.pair 4 5 .x 1500,.pair 5 4 .y 275,.pair 7 4 .x 1030]
private def s7 : Vector Box 8 := ⟨#[v44,v31,v32,v50,v51,v52,v48,v53],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 8 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have h4 := edits_sound h3 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have inv : ((s7[4]).span .x).hi < ((s7[4]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h7 4) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000000030E0D

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C000000000006090F
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v4 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v5 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v6 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v7 : Box := ⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v8 : Box := ⟨⟨0,484⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v9 : Box := ⟨⟨1198,1444⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v10 : Box := ⟨⟨2396,2642⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v11 : Box := ⟨⟨3594,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v12 : Box := ⟨⟨0,960⟩,⟨1198,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v13 : Box := ⟨⟨2880,3840⟩,⟨1198,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v14 : Box := ⟨⟨960,1682⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v15 : Box := ⟨⟨2158,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v16 : Box := ⟨⟨0,246⟩,⟨0,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v17 : Box := ⟨⟨2396,2642⟩,⟨0,960⟩,⟨1920,2999⟩,⟨960,2880⟩⟩
private def v18 : Box := ⟨⟨1198,1287⟩,⟨836,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v19 : Box := ⟨⟨2396,2485⟩,⟨0,124⟩,⟨1920,2999⟩,⟨960,2880⟩⟩
private def v20 : Box := ⟨⟨3751,3840⟩,⟨520,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v21 : Box := ⟨⟨2880,3211⟩,⟨1718,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v22 : Box := ⟨⟨960,1682⟩,⟨2293,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v23 : Box := ⟨⟨3161,3211⟩,⟨1718,1763⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v24 : Box := ⟨⟨3576,1682⟩,⟨2293,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v25 : Box := ⟨⟨2158,264⟩,⟨2835,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v26 : Box := ⟨⟨2396,2642⟩,⟨0,960⟩,⟨3000,3840⟩,⟨960,2880⟩⟩
private def v27 : Box := ⟨⟨0,89⟩,⟨520,722⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v28 : Box := ⟨⟨1355,1444⟩,⟨0,124⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v29 : Box := ⟨⟨2553,2642⟩,⟨836,960⟩,⟨3000,3840⟩,⟨960,2880⟩⟩
private def v30 : Box := ⟨⟨3594,3840⟩,⟨0,440⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v31 : Box := ⟨⟨2158,2880⟩,⟨1977,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v32 : Box := ⟨⟨629,679⟩,⟨1718,1763⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v33 : Box := ⟨⟨3576,1682⟩,⟨2835,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v34 : Box := ⟨⟨2158,264⟩,⟨2293,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
def initial : Vector Box 8 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7],rfl⟩
private def e1 : List (Edit 8) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 2 3 .x 1198,.pair 0 4 .y 1198,.pair 3 5 .y 1198,.pair 6 7 .x 1198,.pair 0 1 .x 1198,.pair 1 2 .x 1198]
private def s1 : Vector Box 8 := ⟨#[v8,v9,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 8) := [.pair 0 1 .x 1198]
private def s2 : Vector Box 8 := ⟨#[v16,v9,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def b3 : Vector Box 8 := ⟨#[v16,v9,v17,v11,v12,v13,v14,v15],rfl⟩
private theorem bc3 : lowerBranch s2 2 .sum 2999 = b3 := by decide +kernel
private def e4 : List (Edit 8) := [.linear 2 (.pos .y) (.neg .x) (.pos .sum) 1 603,.pair 2 3 .x 1355,.pair 1 2 .x 1198,.pair 2 1 .y 836,.pair 2 3 .y 520,.pair 5 3 .x 629,.pair 3 5 .y 1198,.pair 1 6 .y 1457]
private def s4 : Vector Box 8 := ⟨#[v16,v18,v19,v20,v12,v21,v22,v15],rfl⟩
private theorem c4 : e4.foldl (perform 1536) b3 = s4 := by decide +kernel
private def e5 : List (Edit 8) := [.pair 7 5 .x 1003,.pair 5 7 .y 1117,.pair 7 6 .x 1418]
private def s5 : Vector Box 8 := ⟨#[v16,v18,v19,v20,v12,v23,v24,v25],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private theorem n3 : ¬ ∃ p : Fin 8 → Point, fits b3 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h4 := edits_sound h0 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have inv : ((s5[6]).span .x).hi < ((s5[6]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h5 6) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b6 : Vector Box 8 := ⟨#[v16,v9,v26,v11,v12,v13,v14,v15],rfl⟩
private theorem bc6 : upperBranch s2 2 .sum 2999 = b6 := by decide +kernel
private def e7 : List (Edit 8) := [.linear 2 (.neg .y) (.pos .x) (.neg .sum) 1 (-358),.pair 3 2 .y 520,.pair 2 7 .y 1457,.pair 1 2 .y 520,.pair 0 1 .x 1355,.pair 1 0 .y 520,.pair 1 2 .x 1198,.pair 1 2 .y 836]
private def s7 : Vector Box 8 := ⟨#[v27,v28,v29,v30,v12,v13,v14,v31],rfl⟩
private theorem c7 : e7.foldl (perform 1536) b6 = s7 := by decide +kernel
private def e8 : List (Edit 8) := [.pair 0 4 .x 629,.pair 0 4 .y 1198,.pair 4 6 .x 1003,.pair 4 6 .y 1117,.pair 2 7 .y 1457,.pair 7 6 .x 1418]
private def s8 : Vector Box 8 := ⟨#[v27,v28,v29,v30,v32,v13,v33,v34],rfl⟩
private theorem c8 : e8.foldl (perform 1536) s7 = s8 := by decide +kernel
private theorem n6 : ¬ ∃ p : Fin 8 → Point, fits b6 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h7 := edits_sound h0 hd e7
  rw [c7] at h7
  have h8 := edits_sound h7 hd e8
  rw [c8] at h8
  have inv : ((s8[6]).span .x).hi < ((s8[6]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h8 6) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
theorem impossible : ¬ ∃ p : Fin 8 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  rcases branch_choice h2 2 .sum 2999 with hb | hb
  · rw [bc3] at hb
    exact n3 ⟨p,hb,hd⟩
  · rw [bc6] at hb
    exact n6 ⟨p,hb,hd⟩
end CirclePackingQuarter.C000000000006090F

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C000000000103050E
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 8 := ⟨#[⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩,⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩,⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x0,0x8008,0x10000,0x18000,0x10008,0x18008,0x50004000300020001000000000780000007800eff0f00095c000203,0x8,0x700061680095c000204,0x8000,0x90006077f095c000205,0x8010,0x10010,0x18010,0xd000c00050004000b00070000078000000780167f1680095c00040b,0x10]
private def page1 : Pages := .page #[0x3006d002200720009006b000004c6077f09a4077f04c6072200001b,0x79008009a4072200001c,0x1c0081000900790022006d00000282077f09a4077f04c60722008603,0x72008209a40722008604,0x4400760043007d0070007e077f0f4c077f0e6a032902b90f0e01801b,0x7700840a860f0e01801c,0x7f008409a40f0e01801d,0x1e0037001c0081007300720000046a00000282127f09a40b26008a1b,0x30008714a40b26008a1c,0x220087077f0b26008a1d,0x2d002c001e003700750030000007800000046a1bdb14a4095c008e2b,0x89008a12a5095c008e2d,0x830079028209a40c260002420002,0x30079000009a409a40002630002,0x5001700030083007a00790000046a00000282127f09a40b26000203,0x10008e14a40b26000204]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x35003f0b480410008604,0x30018,0x38000,0x28018,0x28000,0x4400390043003b00420041077f12c8077f12c8000000000ca801801b,0x3a00450b480ca801801c,0x3c00450b480ca801801d,0x1e0037001c003e002300350000046a0000073810db0b480994008a1b,0x30004814a40994008a1c,0x220048077f0994008a1d,0x2d002c001e003700310030000007800000046a1a3714a4095c008e2b,0x4a004b1113095c008e2d,0x40003307380b4812800002420002,0x5001700030040000a00330000046a0000073810db0b480994000203,0x10004e14a40994000204]
private def page4 : Pages := .page #[0x300a900aa0088000900a7000001060877097e077f012a075400001b,0xb600c00850075400001c,0x1c00c1000900b600aa00a9000000fc077f08500877010608a4008603,0x8800c2097e08a4008604,0x300c2000008a4008605,0x4400b300be00bd00a200bf077f098408770aa806f1074d10a801801b,0xb400c5087e10a801801c,0x9500c5097e10a801801d,0x1e00b1001c00c100af008800000180000000fc139d097e0be6008a1b,0x3000c814a40be6008a1c,0xc400c808a30be6008a1d,0x500bb000300c300b700b600000324000000da12d308500b94000203,0xa300cb13a40b94000204,0x900cb077f0b94000205,0xc600c9082908be00940002c8001a,0x300c300c400c9000900ce000000da08a308be077f0094083600001b]
private def page5 : Pages := .branch page3 page4
private def page6 : Pages := .branch page2 page5
private def page7 : Pages := .page #[0x10028,0x20001f1680095c008a1c,0x18018,0x22001f077f095c008a1d,0x8030,0x10030,0x18030,0x260025002300200024001d0eff168010db1680077f0780095c000c2b,0x30,0x2800270f00095c000c2c,0x1e00270000095c000c2d,0x18038,0x38,0x8038,0x2d002c001e0029002b002000000780000005a4167f1680095c008e2b,0x10038]
private def page8 : Pages := .page #[0x44009d0043009f009c009b077f0ba8077f0ba806cf06a9107001801b,0x9e00a0097e107001801c,0x9500a0097e107001801d,0x13a4000009,0x50017000300990090008f0000046a0000022a12a5097e0b26000203,0xa300a413a40b26000204,0x3009900220088000900970000022a077f097e077f022a075400001b,0xa500a6087e075400001c,0x1c00a7000900a5002200990000012a077f087e077f022a0878008603,0x8800a8097e0878008604,0x300a800000878008605,0x140013009000a3001800170eff168012a513a40a95046a0b1000880b,0x1600ab0f000b1000880c,0x500ab00000b1000880d,0x1e0037001c00a7008900880000046a0000012a12a5097e0b26008a1b,0xaa00ae08770b26008a1d]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .page #[0x5e005f119d095c008e2d,0x58004f06700b1011800002420002,0x3004f00000b100b100002630002,0x50017000300580050004f0000046a0000067011130b100a1e000203,0x10006314a40a1e000204,0x90063077f0a1e000205,0xd000c0005001700520010000007800000046a1a6f14a4095c00040b,0x650066119d095c00040d,0x5d00560a86067010f6000242001a,0x5d001c0a8600000a86000247801a,0x300580022005d0009005600000670077f0a86077f067005c000001b,0x64006a0a8605c000001c,0x1c006b0009006400220058000004c6077f0a86077f067005c0008603,0x5d006c0a8605c0008604,0x44006100430068005b005a077f1180077f10f601d5019d0db001801b,0x62006e0b100db001801c]
private def page11 : Pages := .branch page9 page10
private def page12 : Pages := .branch page6 page11
private def page13 : Pages := .page #[0xf000e1e00095c00040c,0xa000e10db095c00040d,0x18020,0x20,0x8020,0x140013000a0010001200040eff168010db14a4077f07800a9600880b,0x10020,0x1600150f000a9600880c,0x5001500000a9600880d,0x10018,0x18028,0x18,0x8018,0x28,0x8028,0x1e001d001c001b001a001900000780000007800eff0f00095c008a1b]
private def page14 : Pages := .page #[0x9008e077f0b26000205,0xd000c00050017007c0010000007800000046a1bdb14a4095c00040b,0x90009112a5095c00040d,0x880081097e02820c00000242001a,0x220081077f028204fd000263001a,0x88001c097e0000097e000247801a,0x30083002200880009008100000282077f097e077f0282075400001b,0x8f0096097e075400001c,0x1c00970009008f002200830000022a077f097e077f02820754008603,0x880098097e0754008604,0x44008c0043009300860094077f0c26077f0c00056904fd104e01801b,0x8d009a09a4104e01801c,0x95009a097e104e01801d,0x99008f022a097e0ba80002420002,0x3008f0000097e097e0002630002,0x880097097e022a0ba8000242001a]
private def page15 : Pages := .branch page13 page14
private def page16 : Pages := .page #[0x9004e077f0994000205,0xd000c0005001700110010000007800000046a1a3714a4095c00040b,0x5000511113095c00040d,0x49003e0b1007381248000242001a,0x49001c0b1000000b10000247801a,0x30040002200490009003e00000738077f0b10077f073804a000001b,0x4f00550b1004a000001c,0x1c00560009004f0022004000000670077f0b10077f073804a0008603,0x4900570b1004a0008604,0x44004d0043005300470046077f1280077f1248015f015f0ce601801b,0x3a00590b480ce601801c,0x5400590b100ce601801d,0x1e0037001c0056004a00490000046a0000067011130b100a1e008a1b,0x30005c14a40a1e008a1c,0x22005c077f0a1e008a1d,0x2d002c001e0037004c0030000007800000046a1a6f14a4095c008e2b]
private def page17 : Pages := .page #[0xcc00cf0810083600001c,0x1c00cf0000083600001d,0xd100cc08350810000006]
private def page18 : Pages := .branch page16 page17
private def page19 : Pages := .branch page15 page18
private def page20 : Pages := .page #[0x2f002e1e00095c008e2c,0x23002e10db095c008e2d,0x5001700030002000a00080000046a0000078010db0d24095c000203,0x10003214a4095c000204,0x1e0029001c001b00230021000005a40000078010db0d24095c008a1b,0x30003414a4095c008a1c,0x26002500230030002a00290eff168010db14a4095b05a40a96000c2b,0x2800360f000a96000c2c,0x1e003600000a96000c2d,0x2003307800b4812c80002420002,0x3003300000b480b480002630002,0x35001b0b48078012c8000242001a,0x35001c0b4800000b48000247801a,0x30002002200350009001b00000780077f0b48077f0780041000001b,0x33003d0b48041000001c,0x1c003e000900330022000200000738077f0b48077f07800410008603]
private def page21 : Pages := .page #[0x8b002f00af0030002d00371c011e00139d14a40000046a0600000e2b,0x2c00b007800600000e2c,0x1e00b000000600000e2d,0xa900a50106087e09840002420002,0x300a50000087e087e0002630002,0x500ac000300a9009000a5000003f00000010612a5087e0b54000203,0xa300b513a40b54000204,0x900b5077f0b54000205,0xd000c000500ac009200a300000780000003f01c0113a4095c00040b,0xb700b812d3095c00040d,0xb9000f00b700a3000d00ac1c2f1e0012d313a4000003f0045c00840b,0xc00ba0780045c00840c,0x500ba0000045c00840d,0x8800a7097e012a0aa8000242001a,0xaa001c087700000877000266801a,0xaa00a70877012a074d000263001a]
private def page22 : Pages := .branch page20 page21
private def page23 : Pages := .page #[0x69006e0a860db001801d,0x1e0037001c006b005e005d0000046a000004c6119d0a860b00008a1b,0x30007114a40b00008a1c,0x220071077f0b00008a1d,0x2d002c001e003700600030000007800000046a1af914a4095c008e2b,0x730074127f095c008e2d,0x6d006404c60a860f4c0002420002,0x3006400000a860a860002630002,0x500170003006d006500640000046a000004c6119d0a860b00000203,0x10007814a40b00000204,0x90078077f0b00000205,0xd000c0005001700670010000007800000046a1af914a4095c00040b,0x7a007b127f095c00040d,0x72006b09a404c60e6a000242001a,0x22006b077f04c602b9000263001a,0x72001c09a4000009a4000247801a]
private def page24 : Pages := .branch page22 page23
private def page25 : Pages := .branch page19 page24
private def page26 : Pages := .branch page12 page25
private def data1 : Reader 8 := page26.read (by decide)
private def assumptions1 : List (Fact 8) := [(.bound 1 (.pos .x) 2514)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 211 := segment_of_test 192 19 (by decide +kernel)
private theorem leaf1 (p : Fin 8 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .x) 2514) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=210) hs hd ?_ (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 (append_segment part1_144 part1_192))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
private def page27 : Pages := .page #[0xf500ff1431095c008e2d,0xfe002c00fb0028010000e206e707800b1d0f001d8d152c08da008e33,0x2f01011e0008da008e34,0x500e8000300ee00e400bc000000de00000076140108bc0bf6000203,0x10010314a40bf6000204,0xec010308450bf6000205,0xe9000c000500e800e6001006a10780000000de1d5d14a4095c00040b,0x1050106143b095c00040d,0x107000f0105001000e900e81d971e00143b14a406a100de06f600840b,0xc0108078006f600840c,0x50108000006f600840d,0x300ee00c300f400ec00eb00000076083708aa08450076084a00001b,0x104010b08ae084a00001c,0x1c010b0000084a00001d,0x1c010c010d010400c300ee00000064084908ae083700760846008603,0xf4010e08aa0846008604]
private def page28 : Pages := .branch page0 page27
private def page29 : Pages := .branch page28 page1
private def page30 : Pages := .page #[0x136013e0bb70804008c25,0x1400126013a0030011f012113bb145e144714a40bb500820bf6000c2b,0x13c01410c540bf6000c2c,0x1e014100000bf6000c2d,0x124002f013a0030012201421d9d1e00144714a406fd005e0706000e2b,0x1e014400000706000e2d,0x145002c001e014201240030070507800000005e1d9d14a4095c008e2b,0x13a01461447095c008e2d,0x14001260147002f0143002c13bb145e1da31e000bf507800632000c3b,0x13c01480c540632000c3c,0x145014807050632000c3d,0x14a013c0d370c54000036]
private def page31 : Pages := .branch page3 page30
private def page32 : Pages := .page #[0xbc00bf08bc075400001c,0x1c00c0000900bc00b100b000000168077f08bc081901640838008603,0x8800c1097e0838008604,0x300c100000838008605,0x4400b900be00bd00a200a1077f0a3c08190b0206f106f1109601801b,0xba00c408d8109601801c,0x9500c4097e109601801d,0x1e00b5001c00c000b300880000023000000168133f097e0bcc008a1b,0x3000c714a40bcc008a1c,0xc300c708370bcc008a1d,0xb8002f00c9003000b600b51c9b1e00140314a4054f023006a4000e2b,0x2c00ca078006a4000e2c,0x1e00ca000006a4000e2d,0xcc002c001e00cb00b8003006a30780000000dc1c9b14a4095c008e2b,0xc900cd1403095c008e2d,0xcc002c0038002800ce002506a307800a950f001d5f1680089a008e33]
private def page33 : Pages := .branch page31 page32
private def page34 : Pages := .branch page29 page33
private def page35 : Pages := .page #[0x100002f0117003000fe00fd1d8d1e00144114a406e7009806fe000e2b,0x2c0120078006fe000e2c,0x1e0120000006fe000e2d,0x122002c001e01210100003006fd0780000000821d8d14a4095c008e2b,0x11701231441095c008e2d,0x122002c011f01190124010206fd07800bb50e221d9d152609a2008e33,0x2f01251e0009a2008e34,0x501090003010f010501040000008a00000064143b08ae0bfc000203,0x10012714a40bfc000204,0x10d012708490bfc000205,0x10a000c000501090107001006f507800000008a1d9714a4095c00040b,0x129012a1445095c00040d,0x12b000f01290010010a01091da11e00144514a406f5008a070400840b,0xc012c0780070400840c,0x5012c0000070400840d,0x3010f01100116010d010c00000064084508a808490064084c00001b]
private def page36 : Pages := .branch page7 page35
private def page37 : Pages := .page #[0x44009d0043009f009c009b077f0ba8077f0ba806cf06a9107001801b,0x9e00a0097e107001801c,0x9500a0097e107001801d,0x13a5008009,0xd000c0005001700920010000007800000046a1c0114a4095c00040b,0xa300a413a5095c00040d,0xa5000f00a30010000d00171d011e0013a514a40000046a060e00840b,0xc00a60780060e00840c,0x500a60000060e00840d,0xa8000c0018001600a50013060d07800a950f001d01168007fc000423,0xf00a91e0007fc000424,0x500a70003009900a3008f000001720000022a13a5097e0bcc000203,0x1000ab14a40bcc000204,0x3009900220088000900970000022a077f097e077f022a075400001b,0xac00ad08d8075400001c,0x1c00ae000900ac0022009900000184077f08d8077f022a081a008603]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .page #[0xd900df142d095c008e2d,0xde002c0038002800e000d006e107800a950f001d89156608d4008e33,0x2f00e11e0008d4008e34,0x500a7000300d600a300bc00000172000000a013a508bc0be8000203,0xd400e308190be8000205,0xa8000c000500a700a50010060d0780000001721d0114a4095c00040b,0xe400e51401095c00040d,0xe6000f00e4001000a800a71d5d1e00140114a4060d017206a200840b,0xc00e7078006a200840c,0x500e7000006a200840d,0x300d600c300d800d400d3000000a0083708ae081900a2084600001b,0xbc00ea08bc084600001c,0x1c00ea0000084600001d,0x1c00eb00ec00bc00c300d600000076084508bc083700a00838008603,0xd800ed08ae0838008604,0xdb00aa00e40010001800e80fc51604140114a40a9500de0af600880b]
private def page40 : Pages := .branch page10 page39
private def page41 : Pages := .branch page38 page40
private def page42 : Pages := .branch page34 page41
private def page43 : Pages := .page #[0x3010e00000846008605,0xf700f20105001000f0010910df1568143b14a40af5008a0b6400880b,0x5011100000b6400880d,0x10a000c01120016010700f206f507800b630f001d97156808e6000423,0xf01131e0008e6000424,0x1e00fd001c010c00f500f40000009800000064143108aa0bfc008a1b,0x30011514a40bfc008a1c,0x110011508450bfc008a1d,0x112001600f9010200f700280b630f001021152610df0f0006f8000833,0x1140118151a06f8000834,0xfb01180b1d06f8000835,0xfb0119011a011400f900160b1d0e221215151a10210f0006a4008c23,0x102011b152606a4008c24,0x112011b0b6306a4008c25,0x11d01020117003000fb00fd12071526144114a40b1d00980bb6000c2b,0x1e011e00000bb6000c2d]
private def page44 : Pages := .branch page13 page43
private def page45 : Pages := .branch page44 page14
private def page46 : Pages := .page #[0x2f00cf1e00089a008e34,0xc500c807bd08d8011a0002c8001a,0x300c200c300c8000900d100000146083708d8077f011a081a00001b,0xbc00d208bc081a00001c,0x1c00d20000081a00001d,0x1c00d300d400bc00c300c2000000a2081908bc083701460838008603,0xc800d508d80838008604,0x1e00cb001c00d300c900c8000000dc000000a2140308d80bf6008a1b,0x3000d714a40bf6008a1c,0xc300d708370bf6008a1d,0x180016002600d0001400280a950f000eff15660eff0f000530000833,0x3800da0a950530000835,0xce002f00d9003000cc00cb1d5f1e00142d14a406a300dc06e2000e2b,0x2c00dc078006e2000e2c,0x1e00dc000006e2000e2d,0xde002c001e00dd00ce003006e107800000009e1d5f14a4095c008e2b]
private def page47 : Pages := .branch page16 page46
private def page48 : Pages := .branch page45 page47
private def page49 : Pages := .page #[0x128012f08a8084c00001c,0x1c012f0000084c00001d,0x1c0130013101280110010f0000005c084b08a808450064084c008603,0x116013208a8084c008604,0x301320000084c008605,0x11a0114012900100112012d1215151a144514a40b63007c0bb800880b,0x5013500000bb800880d,0x12e000c0136011c012b0114070307800bb70e821da1151a095e000423,0xf01371e00095e000424,0x1e0121001c013001170116000000820000005c144108a80bfc008a1b,0x1340139084b0bfc008a1d,0x136011c011d0126011a01190bb70e821207145e12150e22084e000833,0x138013b14a2084e000834,0x11f013b0bb5084e000835,0x11f013c013d0138011d011c0bb50c54140314a212070e820804008c23,0x126013e145e0804008c24]
private def page50 : Pages := .branch page20 page49
private def page51 : Pages := .page #[0x8800af097e081a008604,0x300af0000081a008605,0x1e0037001c00ae008900880000046a0000018412a5097e0b26008a1b,0xb100b208190b26008a1d,0x8b002f00b30030002d00371c011e00133f14a40000046a0550000e2b,0x2c00b407800550000e2c,0x1e00b400000550000e2d,0xb6002c001e00b5008b0030054f0780000002301c0114a4095c008e2b,0xb300b7133f095c008e2d,0xb000ac016408d80a3c0002420002,0x300ac000008d808d80002630002,0x500a7000300b000a300ac000001720000016413a508d80be8000203,0x1000bb14a40be8000204,0x8800ae097e01840b02000242001a,0xb1001c081900000819000266801a,0x300b000b10088000900ae000001640819097e077f0184075400001b]
private def page52 : Pages := .branch page50 page51
private def page53 : Pages := .page #[0x500ef00000af600880d,0xe9000c00f0001600e600aa06a107800af50f001d5d16040898000423,0xf00f11e000898000424,0x1e00dd001c00eb00d900d80000009e00000076142d08ae0bfa008a1b,0x3000f314a40bfa008a1c,0xc300f308370bfa008a1d,0xf00016002600e200db00280af50f000eff152c0fc50f00064a000833,0x3800f60a95064a000835,0x38002800f700f2002600160a950f0010df15680eff0f00052c008c23,0xf000f80af5052c008c25,0xf900e200f50030003800dd1021152c143114a40a95009e0b1e000c2b,0x1e00fa00000b1e000c2d,0xe0002f00f5003000de00dd1d891e00143114a406e1009e06e8000e2b,0x2c00fc078006e8000e2c,0x1e00fc000006e8000e2d,0xfe002c001e00fd00e0003006e70780000000981d8914a4095c008e2b]
private def page54 : Pages := .branch page23 page53
private def page55 : Pages := .branch page52 page54
private def page56 : Pages := .branch page48 page55
private def page57 : Pages := .branch page42 page56
private def data2 : Reader 8 := page57.read (by decide)
private def assumptions2 : List (Fact 8) := [(.bound 1 (.neg .x) (-2515))]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part2_144 : Segment initial assumptions2 data2 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part2_192 : Segment initial assumptions2 data2 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part2_240 : Segment initial assumptions2 data2 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part2_288 : Segment initial assumptions2 data2 288 332 := segment_of_test 288 44 (by decide +kernel)
private theorem leaf2 (p : Fin 8 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 1) (.neg .x) (-2515)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=331) hs hd ?_ (append_segment (append_segment part2_0 (append_segment part2_48 part2_96)) (append_segment (append_segment part2_144 part2_192) (append_segment part2_240 part2_288))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 8 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 1) .x 2514 with hl1 | hr1
  · exact leaf1 p hs hd hl1
  · exact leaf2 p hs hd hr1
end CirclePackingQuarter.C000000000103050E

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000001090907
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v2 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v7 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v8 : Box := ⟨⟨0,484⟩,⟨0,484⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v9 : Box := ⟨⟨1198,1682⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v10 : Box := ⟨⟨2396,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v11 : Box := ⟨⟨0,960⟩,⟨1198,1682⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v12 : Box := ⟨⟨2880,3840⟩,⟨960,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v13 : Box := ⟨⟨0,960⟩,⟨2396,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v14 : Box := ⟨⟨2880,3840⟩,⟨2158,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v15 : Box := ⟨⟨0,960⟩,⟨3594,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v16 : Box := ⟨⟨0,211⟩,⟨0,246⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v17 : Box := ⟨⟨1471,1682⟩,⟨0,351⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v18 : Box := ⟨⟨2669,2742⟩,⟨609,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v19 : Box := ⟨⟨520,960⟩,⟨1198,1444⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v20 : Box := ⟨⟨3767,3840⟩,⟨960,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v21 : Box := ⟨⟨0,187⟩,⟨0,246⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v22 : Box := ⟨⟨4040,1682⟩,⟨0,351⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v23 : Box := ⟨⟨2669,311⟩,⟨609,690⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v24 : Box := ⟨⟨3767,3840⟩,⟨1601,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
def initial : Vector Box 8 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7],rfl⟩
private def e1 : List (Edit 8) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 0 3 .y 1198,.pair 3 5 .y 1198,.pair 4 6 .y 1198,.pair 5 7 .y 1198,.pair 0 1 .x 1198,.pair 0 3 .y 1198]
private def s1 : Vector Box 8 := ⟨#[v8,v9,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 8) := [.pair 3 5 .y 1198,.pair 0 3 .x 520,.pair 0 3 .y 1198,.pair 1 3 .y 1003,.pair 0 1 .x 1471,.pair 1 2 .x 1198,.pair 1 2 .y 609,.pair 2 4 .x 1098]
private def s2 : Vector Box 8 := ⟨#[v16,v17,v18,v19,v20,v13,v14,v15],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 8) := [.pair 2 4 .y 992,.pair 0 1 .x 1495,.pair 2 1 .x 1371]
private def s3 : Vector Box 8 := ⟨#[v21,v22,v23,v19,v24,v13,v14,v15],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 8 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have inv : ((s3[1]).span .x).hi < ((s3[1]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h3 1) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000001090907

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000002020D0E
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v4 : Box := ⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v5 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v6 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v7 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v8 : Box := ⟨⟨960,1444⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v9 : Box := ⟨⟨2158,2485⟩,⟨0,565⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v10 : Box := ⟨⟨3513,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v11 : Box := ⟨⟨1920,2485⟩,⟨1355,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v12 : Box := ⟨⟨3275,3840⟩,⟨1198,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v13 : Box := ⟨⟨960,1920⟩,⟨1920,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v14 : Box := ⟨⟨960,1920⟩,⟨3118,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v15 : Box := ⟨⟨960,1287⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v16 : Box := ⟨⟨2158,2386⟩,⟨0,493⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v17 : Box := ⟨⟨3612,3840⟩,⟨0,493⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v18 : Box := ⟨⟨1920,2386⟩,⟨1427,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v19 : Box := ⟨⟨3374,3840⟩,⟨1427,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v20 : Box := ⟨⟨960,1448⟩,⟨1995,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v21 : Box := ⟨⟨960,1920⟩,⟨3193,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v22 : Box := ⟨⟨960,1188⟩,⟨568,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v23 : Box := ⟨⟨2158,2386⟩,⟨0,392⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v24 : Box := ⟨⟨3612,3840⟩,⟨0,457⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v25 : Box := ⟨⟨1943,2374⟩,⟨1463,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v26 : Box := ⟨⟨3386,3840⟩,⟨1463,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v27 : Box := ⟨⟨960,1391⟩,⟨2060,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v28 : Box := ⟨⟨960,1920⟩,⟨3258,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v29 : Box := ⟨⟨960,1188⟩,⟨568,948⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v30 : Box := ⟨⟨2158,2374⟩,⟨0,392⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v31 : Box := ⟨⟨3624,3840⟩,⟨0,453⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v32 : Box := ⟨⟨0,323⟩,⟨1540,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v33 : Box := ⟨⟨1943,2373⟩,⟨1473,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v34 : Box := ⟨⟨3410,3840⟩,⟨1467,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v35 : Box := ⟨⟨1068,1391⟩,⟨2189,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v36 : Box := ⟨⟨960,1167⟩,⟨597,923⟩,⟨960,2880⟩,⟨0,1920⟩⟩
private def v37 : Box := ⟨⟨2167,2373⟩,⟨0,330⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v38 : Box := ⟨⟨3634,3840⟩,⟨0,453⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v39 : Box := ⟨⟨0,323⟩,⟨1594,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v40 : Box := ⟨⟨2063,2373⟩,⟨1504,1834⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v41 : Box := ⟨⟨1068,1378⟩,⟨2281,2563⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v42 : Box := ⟨⟨960,1920⟩,⟨3558,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v43 : Box := ⟨⟨3634,3840⟩,⟨0,446⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v44 : Box := ⟨⟨0,188⟩,⟨1594,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v45 : Box := ⟨⟨2301,2362⟩,⟨1504,1572⟩,⟨2880,4800⟩,⟨0,1920⟩⟩
private def v46 : Box := ⟨⟨3541,3840⟩,⟨1474,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v47 : Box := ⟨⟨1699,1251⟩,⟨2495,2563⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v48 : Box := ⟨⟨960,512⟩,⟨3558,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
def initial : Vector Box 8 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7],rfl⟩
private def e1 : List (Edit 8) := [.pair 0 1 .x 1198,.pair 1 2 .x 1198,.pair 1 4 .y 1355,.pair 2 5 .y 1198,.pair 4 5 .x 1355,.pair 6 7 .y 1198,.pair 0 1 .x 1198,.pair 1 2 .x 1355]
private def s1 : Vector Box 8 := ⟨#[v8,v9,v10,v3,v11,v12,v13,v14],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 8) := [.pair 1 4 .y 1427,.pair 2 5 .y 1427,.pair 4 5 .x 1454,.pair 6 4 .x 938,.pair 4 6 .y 568,.pair 6 7 .y 1198,.pair 0 1 .x 1198,.pair 1 2 .x 1454]
private def s2 : Vector Box 8 := ⟨#[v15,v16,v17,v3,v18,v19,v20,v21],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 8) := [.pair 1 4 .y 1463,.pair 2 5 .y 1463,.pair 4 5 .x 1466,.pair 6 4 .x 983,.pair 4 6 .y 597,.pair 6 7 .y 1198,.pair 0 1 .x 1198,.pair 1 0 .y 568]
private def s3 : Vector Box 8 := ⟨#[v22,v23,v24,v3,v25,v26,v27,v28],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
private def e4 : List (Edit 8) := [.pair 1 2 .x 1466,.pair 3 0 .x 727,.pair 0 3 .y 972,.pair 1 4 .y 1473,.pair 2 5 .y 1467,.pair 4 5 .x 1467,.pair 3 6 .x 1068,.pair 3 6 .y 649]
private def s4 : Vector Box 8 := ⟨#[v29,v30,v31,v32,v33,v34,v35,v28],rfl⟩
private theorem c4 : e4.foldl (perform 1536) s3 = s4 := by decide +kernel
private def e5 : List (Edit 8) := [.pair 6 4 .x 995,.pair 4 6 .y 808,.pair 6 7 .y 1277,.pair 0 1 .x 1207,.pair 1 0 .y 597,.pair 1 2 .x 1467,.pair 0 3 .y 997,.pair 1 4 .y 1504]
private def s5 : Vector Box 8 := ⟨#[v36,v37,v38,v39,v40,v34,v41,v42],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private def e6 : List (Edit 8) := [.pair 2 5 .y 1474,.pair 4 5 .x 1478,.pair 3 6 .x 1190,.pair 6 4 .x 1111,.pair 4 6 .y 991,.pair 7 6 .x 739]
private def s6 : Vector Box 8 := ⟨#[v36,v37,v43,v44,v45,v46,v47,v48],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
theorem impossible : ¬ ∃ p : Fin 8 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  have h4 := edits_sound h3 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have inv : ((s6[6]).span .x).hi < ((s6[6]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h6 6) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
end CirclePackingQuarter.C0000000002020D0E

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C0000000002060B0C
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v1 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v2 : Box := ⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v3 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v4 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v5 : Box := ⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v6 : Box := ⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v7 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v8 : Box := ⟨⟨1920,2642⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v9 : Box := ⟨⟨3118,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v10 : Box := ⟨⟨0,722⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v11 : Box := ⟨⟨1198,1920⟩,⟨960,1444⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v12 : Box := ⟨⟨2880,3840⟩,⟨1198,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v13 : Box := ⟨⟨960,1525⟩,⟨2158,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v14 : Box := ⟨⟨2315,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v15 : Box := ⟨⟨960,1920⟩,⟨3356,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v16 : Box := ⟨⟨1920,2485⟩,⟨0,625⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v17 : Box := ⟨⟨3275,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v18 : Box := ⟨⟨1920,2485⟩,⟨0,608⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v19 : Box := ⟨⟨3275,3840⟩,⟨0,361⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v20 : Box := ⟨⟨1920,2399⟩,⟨0,529⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v21 : Box := ⟨⟨3361,3840⟩,⟨0,361⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v22 : Box := ⟨⟨0,712⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v23 : Box := ⟨⟨1198,1857⟩,⟨960,1436⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v24 : Box := ⟨⟨960,1525⟩,⟨2166,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v25 : Box := ⟨⟨960,1920⟩,⟨3364,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v26 : Box := ⟨⟨1920,2382⟩,⟨0,419⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v27 : Box := ⟨⟨3378,3840⟩,⟨0,361⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v28 : Box := ⟨⟨0,533⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v29 : Box := ⟨⟨1211,1744⟩,⟨977,1396⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v30 : Box := ⟨⟨960,1525⟩,⟨2206,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v31 : Box := ⟨⟨960,1920⟩,⟨3404,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v32 : Box := ⟨⟨1991,2363⟩,⟨0,308⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v33 : Box := ⟨⟨3397,3840⟩,⟨0,361⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v34 : Box := ⟨⟨0,344⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v35 : Box := ⟨⟨1239,1583⟩,⟨1014,1239⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v36 : Box := ⟨⟨960,1345⟩,⟨2417,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v37 : Box := ⟨⟨1535,1920⟩,⟨3495,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v38 : Box := ⟨⟨2145,2348⟩,⟨0,178⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v39 : Box := ⟨⟨3483,3840⟩,⟨0,361⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v40 : Box := ⟨⟨0,170⟩,⟨1587,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v41 : Box := ⟨⟨1272,1442⟩,⟨1061,1142⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v42 : Box := ⟨⟨1115,1345⟩,⟨2561,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v43 : Box := ⟨⟨1535,1920⟩,⟨3615,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v44 : Box := ⟨⟨2384,1345⟩,⟨2561,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v45 : Box := ⟨⟨1535,496⟩,⟨3615,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v46 : Box := ⟨⟨3275,3840⟩,⟨362,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v47 : Box := ⟨⟨1920,2417⟩,⟨0,511⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v48 : Box := ⟨⟨3343,3840⟩,⟨362,576⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v49 : Box := ⟨⟨1198,1897⟩,⟨960,1444⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v50 : Box := ⟨⟨3304,3840⟩,⟨1706,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v51 : Box := ⟨⟨960,1496⟩,⟨2158,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v52 : Box := ⟨⟨2315,2851⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v53 : Box := ⟨⟨1920,2382⟩,⟨0,511⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v54 : Box := ⟨⟨3378,3840⟩,⟨362,481⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v55 : Box := ⟨⟨0,699⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v56 : Box := ⟨⟨1198,1897⟩,⟨960,1426⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v57 : Box := ⟨⟨3407,3840⟩,⟨1801,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v58 : Box := ⟨⟨960,1384⟩,⟨2176,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v59 : Box := ⟨⟨2324,2748⟩,⟨1975,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v60 : Box := ⟨⟨960,1920⟩,⟨3374,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v61 : Box := ⟨⟨1920,2382⟩,⟨0,449⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v62 : Box := ⟨⟨3378,3840⟩,⟨362,456⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v63 : Box := ⟨⟨0,603⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v64 : Box := ⟨⟨1211,1814⟩,⟨977,1366⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v65 : Box := ⟨⟨3440,3840⟩,⟨1826,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v66 : Box := ⟨⟨960,1323⟩,⟨2253,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v67 : Box := ⟨⟨2361,2724⟩,⟨2066,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v68 : Box := ⟨⟨1920,2374⟩,⟨0,364⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v69 : Box := ⟨⟨3386,3840⟩,⟨362,453⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v70 : Box := ⟨⟨0,444⟩,⟨960,1864⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v71 : Box := ⟨⟨1230,1674⟩,⟨1002,1283⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v72 : Box := ⟨⟨3440,3840⟩,⟨1829,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v73 : Box := ⟨⟨960,1323⟩,⟨2361,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v74 : Box := ⟨⟨960,1920⟩,⟨3451,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v75 : Box := ⟨⟨2072,2373⟩,⟨0,259⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v76 : Box := ⟨⟨3387,3840⟩,⟨362,453⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v77 : Box := ⟨⟨1230,1531⟩,⟨1024,1283⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v78 : Box := ⟨⟨3480,3840⟩,⟨1829,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v79 : Box := ⟨⟨960,1276⟩,⟨2361,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v80 : Box := ⟨⟨2405,2721⟩,⟨2239,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v81 : Box := ⟨⟨1370,1920⟩,⟨3559,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v82 : Box := ⟨⟨0,246⟩,⟨960,1789⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v83 : Box := ⟨⟨1285,1531⟩,⟨1024,1217⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v84 : Box := ⟨⟨3524,3840⟩,⟨1829,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v85 : Box := ⟨⟨960,1248⟩,⟨2449,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v86 : Box := ⟨⟨2433,2721⟩,⟨2374,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v87 : Box := ⟨⟨1609,1920⟩,⟨3647,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v88 : Box := ⟨⟨2220,2373⟩,⟨0,134⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v89 : Box := ⟨⟨3539,3840⟩,⟨362,418⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v90 : Box := ⟨⟨0,75⟩,⟨1620,1789⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v91 : Box := ⟨⟨1363,1438⟩,⟨1083,1217⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v92 : Box := ⟨⟨3524,3840⟩,⟨1864,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v93 : Box := ⟨⟨1145,1248⟩,⟨2449,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v94 : Box := ⟨⟨2433,2721⟩,⟨2374,2782⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v95 : Box := ⟨⟨0,75⟩,⟨1620,1748⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩
private def v96 : Box := ⟨⟨1363,1438⟩,⟨1083,1135⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v97 : Box := ⟨⟨3663,3840⟩,⟨1864,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v98 : Box := ⟨⟨3956,1248⟩,⟨2590,2642⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩
private def v99 : Box := ⟨⟨2433,(-275)⟩,⟨2477,2782⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
def initial : Vector Box 8 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7],rfl⟩
private def e1 : List (Edit 8) := [.pair 0 1 .x 1198,.pair 2 3 .x 1198,.pair 1 4 .y 1198,.pair 3 5 .y 1198,.pair 5 6 .x 1198,.pair 5 7 .y 1198,.pair 3 5 .y 1198,.pair 5 6 .x 1355]
private def s1 : Vector Box 8 := ⟨#[v8,v9,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 8) := [.pair 0 3 .y 520,.pair 0 1 .x 1226,.pair 0 3 .y 592,.pair 0 1 .x 1277,.pair 0 3 .y 702,.pair 0 1 .x 1344,.pair 0 3 .y 819,.pair 0 1 .x 1355]
private def s2 : Vector Box 8 := ⟨#[v16,v17,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def e3 : List (Edit 8) := [.pair 0 3 .y 836]
private def s3 : Vector Box 8 := ⟨#[v18,v17,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem c3 : e3.foldl (perform 1536) s2 = s3 := by decide +kernel
private def b4 : Vector Box 8 := ⟨#[v18,v19,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem bc4 : lowerBranch s3 1 .y 361 = b4 := by decide +kernel
private def e5 : List (Edit 8) := [.pair 0 1 .x 1410,.pair 3 0 .x 520,.pair 0 3 .y 915,.pair 2 3 .x 1198,.pair 3 5 .y 1206,.pair 5 7 .y 1198,.pair 0 1 .x 1441,.pair 3 0 .x 542]
private def s5 : Vector Box 8 := ⟨#[v20,v21,v22,v23,v12,v24,v14,v25],rfl⟩
private theorem c5 : e5.foldl (perform 1536) b4 = s5 := by decide +kernel
private def e6 : List (Edit 8) := [.pair 0 3 .y 956,.pair 2 3 .x 1198,.pair 3 5 .y 1246,.pair 5 7 .y 1198,.pair 0 1 .x 1458,.pair 3 0 .x 638,.pair 0 3 .y 977,.pair 2 3 .x 1211]
private def s6 : Vector Box 8 := ⟨#[v26,v27,v28,v29,v12,v30,v14,v31],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def e7 : List (Edit 8) := [.pair 3 5 .y 1320,.pair 5 7 .y 1198,.pair 0 1 .x 1477,.pair 3 0 .x 780,.pair 0 3 .y 1014,.pair 2 3 .x 1239,.pair 3 5 .y 1403,.pair 5 7 .x 575]
private def s7 : Vector Box 8 := ⟨#[v32,v33,v34,v35,v12,v36,v14,v37],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
private def e8 : List (Edit 8) := [.pair 5 7 .y 1198,.pair 0 1 .x 1492,.pair 3 0 .x 906,.pair 0 3 .y 1061,.pair 2 3 .x 1272,.pair 3 2 .y 526,.pair 2 5 .x 1115,.pair 3 5 .y 1500]
private def s8 : Vector Box 8 := ⟨#[v38,v39,v40,v41,v12,v42,v14,v43],rfl⟩
private theorem c8 : e8.foldl (perform 1536) s7 = s8 := by decide +kernel
private def e9 : List (Edit 8) := [.pair 7 5 .x 849]
private def s9 : Vector Box 8 := ⟨#[v38,v39,v40,v41,v12,v44,v14,v45],rfl⟩
private theorem c9 : e9.foldl (perform 1536) s8 = s9 := by decide +kernel
private theorem n4 : ¬ ∃ p : Fin 8 → Point, fits b4 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h5 := edits_sound h0 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have h8 := edits_sound h7 hd e8
  rw [c8] at h8
  have h9 := edits_sound h8 hd e9
  rw [c9] at h9
  have inv : ((s9[5]).span .x).hi < ((s9[5]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h9 5) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b10 : Vector Box 8 := ⟨#[v18,v46,v10,v11,v12,v13,v14,v15],rfl⟩
private theorem bc10 : upperBranch s3 1 .y 361 = b10 := by decide +kernel
private def e11 : List (Edit 8) := [.pair 1 4 .y 1198,.pair 6 4 .x 783,.pair 1 4 .y 1344,.pair 6 4 .x 989,.pair 5 6 .x 1355,.pair 0 1 .x 1423,.pair 3 0 .x 520,.pair 0 3 .y 933]
private def s11 : Vector Box 8 := ⟨#[v47,v48,v10,v49,v50,v51,v52,v15],rfl⟩
private theorem c11 : e11.foldl (perform 1536) b10 = s11 := by decide +kernel
private def e12 : List (Edit 8) := [.pair 2 3 .x 1198,.pair 1 4 .y 1439,.pair 3 5 .y 1216,.pair 6 4 .x 1092,.pair 4 6 .y 174,.pair 5 6 .x 1364,.pair 5 7 .y 1198,.pair 0 1 .x 1458]
private def s12 : Vector Box 8 := ⟨#[v53,v54,v55,v56,v57,v58,v59,v60],rfl⟩
private theorem c12 : e12.foldl (perform 1536) s11 = s12 := by decide +kernel
private def e13 : List (Edit 8) := [.pair 3 0 .x 568,.pair 0 3 .y 977,.pair 2 3 .x 1211,.pair 1 4 .y 1464,.pair 3 5 .y 1276,.pair 6 4 .x 1116,.pair 4 6 .y 240,.pair 5 6 .x 1401]
private def s13 : Vector Box 8 := ⟨#[v61,v62,v63,v64,v65,v66,v67,v60],rfl⟩
private theorem c13 : e13.foldl (perform 1536) s12 = s13 := by decide +kernel
private def e14 : List (Edit 8) := [.pair 5 7 .y 1198,.pair 0 1 .x 1466,.pair 3 0 .x 700,.pair 0 3 .y 1002,.pair 2 3 .x 1230,.pair 1 4 .y 1467,.pair 2 5 .y 778,.pair 3 5 .y 1359]
private def s14 : Vector Box 8 := ⟨#[v68,v69,v70,v71,v72,v73,v67,v74],rfl⟩
private theorem c14 : e14.foldl (perform 1536) s13 = s14 := by decide +kernel
private def e15 : List (Edit 8) := [.pair 6 4 .x 1119,.pair 4 6 .y 410,.pair 5 6 .x 1445,.pair 5 7 .x 410,.pair 5 7 .y 1198,.pair 0 1 .x 1467,.pair 3 0 .x 842,.pair 0 3 .y 1024]
private def s15 : Vector Box 8 := ⟨#[v75,v76,v70,v77,v78,v79,v80,v81],rfl⟩
private theorem c15 : e15.foldl (perform 1536) s14 = s15 := by decide +kernel
private def e16 : List (Edit 8) := [.pair 2 3 .x 1285,.pair 2 5 .y 853,.pair 3 5 .y 1425,.pair 6 4 .x 1119,.pair 4 6 .y 545,.pair 5 6 .x 1473,.pair 5 7 .x 649,.pair 5 7 .y 1198]
private def s16 : Vector Box 8 := ⟨#[v75,v76,v82,v83,v84,v85,v86,v87],rfl⟩
private theorem c16 : e16.foldl (perform 1536) s15 = s16 := by decide +kernel
private def e17 : List (Edit 8) := [.pair 6 7 .y 1058,.pair 0 1 .x 1467,.pair 3 0 .x 935,.pair 0 3 .y 1083,.pair 2 3 .x 1363,.pair 3 2 .y 537,.pair 1 4 .y 1502,.pair 2 5 .x 1145]
private def s17 : Vector Box 8 := ⟨#[v88,v89,v90,v91,v92,v93,v94,v87],rfl⟩
private theorem c17 : e17.foldl (perform 1536) s16 = s17 := by decide +kernel
private def e18 : List (Edit 8) := [.pair 2 5 .y 894,.pair 3 5 .y 1507,.pair 6 4 .x 1230,.pair 4 6 .y 613,.pair 6 5 .x 1523]
private def s18 : Vector Box 8 := ⟨#[v88,v89,v95,v96,v97,v98,v99,v87],rfl⟩
private theorem c18 : e18.foldl (perform 1536) s17 = s18 := by decide +kernel
private theorem n10 : ¬ ∃ p : Fin 8 → Point, fits b10 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h11 := edits_sound h0 hd e11
  rw [c11] at h11
  have h12 := edits_sound h11 hd e12
  rw [c12] at h12
  have h13 := edits_sound h12 hd e13
  rw [c13] at h13
  have h14 := edits_sound h13 hd e14
  rw [c14] at h14
  have h15 := edits_sound h14 hd e15
  rw [c15] at h15
  have h16 := edits_sound h15 hd e16
  rw [c16] at h16
  have h17 := edits_sound h16 hd e17
  rw [c17] at h17
  have h18 := edits_sound h17 hd e18
  rw [c18] at h18
  have inv : ((s18[5]).span .x).hi < ((s18[5]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h18 5) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
theorem impossible : ¬ ∃ p : Fin 8 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  have h3 := edits_sound h2 hd e3
  rw [c3] at h3
  rcases branch_choice h3 1 .y 361 with hb | hb
  · rw [bc4] at hb
    exact n4 ⟨p,hb,hd⟩
  · rw [bc10] at hb
    exact n10 ⟨p,hb,hd⟩
end CirclePackingQuarter.C0000000002060B0C

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids1005 : Vector (Fin 16) 8 := ⟨#[0,2,3,5,6,7,8,9],rfl⟩
theorem no1005 (b : BitVec 16) (h : Realizes b) : (b &&& 1005) ≠ 1005 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,false,false,0,0⟩ ids1005
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids16080 : Vector (Fin 16) 8 := ⟨#[4,6,7,9,10,11,12,13],rfl⟩
theorem no16080 (b : BitVec 16) (h : Realizes b) : (b &&& 16080) ≠ 16080 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,false,false,0,1⟩ ids16080
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids3555 : Vector (Fin 16) 8 := ⟨#[8,10,11,5,6,7,0,1],rfl⟩
theorem no3555 (b : BitVec 16) (h : Realizes b) : (b &&& 3555) ≠ 3555 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,false,true,0,2⟩ ids3555
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids56880 : Vector (Fin 16) 8 := ⟨#[12,14,15,9,10,11,4,5],rfl⟩
theorem no56880 (b : BitVec 16) (h : Realizes b) : (b &&& 56880) ≠ 56880 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,false,true,0,3⟩ ids56880
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids3195 : Vector (Fin 16) 8 := ⟨#[3,1,0,6,5,4,11,10],rfl⟩
theorem no3195 (b : BitVec 16) (h : Realizes b) : (b &&& 3195) ≠ 3195 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,true,false,3,0⟩ ids3195
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids51120 : Vector (Fin 16) 8 := ⟨#[7,5,4,10,9,8,15,14],rfl⟩
theorem no51120 (b : BitVec 16) (h : Realizes b) : (b &&& 51120) ≠ 51120 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,true,false,3,1⟩ ids51120
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids2940 : Vector (Fin 16) 8 := ⟨#[11,9,8,6,5,4,3,2],rfl⟩
theorem no2940 (b : BitVec 16) (h : Realizes b) : (b &&& 2940) ≠ 2940 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,true,true,3,2⟩ ids2940
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids47040 : Vector (Fin 16) 8 := ⟨#[15,13,12,10,9,8,7,6],rfl⟩
theorem no47040 (b : BitVec 16) (h : Realizes b) : (b &&& 47040) ≠ 47040 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨false,true,true,3,3⟩ ids47040
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids13157 : Vector (Fin 16) 8 := ⟨#[0,8,12,5,9,13,2,6],rfl⟩
theorem no13157 (b : BitVec 16) (h : Realizes b) : (b &&& 13157) ≠ 13157 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,false,false,0,0⟩ ids13157
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids26314 : Vector (Fin 16) 8 := ⟨#[1,9,13,6,10,14,3,7],rfl⟩
theorem no26314 (b : BitVec 16) (h : Realizes b) : (b &&& 26314) ≠ 26314 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,false,false,1,0⟩ ids26314
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids22067 : Vector (Fin 16) 8 := ⟨#[12,4,0,9,5,1,14,10],rfl⟩
theorem no22067 (b : BitVec 16) (h : Realizes b) : (b &&& 22067) ≠ 22067 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,false,true,0,3⟩ ids22067
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids44134 : Vector (Fin 16) 8 := ⟨#[13,5,1,10,6,2,15,11],rfl⟩
theorem no44134 (b : BitVec 16) (h : Realizes b) : (b &&& 44134) ≠ 44134 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,false,true,1,3⟩ ids44134
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids26165 : Vector (Fin 16) 8 := ⟨#[2,10,14,5,9,13,0,4],rfl⟩
theorem no26165 (b : BitVec 16) (h : Realizes b) : (b &&& 26165) ≠ 26165 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,true,false,2,0⟩ ids26165
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids52330 : Vector (Fin 16) 8 := ⟨#[3,11,15,6,10,14,1,5],rfl⟩
theorem no52330 (b : BitVec 16) (h : Realizes b) : (b &&& 52330) ≠ 52330 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,true,false,3,0⟩ ids52330
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids21350 : Vector (Fin 16) 8 := ⟨#[14,6,2,9,5,1,12,8],rfl⟩
theorem no21350 (b : BitVec 16) (h : Realizes b) : (b &&& 21350) ≠ 21350 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,true,true,2,3⟩ ids21350
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
private def ids42700 : Vector (Fin 16) 8 := ⟨#[15,7,3,10,6,2,13,9],rfl⟩
theorem no42700 (b : BitVec 16) (h : Realizes b) : (b &&& 42700) ≠ 42700 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000000030E0D.initial)
    ⟨true,true,true,3,3⟩ ids42700
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000000030E0D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids1695 : Vector (Fin 16) 8 := ⟨#[0,1,2,3,4,7,9,10],rfl⟩
theorem no1695 (b : BitVec 16) (h : Realizes b) : (b &&& 1695) ≠ 1695 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨false,false,false,0,0⟩ ids1695
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids27120 : Vector (Fin 16) 8 := ⟨#[4,5,6,7,8,11,13,14],rfl⟩
theorem no27120 (b : BitVec 16) (h : Realizes b) : (b &&& 27120) ≠ 27120 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨false,false,false,0,1⟩ ids27120
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids3990 : Vector (Fin 16) 8 := ⟨#[8,9,10,11,4,7,1,2],rfl⟩
theorem no3990 (b : BitVec 16) (h : Realizes b) : (b &&& 3990) ≠ 3990 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨false,false,true,0,2⟩ ids3990
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids63840 : Vector (Fin 16) 8 := ⟨#[12,13,14,15,8,11,5,6],rfl⟩
theorem no63840 (b : BitVec 16) (h : Realizes b) : (b &&& 63840) ≠ 63840 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨false,false,true,0,3⟩ ids63840
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids13651 : Vector (Fin 16) 8 := ⟨#[0,4,8,12,1,13,6,10],rfl⟩
theorem no13651 (b : BitVec 16) (h : Realizes b) : (b &&& 13651) ≠ 13651 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨true,false,false,0,0⟩ ids13651
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids27302 : Vector (Fin 16) 8 := ⟨#[1,5,9,13,2,14,7,11],rfl⟩
theorem no27302 (b : BitVec 16) (h : Realizes b) : (b &&& 27302) ≠ 27302 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨true,false,false,1,0⟩ ids27302
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids25942 : Vector (Fin 16) 8 := ⟨#[2,6,10,14,1,13,4,8],rfl⟩
theorem no25942 (b : BitVec 16) (h : Realizes b) : (b &&& 25942) ≠ 25942 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨true,true,false,2,0⟩ ids25942
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
private def ids51884 : Vector (Fin 16) 8 := ⟨#[3,7,11,15,2,14,5,9],rfl⟩
theorem no51884 (b : BitVec 16) (h : Realizes b) : (b &&& 51884) ≠ 51884 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000006090F.initial)
    ⟨true,true,false,3,0⟩ ids51884
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000006090F.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids4958 : Vector (Fin 16) 8 := ⟨#[1,2,3,4,6,8,9,12],rfl⟩
theorem no4958 (b : BitVec 16) (h : Realizes b) : (b &&& 4958) ≠ 4958 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000103050E.initial)
    ⟨false,false,false,0,0⟩ ids4958
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000103050E.impossible h
private def ids58673 : Vector (Fin 16) 8 := ⟨#[13,14,15,8,10,4,5,0],rfl⟩
theorem no58673 (b : BitVec 16) (h : Realizes b) : (b &&& 58673) ≠ 58673 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000103050E.initial)
    ⟨false,false,true,0,3⟩ ids58673
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000103050E.impossible h
private def ids36007 : Vector (Fin 16) 8 := ⟨#[2,1,0,7,5,11,10,15],rfl⟩
theorem no36007 (b : BitVec 16) (h : Realizes b) : (b &&& 36007) ≠ 36007 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000103050E.initial)
    ⟨false,true,false,3,0⟩ ids36007
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000103050E.impossible h
private def ids31432 : Vector (Fin 16) 8 := ⟨#[14,13,12,11,9,7,6,3],rfl⟩
theorem no31432 (b : BitVec 16) (h : Realizes b) : (b &&& 31432) ≠ 31432 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000103050E.initial)
    ⟨false,true,true,3,3⟩ ids31432
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000103050E.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids6551 : Vector (Fin 16) 8 := ⟨#[0,1,2,4,7,8,11,12],rfl⟩
theorem no6551 (b : BitVec 16) (h : Realizes b) : (b &&& 6551) ≠ 6551 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨false,false,false,0,0⟩ ids6551
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids31121 : Vector (Fin 16) 8 := ⟨#[12,13,14,8,11,4,7,0],rfl⟩
theorem no31121 (b : BitVec 16) (h : Realizes b) : (b &&& 31121) ≠ 31121 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨false,false,true,0,3⟩ ids31121
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids35230 : Vector (Fin 16) 8 := ⟨#[3,2,1,7,4,11,8,15],rfl⟩
theorem no35230 (b : BitVec 16) (h : Realizes b) : (b &&& 35230) ≠ 35230 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨false,true,false,3,0⟩ ids35230
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids59800 : Vector (Fin 16) 8 := ⟨#[15,14,13,11,8,7,4,3],rfl⟩
theorem no59800 (b : BitVec 16) (h : Realizes b) : (b &&& 59800) ≠ 59800 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨false,true,true,3,3⟩ ids59800
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids24863 : Vector (Fin 16) 8 := ⟨#[0,4,8,1,13,2,14,3],rfl⟩
theorem no24863 (b : BitVec 16) (h : Realizes b) : (b &&& 24863) ≠ 24863 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨true,false,false,0,0⟩ ids24863
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids61718 : Vector (Fin 16) 8 := ⟨#[12,8,4,13,1,14,2,15],rfl⟩
theorem no61718 (b : BitVec 16) (h : Realizes b) : (b &&& 61718) ≠ 61718 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨true,false,true,0,3⟩ ids61718
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids26767 : Vector (Fin 16) 8 := ⟨#[3,7,11,2,14,1,13,0],rfl⟩
theorem no26767 (b : BitVec 16) (h : Realizes b) : (b &&& 26767) ≠ 26767 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨true,true,false,3,0⟩ ids26767
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
private def ids63622 : Vector (Fin 16) 8 := ⟨#[15,11,7,14,2,13,1,12],rfl⟩
theorem no63622 (b : BitVec 16) (h : Realizes b) : (b &&& 63622) ≠ 63622 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000001090907.initial)
    ⟨true,true,true,3,3⟩ ids63622
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000001090907.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids8926 : Vector (Fin 16) 8 := ⟨#[1,2,3,4,6,7,9,13],rfl⟩
theorem no8926 (b : BitVec 16) (h : Realizes b) : (b &&& 8926) ≠ 8926 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨false,false,false,0,0⟩ ids8926
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids60706 : Vector (Fin 16) 8 := ⟨#[13,14,15,8,10,11,5,1],rfl⟩
theorem no60706 (b : BitVec 16) (h : Realizes b) : (b &&& 60706) ≠ 60706 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨false,false,true,0,3⟩ ids60706
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids17591 : Vector (Fin 16) 8 := ⟨#[2,1,0,7,5,4,10,14],rfl⟩
theorem no17591 (b : BitVec 16) (h : Realizes b) : (b &&& 17591) ≠ 17591 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨false,true,false,3,0⟩ ids17591
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids31556 : Vector (Fin 16) 8 := ⟨#[14,13,12,11,9,8,6,2],rfl⟩
theorem no31556 (b : BitVec 16) (h : Realizes b) : (b &&& 31556) ≠ 31556 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨false,true,true,3,3⟩ ids31556
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids13266 : Vector (Fin 16) 8 := ⟨#[4,8,12,1,9,13,6,7],rfl⟩
theorem no13266 (b : BitVec 16) (h : Realizes b) : (b &&& 13266) ≠ 13266 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨true,false,false,0,0⟩ ids13266
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids11571 : Vector (Fin 16) 8 := ⟨#[8,4,0,13,5,1,10,11],rfl⟩
theorem no11571 (b : BitVec 16) (h : Realizes b) : (b &&& 11571) ≠ 11571 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨true,false,true,0,3⟩ ids11571
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids52404 : Vector (Fin 16) 8 := ⟨#[7,11,15,2,10,14,5,4],rfl⟩
theorem no52404 (b : BitVec 16) (h : Realizes b) : (b &&& 52404) ≠ 52404 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨true,true,false,3,0⟩ ids52404
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
private def ids19404 : Vector (Fin 16) 8 := ⟨#[11,7,3,14,6,2,9,8],rfl⟩
theorem no19404 (b : BitVec 16) (h : Realizes b) : (b &&& 19404) ≠ 19404 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002020D0E.initial)
    ⟨true,true,true,3,3⟩ ids19404
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002020D0E.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids9916 : Vector (Fin 16) 8 := ⟨#[2,3,4,5,7,9,10,13],rfl⟩
theorem no9916 (b : BitVec 16) (h : Realizes b) : (b &&& 9916) ≠ 9916 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨false,false,false,0,0⟩ ids9916
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids52066 : Vector (Fin 16) 8 := ⟨#[14,15,8,9,11,5,6,1],rfl⟩
theorem no52066 (b : BitVec 16) (h : Realizes b) : (b &&& 52066) ≠ 52066 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨false,false,true,0,3⟩ ids52066
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids18131 : Vector (Fin 16) 8 := ⟨#[1,0,7,6,4,10,9,14],rfl⟩
theorem no18131 (b : BitVec 16) (h : Realizes b) : (b &&& 18131) ≠ 18131 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨false,true,false,3,0⟩ ids18131
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids15716 : Vector (Fin 16) 8 := ⟨#[13,12,11,10,8,6,5,2],rfl⟩
theorem no15716 (b : BitVec 16) (h : Realizes b) : (b &&& 15716) ≠ 15716 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨false,true,true,3,3⟩ ids15716
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids13794 : Vector (Fin 16) 8 := ⟨#[8,12,1,5,13,6,10,7],rfl⟩
theorem no13794 (b : BitVec 16) (h : Realizes b) : (b &&& 13794) ≠ 13794 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨true,false,false,0,0⟩ ids13794
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids11859 : Vector (Fin 16) 8 := ⟨#[4,0,13,9,1,10,6,11],rfl⟩
theorem no11859 (b : BitVec 16) (h : Realizes b) : (b &&& 11859) ≠ 11859 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨true,false,true,0,3⟩ ids11859
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids51828 : Vector (Fin 16) 8 := ⟨#[11,15,2,6,14,5,9,4],rfl⟩
theorem no51828 (b : BitVec 16) (h : Realizes b) : (b &&& 51828) ≠ 51828 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨true,true,false,3,0⟩ ids51828
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
private def ids18348 : Vector (Fin 16) 8 := ⟨#[7,3,14,10,2,9,5,8],rfl⟩
theorem no18348 (b : BitVec 16) (h : Realizes b) : (b &&& 18348) ≠ 18348 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C0000000002060B0C.initial)
    ⟨true,true,true,3,3⟩ ids18348
    (by decide) (by decide) (by decide) CirclePackingQuarter.C0000000002060B0C.impossible h
end CirclePackingQuarterSmall

theorem solution (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 1005) ≠ 1005) ∧ (((b &&& 1695) ≠ 1695) ∧ ((b &&& 2940) ≠ 2940))) ∧ (((b &&& 3195) ≠ 3195) ∧ (((b &&& 3555) ≠ 3555) ∧ ((b &&& 3990) ≠ 3990)))) ∧ ((((b &&& 4958) ≠ 4958) ∧ (((b &&& 6551) ≠ 6551) ∧ ((b &&& 8926) ≠ 8926))) ∧ ((((b &&& 9916) ≠ 9916) ∧ ((b &&& 11571) ≠ 11571)) ∧ (((b &&& 11859) ≠ 11859) ∧ ((b &&& 13157) ≠ 13157))))) ∧ (((((b &&& 13266) ≠ 13266) ∧ (((b &&& 13651) ≠ 13651) ∧ ((b &&& 13794) ≠ 13794))) ∧ (((b &&& 15716) ≠ 15716) ∧ (((b &&& 16080) ≠ 16080) ∧ ((b &&& 17591) ≠ 17591)))) ∧ ((((b &&& 18131) ≠ 18131) ∧ (((b &&& 18348) ≠ 18348) ∧ ((b &&& 19404) ≠ 19404))) ∧ ((((b &&& 21350) ≠ 21350) ∧ ((b &&& 22067) ≠ 22067)) ∧ (((b &&& 24863) ≠ 24863) ∧ ((b &&& 25942) ≠ 25942)))))) ∧ ((((((b &&& 26165) ≠ 26165) ∧ (((b &&& 26314) ≠ 26314) ∧ ((b &&& 26767) ≠ 26767))) ∧ (((b &&& 27120) ≠ 27120) ∧ (((b &&& 27302) ≠ 27302) ∧ ((b &&& 31121) ≠ 31121)))) ∧ ((((b &&& 31432) ≠ 31432) ∧ (((b &&& 31556) ≠ 31556) ∧ ((b &&& 35230) ≠ 35230))) ∧ ((((b &&& 36007) ≠ 36007) ∧ ((b &&& 42700) ≠ 42700)) ∧ (((b &&& 44134) ≠ 44134) ∧ ((b &&& 47040) ≠ 47040))))) ∧ (((((b &&& 51120) ≠ 51120) ∧ (((b &&& 51828) ≠ 51828) ∧ ((b &&& 51884) ≠ 51884))) ∧ (((b &&& 52066) ≠ 52066) ∧ (((b &&& 52330) ≠ 52330) ∧ ((b &&& 52404) ≠ 52404)))) ∧ ((((b &&& 56880) ≠ 56880) ∧ (((b &&& 58673) ≠ 58673) ∧ ((b &&& 59800) ≠ 59800))) ∧ ((((b &&& 60706) ≠ 60706) ∧ ((b &&& 61718) ≠ 61718)) ∧ (((b &&& 63622) ≠ 63622) ∧ ((b &&& 63840) ≠ 63840))))))) := by
  exact ⟨⟨⟨⟨⟨CirclePackingQuarterSmall.no1005 b h,⟨CirclePackingQuarterSmall.no1695 b h,CirclePackingQuarterSmall.no2940 b h⟩⟩,⟨CirclePackingQuarterSmall.no3195 b h,⟨CirclePackingQuarterSmall.no3555 b h,CirclePackingQuarterSmall.no3990 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no4958 b h,⟨CirclePackingQuarterSmall.no6551 b h,CirclePackingQuarterSmall.no8926 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no9916 b h,CirclePackingQuarterSmall.no11571 b h⟩,⟨CirclePackingQuarterSmall.no11859 b h,CirclePackingQuarterSmall.no13157 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no13266 b h,⟨CirclePackingQuarterSmall.no13651 b h,CirclePackingQuarterSmall.no13794 b h⟩⟩,⟨CirclePackingQuarterSmall.no15716 b h,⟨CirclePackingQuarterSmall.no16080 b h,CirclePackingQuarterSmall.no17591 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no18131 b h,⟨CirclePackingQuarterSmall.no18348 b h,CirclePackingQuarterSmall.no19404 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no21350 b h,CirclePackingQuarterSmall.no22067 b h⟩,⟨CirclePackingQuarterSmall.no24863 b h,CirclePackingQuarterSmall.no25942 b h⟩⟩⟩⟩⟩,⟨⟨⟨⟨CirclePackingQuarterSmall.no26165 b h,⟨CirclePackingQuarterSmall.no26314 b h,CirclePackingQuarterSmall.no26767 b h⟩⟩,⟨CirclePackingQuarterSmall.no27120 b h,⟨CirclePackingQuarterSmall.no27302 b h,CirclePackingQuarterSmall.no31121 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no31432 b h,⟨CirclePackingQuarterSmall.no31556 b h,CirclePackingQuarterSmall.no35230 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no36007 b h,CirclePackingQuarterSmall.no42700 b h⟩,⟨CirclePackingQuarterSmall.no44134 b h,CirclePackingQuarterSmall.no47040 b h⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no51120 b h,⟨CirclePackingQuarterSmall.no51828 b h,CirclePackingQuarterSmall.no51884 b h⟩⟩,⟨CirclePackingQuarterSmall.no52066 b h,⟨CirclePackingQuarterSmall.no52330 b h,CirclePackingQuarterSmall.no52404 b h⟩⟩⟩,⟨⟨CirclePackingQuarterSmall.no56880 b h,⟨CirclePackingQuarterSmall.no58673 b h,CirclePackingQuarterSmall.no59800 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no60706 b h,CirclePackingQuarterSmall.no61718 b h⟩,⟨CirclePackingQuarterSmall.no63622 b h,CirclePackingQuarterSmall.no63840 b h⟩⟩⟩⟩⟩⟩
