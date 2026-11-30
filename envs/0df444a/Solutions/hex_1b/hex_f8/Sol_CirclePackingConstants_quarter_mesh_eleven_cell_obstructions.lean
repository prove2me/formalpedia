-- Prove2me | solution 1 for CirclePackingConstants.quarter_mesh_eleven_cell_obstructions
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T05:34:25.251449+00:00
-- url     : https://prove2.me/submissions/9000f235-c020-454d-bd20-60a9fa8318fa

import Theorems.hex_f3.hex_df.Thm_CirclePackingConstants_quarter_mesh_eleven_cell_full_side_obstructions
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

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C00000000070C0B0D
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 11 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩,⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩,⟨⟨1920,2880⟩,⟨2880,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x8,0x8010,0x10008,0x18008,0x10010,0x18010,0x5000400030002000100000000078000000780167f1680095c00040b,0x10,0x700061e00095c00040c,0x8008,0x900060eff095c00040d,0x10000,0x18018,0x0,0x8000,0x18]
private def page1 : Pages := .page #[0x3006b0018005e0069005c000005c2077f09d2103d0ca606e2000223,0x7b0080137a06e2000224,0x1c00810069007b0018006b095b0c98103d137a077f05c2067000880b,0x5e008209d2067000880c,0x18005e007f0012001c006d077f09d20a830f00095b034a095c00081b,0x8100840c98095c00081c,0x72001e007c00070070006f17571e001ac31e0009b5031409fa008a13,0x7400860c8609fa008a14,0x50086000009fa008a15,0x880074004e005a0072004b09f90c860fff1252175711d2089c000a33,0x3000890eff089c000a35,0x770025008a001e007500741a211e00179b1e0013af0c860a26008e2b,0x28008b16800a26008e2c,0x88008b09f90a26008e2d,0x8d0028007900410077003e141f16801a531e001a21168006ce000e53,0x57008e140306ce000e55]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0x3f003e0030002f003d002c0eff16800eff14a4167f1680095c009433,0x10050,0x4100401e00095c009434,0x2d00400eff095c009435,0x43004100370036003f0039185b1e00167f1e000eff0f00095c00144b,0x3e00441680095c00144c,0x3c0044095b095c00144d,0x1f001e000a000700230022167f1e00185b1e00095b05a4095c008a13,0x2900470d24095c008a14,0x37003600350034003c003a167f1e00167f1e00095b05a4095c001243,0x4500490d24095c001244,0x11d2000031,0x30004b001c001a002d00170eff11d2095b0f000eff0f000880008c23,0x42004c14a40880008c24,0x18004c077f0880008c25,0x2a0028004e00420031004b12b716800fff14a4185b11d20a14000e33]
private def page4 : Pages := .page #[0x9c00be00bf00bb0099009809910b0c10bb123607c5020c085000880b,0xa500c0099e085000880c,0x300c00000085000880d,0xc200a5009e0012009c009b084f099e0ac50f000991020a09f400081b,0xbe00c30b0c09f400081c,0x1000c3000009f400081d,0x1000c400c500be009e00a50000011809f30b0c0ac5099e04aa008623,0xc200c6084f04aa008625,0xa8001e00bc000700a100a0180b1e001c071e000a2502340a6a008a13,0xaa00c80c160a6a008a14,0x500c800000a6a008a15,0xa6005a00c200a500a300be10791252084f099e0f450b0c069c000c23,0xc500cb09f3069c000c25,0xcc004b00c500be00a600a5108f11d209f30b0c1079099e090c008c23,0x5a00cd1252090c008c24,0xc200cd084f090c008c25]
private def page5 : Pages := .branch page3 page4
private def page6 : Pages := .branch page2 page5
private def page7 : Pages := .page #[0x1f001e000a0007001d0004167f1e00185b1e00077f0780095c008a13,0x10028,0x2100200f00095c008a14,0x500200000095c008a15,0x18038,0x38,0x8038,0x260025001f001e00240021167f1e00167f1e000eff0f00095c008e2b,0x10038,0x2800271680095c008e2c,0x230027095b095c008e2d,0x30,0x10030,0x18030,0x2a0028002d002c0026002b12b716800eff1680167f1680095c000e33,0x25002e1e00095c000e34]
private def page8 : Pages := .page #[0x8c009f0c5a0a26008a14,0x5009f00000a26008a15,0x4e005a0099005e003000960fff125207c509d20eff0b9c05b4000c23,0x9c00a2099105b4000c25,0xa3004b009c0096004e005e0f4511d209910b9c0fff09d208b4008c23,0x5a00a4125208b4008c24,0x9900a407c508b4008c25,0xa1008c00a6005a008a004b0a250c5a10791252179b11d208c6000a33,0xa300a70f4508c6000a35,0x8f002500a8001e008d008c1ad11e00180b1e00141f0c5a0a6a008e2b,0x2800a916800a6a008e2c,0xa100a90a250a6a008e2d,0x3b00590010009b003500120000027c0000020a167f0f000bbc00901b,0x9e00ac0ac50bbc00901d,0x3c005600a3004b0052005a095b0bd80f4511d2187f12520880009233,0xa600ae10790880009235]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .page #[0x30005f0eff07f8000a35,0x5000250060001e002a002919131e0016f71e0012b70d2409b6008e2b,0x280061168009b6008e2c,0x230061095b09b6008e2d,0x57003e00500025005400281403168019131e00195b168006a400943b,0x630064131106a400943d,0x18005e00140013001c000d077f09d2000005a4095b078006e2000803,0x5c00660ca606e2000804,0x300020018005e0009005c00000780077f09d20eff0ca606e2000223,0x1c0068095b06e2000225,0x1c005c0069000800180002095b0ca6103d14a4077f0780041000880b,0x5e006a09d2041000880c,0x18005e00150012001c001b077f09d2095b0f00095b05a4095c00081b,0x5c006c0ca6095c00081c,0x60001e000a00070023004816f71e00185b1e00095b03c809b6008a13,0x62006e0cca09b6008a14]
private def page11 : Pages := .page #[0xb900de14410886000e55,0xb900df00e0002500dd00281441157a1cc71e001bc7168006fe00943b,0xd400e1158f06fe00943d,0xd8003600e2004100db00df19dd1e001c8d1e000ac3157a0b42001253,0xb800e30b9c0b42001254,0xb900e314410b42001255,0xe500b81f830b9c00004e]
private def page12 : Pages := .branch page10 page11
private def page13 : Pages := .branch page9 page12
private def page14 : Pages := .branch page6 page13
private def page15 : Pages := .page #[0x8018,0x10000f000e000d000c000b0000078000000780077f0780095c008603,0x10018,0x1200110f00095c008604,0x18000,0x1400110000095c008605,0x8020,0x10020,0x18020,0x180017001500120016000f077f0f00095b0f00077f0780095c00081b,0x20,0x1a00190f00095c00081c,0x1000190000095c00081d,0x18028,0x28,0x8028]
private def page16 : Pages := .page #[0x57003e008f002500790028140316801ad11e001a53168006a400943b,0x8d0090141f06a400943d,0x5008700030083007c007b0000028c000003621ac3137a0b8200040b,0x700921e000b8200040c,0x690092103d0b8200040d,0x300830018005e0069008100000362077f09d2103d0c9806e2000223,0x930095127e06e2000224,0x1c00960069009300180083095b0b9c103d127e077f036207c600880b,0x5e009709d207c600880c,0x30097000007c600880d,0x99005e007f0012001c008507c509d20a830f00095b033c099200081b,0x96009a0b9c099200081c,0x10009a0000099200081d,0x10009b009c0096007f005e0000020a09910b9c0a8309d20300008623,0x99009d07c50300008625,0x8a001e0094000700880087179b1e001bbf1e0009f9028c0a26008a13]
private def page17 : Pages := .branch page15 page16
private def page18 : Pages := .page #[0x30004f0eff0a14000e35,0x3c00450030004b00370042095b0d240eff11d2167f14a40880009233,0x4e00510fff0880009235,0x46003e0030004b0043004212b716800eff11d2185b14a4095c009433,0x4e00530fff095c009435,0x5400410052003600460045195b1e00187f1e0012b70d240aa800144b,0x3e005516800aa800144c,0x3c0055095b0aa800144d,0x52003600350034003c004a187f1e00167f1e00095b03c8095c001243,0x5600580bd8095c001244,0x1252010031,0x4e005a0018004d0030001a0fff1252077f0c240eff0f00052c000c23,0x4b005b11d2052c000c24,0x30004b001c005c004e004d0eff11d2095b0ca60fff0c240880008c23,0x5a005d12520880008c24,0x230029004e005a001f004b095b0d240fff1252167f11d207f8000a33]
private def page19 : Pages := .page #[0xca00aa00cf005a00a8004b0a690c16115b1252180b11d20904000a33,0xcc00d0108f0904000a35,0xb4002500d1001e00ab00aa1b691e0019931e00148f0c160b26008e2b,0x2800d216800b26008e2c,0xca00d20a690b26008e2d,0x3b00b1001000c400ad00120000027a0000011816810f000bbc00901b,0xc700d50cf90bbc00901d,0xb200b800cc004b00af005a095d0b9c108f11d218f912520882009233,0xcf00d7115b0882009235,0xd8003600d6003400b200b119dd1e0018b51e00095d027a0ac4001243,0xb800d90b9c0ac4001244,0x3b00d900000ac4001245,0xb9003e00cc004b00b6005a14411680108f11d21b3312520a6c009433,0xcf00dc115b0a6c009435,0xd4002800dd004100b4003e158f16801bc71e001b6916800886000e53,0x2500de1e000886000e54]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .branch page17 page20
private def page22 : Pages := .page #[0x8030,0x30002e0eff095c000e35,0x40,0x8048,0x10040,0x18040,0x10048,0x18048,0x3700360035003400330032167f1e00167f1e00077f0780095c001243,0x48,0x3900380f00095c001244,0x8040,0x3b00380000095c001245,0x18050,0x50,0x8050]
private def page23 : Pages := .page #[0xaf003600ad0034003c005918f91e0016811e00095b027c095e001243,0x5600b00bd8095e001244,0x3b00b00000095e001245,0xab002800910041008f003e148f16801ac31e001ad116800766000e53,0x5700b314030766000e55,0x57003e00b4002500910028140316801b691e001ac3168006a400943b,0xab00b5148f06a400943d,0xb6004100af0036005700561b331e0018f91e0014030bd80ae400144b,0x3e00b716800ae400144c,0xb200b7095d0ae400144d,0x500a00003009800940093000002340000020c1bbf127e0bca00040b,0x700ba1e000bca00040c,0x6900ba103d0bca00040d,0x30098009900a5006900960000020c07c5099e103d0b9c072a000223,0xbb00bd1236072a000224,0x9c00bd0991072a000225]
private def page24 : Pages := .branch page22 page23
private def page25 : Pages := .page #[0x5006e000009b6008a15,0x700062004e005a0060004b09b50cca0fff125216f711d20858000a33,0x3000710eff0858000a35,0x5000250072001e0063006219131e0017571e0013110cca09fa008e2b,0x280073168009fa008e2c,0x70007309b509fa008e2d,0x750028006500410050003e13af168019b51e0019131680061e000e53,0x5700761403061e000e55,0x57003e0077002500650028140316801a211e0019b5168006a400943b,0x75007813af06a400943d,0x5006f0003006b000a000800000314000005c2185b14a40a8600040b,0x7007a1e000a8600040c,0x69007a103d0a8600040d,0x10006d000e0067001500130000034a000005c4095b05a40a84008603,0x12007d0f000a84008604,0x14007d00000a84008605]
private def page26 : Pages := .branch page24 page25
private def page27 : Pages := .branch page21 page26
private def page28 : Pages := .branch page14 page27
private def data1 : Reader 11 := page28.read (by decide)
private def assumptions1 : List (Fact 11) := [(.bound 6 (.pos .x) 2281),(.bound 6 (.pos .y) 2345)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 231 := segment_of_test 192 39 (by decide +kernel)
private theorem leaf1 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 6) (.pos .x) 2281) (hl2 : Upper (p 6) (.pos .y) 2345) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=230) hs hd ?_ (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 (append_segment part1_144 part1_192))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page29 : Pages := .page #[0x18004d00150073001c001b077f0c24095b0e7c095b05a409c000081b,0x1a00800f0009c000081c,0x100080000009c000081d,0x1f001e000a000700230048167f1e00185b1e00095b03c8095c008a13,0x6f00830ccc095c008a14,0x30004b0082001a005a004d0eff11d209bf0f0012530c2408de008c23,0x42008514a408de008c24,0x710025001f001e002a006f1a5d1e00167f1e0012b70ccc095c008e2b,0x7a008715fc095c008e2c,0x2a007a005a00420071004b12b715fc125314a41a5d11d20b6c000e33,0x3000890eff0b6c000e35,0x3b007500100081003500730000016c00000540167f0e7c0ac800901b,0x77008b18c00ac800901c,0x78003600350077003c00751bbf1e00167f18c0095b016c095c001243,0x7c008d0aba095c001244,0x3c007c003b008e00780077095b0aba0000015e1bbf18c0055c009243]
private def page30 : Pages := .branch page0 page29
private def page31 : Pages := .page #[0x3b008e001000bc003500b20000015e0000044e167f0da00b3200901b,0x9000c018a40b3200901c,0x500ae000300b900b500b4000003360000032219f913060b8e00040b,0x700c21e000b8e00040c,0x900c20eff0b8e00040d,0x1000bc000e000d001500b70000044e00000780095b0444095c008603,0xc100c50d72095c008604,0x300b900ba00bf0009001a0000032208310afe0eff0f0004ca000223,0xc300c7127204ca000224,0xbd00c70ab104ca000225,0xbd00c800c900c300ba00b90ab10da80f7b127208310322092600880b,0xbf00ca0afe092600880c,0x300ca0000092600880d,0xcc00bf001500c100bd00bc09250afe095b0d720ab1044e0b3200081b,0xc800cd0da80b3200081c,0x1000cd00000b3200081d]
private def page32 : Pages := .branch page3 page31
private def page33 : Pages := .branch page30 page32
private def page34 : Pages := .page #[0x93009f15ee095c008e2c,0x3b008e001000990035008c0000015e000004e6167f0df80af200901b,0x9000a118a40af200901c,0x5009c00030097000a000800000344000006c2185b14a409e800040b,0x700a31e0009e800040c,0x900a30eff09e800040d,0x100099000e000d00150095000004e600000780095b049c095c008603,0xa200a60db2095c008604,0x9a001a000900a4001800970a190f000eff1418077f06c206a200880b,0x9e00a80b7606a200880c,0x18009e001500a2009a0099077f0b76095b0db20a1904e60a4400081b,0x1a00aa0f000a4400081c,0x1000aa00000a4400081d,0x1f001e00a500070023009c167f1e0018e71e00095b0344095c008a13,0xa000ad0c92095c008a14,0x30004b00ac001a005a009e0eff11d20a430f0012530b760950008c23]
private def page35 : Pages := .branch page7 page34
private def page36 : Pages := .page #[0x5a005f1253095c009435,0x600041005e0036005700561baf1e001ad31e0014030bd80b9200144b,0x3e006116800b9200144c,0x3c0061095b0b9200144d,0x5e003600350034003c00591ad31e00167f1e00095b027c095c001243,0x6200640aee095c001244,0x3c0062003b0065005e0034095b0aee000001921ad31e0004ee009243,0x3600661e0004ee009244,0x350066167f04ee009245,0x63003e005c00250060002814ed16801a3d1e001baf168007d800943b,0x4100691e0007d800943c,0x60004100680036006300621baf1e001b6d1e0014ed0aee0bb800144b,0x3e006b16800bb800144c,0x3c006b095b0bb800144d,0x5c0025001f001e002a00291a3d1e00167f1e0012b70d24095c008e2b,0x6a006e1628095c008e2c]
private def page37 : Pages := .page #[0x1400de0000099c008605,0x300cb00cc00d100c900c8000001d809250aa40f7b0da80588000223,0xc300e112720588000224,0xcf00e10b310588000225,0xcf00e200e300c300cc00cb0b310cea10b91272092501d8098e00880b,0xd100e40aa4098e00880c,0x300e40000098e00880d,0xe600d100e000d400cf00ce098d0aa4099b0ce60b3102760b8400081b,0xe200e70cea0b8400081c,0x1000e700000b8400081d,0xd2004200e600d1003000e2132514a4098d0aa40eff0cea0492000c23,0xd600ea11660492000c24,0xe900ea0b830492000c25,0xec00d600e900eb00d200d1101511660b830cd413250aa40a74008c23,0x4200ed14a40a74008c24,0xe600ed098d0a74008c25]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .branch page35 page38
private def page40 : Pages := .branch page33 page39
private def page41 : Pages := .page #[0x36008f1e00055c009244,0x35008f167f055c009245,0x7d003e008a00250060007a152116801a6b1e001baf15fc081200943b,0x4100921e00081200943c,0x100081000e000d0015007f0000054000000780095b0520095c008603,0x8c00940df8095c008604,0x82001a000900080018000209bf0f000eff14a4077f0780050400880b,0x8600960bc6050400880c,0x1800860015008c00820081077f0bc6095b0df809bf05400a1a00081b,0x1a00980f000a1a00081c,0x10009800000a1a00081d,0x1f001e000a000700230084167f1e00185b1e00095b0370095c008a13,0x88009b0ca0095c008a14,0x30004b009a001a005a00860eff11d20a190f0012530bc6092e008c23,0x42009d14a4092e008c24,0x8a0025001f001e002a00881a6b1e00167f1e0012b70ca0095c008e2b]
private def page42 : Pages := .branch page15 page41
private def page43 : Pages := .page #[0x30004f0eff0a14000e35,0x3c00450030004b00370042095b0d240eff11d2167f14a40880009233,0x4e00510fff0880009235,0x46003e0030004b0043004212b716800eff11d2185b14a4095c009433,0x4e00530fff095c009435,0x5400410052003600460045195b1e00187f1e0012b70d240aa800144b,0x3e005516800aa800144c,0x3c0055095b0aa800144d,0x52003600350034003c004a187f1e00167f1e00095b03c8095c001243,0x5600580bd8095c001244,0x1253018031,0x2a0028005a00420050004b12b71680125314a4191311d20b3e000e33,0x30005b0eff0b3e000e35,0x3c00560030004b00520042095b0bd80eff11d2187f14a40880009233,0x5a005d12530880009235,0x57003e0030004b00540042140316800eff11d2195b14a4095c009433]
private def page44 : Pages := .page #[0x30004b00cf00c8005a00bf0eff11d20b310da812530afe0a00008c23,0x4200d014a40a00008c24,0xcc00d009250a00008c25,0x3b008e001000ce003500c10000015e00000276167f0d720bbe00901b,0x9000d318a40bbe00901c,0x60004100d20042007d004b1baf1e00132514a4152111d2051a001433,0x3e00d51680051a001434,0x7d003e003000d600600042152116800eff11661baf14a4095c009433,0xd200d71325095c009435,0xd8004100910036007d007c1c811e001bdb1e0015210aba0bce00144b,0x3e00d916800bce00144c,0x3c00d9095b0bce00144d,0x300cb001400c600c9000d000001d8000004160f7b07800b46000203,0xc300dc12720b46000204,0x1000ce000e00dd001500c6000002760000072c095b0416099c008603,0xd400de0ce6099c008604]
private def page45 : Pages := .branch page43 page44
private def page46 : Pages := .branch page42 page45
private def page47 : Pages := .page #[0x4200af14a40950008c24,0x3b008e001000ab003500a20000015e000004bc167f0db20b0400901b,0x9000b118a40b0400901c,0x500ae000300a900a500a400000336000004d418e714180afa00040b,0x700b31e000afa00040c,0x900b30eff0afa00040d,0x1000ab000e000d001500a7000004bc00000780095b0456095c008603,0xb200b60da0095c008604,0xac001a000900b4001800a90a430f000eff1306077f04d4083200880b,0xb000b80b54083200880c,0x300b80000083200880d,0xba00b0001500b200ac00ab08310b54095b0da00a4304bc0ab200081b,0x1a00bb0f000ab200081c,0x1000bb00000ab200081d,0x30004b00bd001a005a00b00eff11d20ab10f0012530b5409a6008c23,0x4200be14a409a6008c24]
private def page48 : Pages := .branch page22 page47
private def page49 : Pages := .page #[0x2a006a005a0042005c004b12b71628125314a41a3d11d20b5e000e33,0x3000700eff0b5e000e35,0x3b00650010001b0035001200000192000005a4167f0f000a9600901b,0x67007219120a9600901c,0x68003600350067003c00651b6d1e00167f1912095b0192095c001243,0x6c00740ac8095c001244,0x3c006c003b007500680067095b0ac80000016c1b6d19120540009243,0x3600761e000540009244,0x350076167f0540009245,0x6d003e007100250060006a151316801a5d1e001baf1628080400943b,0x4100791e00080400943c,0x60004100780036006d006c1baf1e001bbf1e0015130ac80bc600144b,0x3e007b16800bc600144c,0x3c007b095b0bc600144d,0x10001b000e000d00150013000005a400000780095b05a4095c008603,0x73007e0e7c095c008604]
private def page50 : Pages := .page #[0xef004200d8004100ec003e140114a41c811e001015168006a2000c53,0xd600f0116606a2000c54,0xdb00f0152906a2000c55,0xf200d61bcb1166000036]
private def page51 : Pages := .branch page49 page50
private def page52 : Pages := .branch page48 page51
private def page53 : Pages := .branch page46 page52
private def page54 : Pages := .branch page40 page53
private def data2 : Reader 11 := page54.read (by decide)
private def assumptions2 : List (Fact 11) := [(.bound 6 (.pos .x) 2281),(.bound 6 (.neg .y) (-2346))]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part2_144 : Segment initial assumptions2 data2 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part2_192 : Segment initial assumptions2 data2 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part2_240 : Segment initial assumptions2 data2 240 244 := segment_of_test 240 4 (by decide +kernel)
private theorem leaf2 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 6) (.pos .x) 2281) (hr2 : Upper (p 6) (.neg .y) (-2346)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=243) hs hd ?_ (append_segment (append_segment part2_0 (append_segment part2_48 part2_96)) (append_segment part2_144 (append_segment part2_192 part2_240))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page55 : Pages := .page #[0x3f003e0030002f003d002c0eff16800eff14a4167f1680095c009433,0x10050,0x4100401e00095c009434,0x2d00400eff095c009435,0x43004100370036003f0039185b1e00167f1e000eff0f00095c00144b,0x3e00441680095c00144c,0x3c0044095b095c00144d,0x1f001e000a000700230022167f1e00185b1e00095b05a4095c008a13,0x2900470d24095c008a14,0x37003600350034003c003a167f1e00167f1e00095b05a4095c001243,0x4500490d24095c001244,0x11d3008031,0x2a0028002d00420031002f12b716800eff14a4185b14a4095c000e33,0x4b004c11d3095c000e35,0x46003e004b002f0043004212b7168011d314a4185b14a40b0c009433,0x41004e1e000b0c009434]
private def page56 : Pages := .branch page0 page55
private def page57 : Pages := .page #[0x5a005e00050059005c00070a950b0e000001001a6b1e0004a6000a13,0x1e00601e0004a6000a14,0xa0060185b04a6000a15,0x62001e000a0061005a00591d011e00185b195a0a9501000a96008a13,0x5e00630b0e0a96008a14,0x5006400030002000a00080000007800000780185b14a4095c00040b,0x610065195a095c00040c,0x90066000a0061000300640eff0ffe185b195a00000078060e008213,0x500670000060e008215,0x680002001800520009001a060d0780077f0ee40eff0f00081c000223,0x6600690ffe081c000224,0x1c0069095b081c000225,0x6b006611770ffe00000e]
private def page58 : Pages := .branch page7 page57
private def page59 : Pages := .branch page56 page58
private def page60 : Pages := .page #[0x2d004e0eff0b0c009435,0x4b002f001c001a002d001711d314a4095b0f000eff0f000410008c23,0x4f005112f40410008c24,0x230029002d004f001f002f095b0d240eff12f4167f14a40732000a33,0x4b005311d30732000a35,0x4d00250054001e002a00291b2f1e0019051e0012b70d240aea008e2b,0x28005516800aea008e2c,0x230055095b0aea008e2d,0x54001e000a00070023004819051e00185b1e00095b03c80a96008a13,0x5600580b960a96008a14,0x5005800000a96008a15,0x5a0056002d004f0054002f0a950b960eff12f4190514a40898000a33,0x4b005b11d30898000a35,0x4d0025005c001e005700561b2f1e001a6b1e0014450b960b72008e2b,0x28005d16800b72008e2c,0x5a005d0a950b72008e2d]
private def page61 : Pages := .branch page15 page60
private def page62 : Pages := .branch page61 page22
private def page63 : Pages := .branch page59 page62
private def data3 : Reader 11 := page63.read (by decide)
private def assumptions3 : List (Fact 11) := [(.bound 6 (.neg .x) (-2282))]
private theorem part3_0 : Segment initial assumptions3 data3 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part3_48 : Segment initial assumptions3 data3 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part3_96 : Segment initial assumptions3 data3 96 109 := segment_of_test 96 13 (by decide +kernel)
private theorem leaf3 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 6) (.neg .x) (-2282)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions3) (read:=data3) (last:=108) hs hd ?_ (append_segment part3_0 (append_segment part3_48 part3_96)) (by decide +kernel)
  unfold assumptions3
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 6) .x 2281 with hl1 | hr1
  · rcases alternatives (p 6) .y 2345 with hl2 | hr2
    · exact leaf1 p hs hd hl1 hl2
    · exact leaf2 p hs hd hl1 hr2
  · exact leaf3 p hs hd hr1
end CirclePackingQuarter.C00000000070C0B0D

open CirclePackingTileOctagons
namespace CirclePackingQuarter.C00000000070D0A0D
set_option maxHeartbeats 16000000
set_option maxRecDepth 65536
private def v0 : Box := ⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩
private def v1 : Box := ⟨⟨1920,2880⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v2 : Box := ⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v3 : Box := ⟨⟨960,1920⟩,⟨960,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v4 : Box := ⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v5 : Box := ⟨⟨0,960⟩,⟨1920,2880⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v6 : Box := ⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v7 : Box := ⟨⟨2880,3840⟩,⟨1920,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v8 : Box := ⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v9 : Box := ⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v10 : Box := ⟨⟨1920,2880⟩,⟨2880,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v11 : Box := ⟨⟨1920,2642⟩,⟨0,960⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v12 : Box := ⟨⟨3118,3840⟩,⟨0,722⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v13 : Box := ⟨⟨2880,3840⟩,⟨1198,1682⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v14 : Box := ⟨⟨0,960⟩,⟨1920,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v15 : Box := ⟨⟨1920,2642⟩,⟨1920,2642⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v16 : Box := ⟨⟨3118,3840⟩,⟨2396,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v17 : Box := ⟨⟨0,722⟩,⟨3118,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v18 : Box := ⟨⟨1198,1682⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v19 : Box := ⟨⟨2396,2880⟩,⟨3118,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v20 : Box := ⟨⟨3118,3840⟩,⟨0,484⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v21 : Box := ⟨⟨0,484⟩,⟨3118,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v22 : Box := ⟨⟨1920,2281⟩,⟨1920,2642⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v23 : Box := ⟨⟨0,926⟩,⟨1920,2616⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v24 : Box := ⟨⟨0,249⟩,⟨3144,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v25 : Box := ⟨⟨1341,1590⟩,⟨3092,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v26 : Box := ⟨⟨2580,2880⟩,⟨3273,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v27 : Box := ⟨⟨2880,3840⟩,⟨1198,1635⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v28 : Box := ⟨⟨0,918⟩,⟨1920,2616⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v29 : Box := ⟨⟨1920,2281⟩,⟨1920,2626⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v30 : Box := ⟨⟨3202,3840⟩,⟨2396,2833⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v31 : Box := ⟨⟨0,176⟩,⟨3144,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v32 : Box := ⟨⟨1363,1517⟩,⟨3134,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v33 : Box := ⟨⟨2726,2880⟩,⟨3403,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v34 : Box := ⟨⟨3118,3840⟩,⟨0,437⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v35 : Box := ⟨⟨0,910⟩,⟨1920,2610⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v36 : Box := ⟨⟨1920,2281⟩,⟨1920,2610⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v37 : Box := ⟨⟨3246,3840⟩,⟨2396,2784⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v38 : Box := ⟨⟨0,146⟩,⟨3150,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v39 : Box := ⟨⟨1371,1509⟩,⟨3150,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v40 : Box := ⟨⟨2742,2880⟩,⟨3452,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v41 : Box := ⟨⟨3118,3840⟩,⟨0,388⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v42 : Box := ⟨⟨2880,3840⟩,⟨1198,1586⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v43 : Box := ⟨⟨0,910⟩,⟨1920,2604⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v44 : Box := ⟨⟨1920,2281⟩,⟨1920,2604⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v45 : Box := ⟨⟨3262,3840⟩,⟨2396,2767⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v46 : Box := ⟨⟨0,135⟩,⟨3156,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v47 : Box := ⟨⟨1374,1506⟩,⟨3156,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v48 : Box := ⟨⟨2748,2880⟩,⟨3469,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v49 : Box := ⟨⟨2880,3840⟩,⟨1198,1569⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v50 : Box := ⟨⟨0,907⟩,⟨1920,2602⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v51 : Box := ⟨⟨1920,2281⟩,⟨1920,2602⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v52 : Box := ⟨⟨3268,3840⟩,⟨2396,2761⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v53 : Box := ⟨⟨0,131⟩,⟨3158,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v54 : Box := ⟨⟨1375,1505⟩,⟨3158,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v55 : Box := ⟨⟨2750,2880⟩,⟨3475,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v56 : Box := ⟨⟨3118,3840⟩,⟨0,371⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v57 : Box := ⟨⟨2880,3840⟩,⟨1198,1563⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v58 : Box := ⟨⟨0,906⟩,⟨1920,2601⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v59 : Box := ⟨⟨1920,2281⟩,⟨1920,2601⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v60 : Box := ⟨⟨3270,3840⟩,⟨2396,2759⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v61 : Box := ⟨⟨0,129⟩,⟨3159,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v62 : Box := ⟨⟨1376,1505⟩,⟨3159,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v63 : Box := ⟨⟨2750,2880⟩,⟨3477,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v64 : Box := ⟨⟨3118,3840⟩,⟨0,365⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v65 : Box := ⟨⟨2880,3840⟩,⟨1198,1561⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v66 : Box := ⟨⟨0,905⟩,⟨1920,2600⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
private def v67 : Box := ⟨⟨1920,2281⟩,⟨1920,2600⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v68 : Box := ⟨⟨3272,3840⟩,⟨2396,2759⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v69 : Box := ⟨⟨0,128⟩,⟨3160,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v70 : Box := ⟨⟨1376,1504⟩,⟨3160,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v71 : Box := ⟨⟨2752,2880⟩,⟨3477,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v72 : Box := ⟨⟨3118,3840⟩,⟨0,361⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v73 : Box := ⟨⟨2880,3840⟩,⟨1198,1559⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v74 : Box := ⟨⟨3272,3840⟩,⟨2396,2757⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v75 : Box := ⟨⟨2752,2880⟩,⟨3479,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v76 : Box := ⟨⟨1376,1504⟩,⟨3160,3500⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v77 : Box := ⟨⟨1920,2600⟩,⟨0,905⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v78 : Box := ⟨⟨3160,3840⟩,⟨0,151⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v79 : Box := ⟨⟨3028,3840⟩,⟨1303,1454⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v80 : Box := ⟨⟨1920,2281⟩,⟨1920,2260⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v81 : Box := ⟨⟨3502,3840⟩,⟨2501,2757⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v82 : Box := ⟨⟨2752,2880⟩,⟨3584,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v83 : Box := ⟨⟨1920,2600⟩,⟨0,884⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v84 : Box := ⟨⟨3120,3348⟩,⟨1303,1401⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v85 : Box := ⟨⟨3732,3840⟩,⟨2659,2757⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v86 : Box := ⟨⟨1376,1484⟩,⟨3160,3448⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v87 : Box := ⟨⟨2752,2860⟩,⟨3742,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v88 : Box := ⟨⟨1920,2585⟩,⟨0,884⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v89 : Box := ⟨⟨3747,3840⟩,⟨0,45⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v90 : Box := ⟨⟨3161,3213⟩,⟨1356,1401⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v91 : Box := ⟨⟨2245,1972⟩,⟨2183,2260⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v92 : Box := ⟨⟨1376,1103⟩,⟨3160,3448⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v93 : Box := ⟨⟨1376,1504⟩,⟨3501,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v94 : Box := ⟨⟨3388,3840⟩,⟨2396,2652⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v95 : Box := ⟨⟨0,12⟩,⟨3160,3185⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩
private def v96 : Box := ⟨⟨4382,1388⟩,⟨3815,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩
private def v97 : Box := ⟨⟨2868,(-126)⟩,⟨3584,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v98 : Box := ⟨⟨2282,2642⟩,⟨1920,2642⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v99 : Box := ⟨⟨3118,3245⟩,⟨0,128⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v100 : Box := ⟨⟨3713,3840⟩,⟨1355,1415⟩,⟨3840,5760⟩,⟨960,2880⟩⟩
private def v101 : Box := ⟨⟨2282,2642⟩,⟨1920,2426⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩
private def v102 : Box := ⟨⟨3480,3840⟩,⟨2820,2880⟩,⟨4800,6720⟩,⟨0,1920⟩⟩
private def v103 : Box := ⟨⟨2396,2880⟩,⟨3334,3840⟩,⟨4800,6720⟩,⟨(-1920),0⟩⟩
private def v104 : Box := ⟨⟨1982,2047⟩,⟨775,836⟩,⟨1920,3840⟩,⟨960,2880⟩⟩
private def v105 : Box := ⟨⟨3118,3245⟩,⟨0,60⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩
private def v106 : Box := ⟨⟨1320,1025⟩,⟨1859,1920⟩,⟨1920,3840⟩,⟨(-960),960⟩⟩
private def v107 : Box := ⟨⟨0,(-295)⟩,⟨1920,2642⟩,⟨1920,3840⟩,⟨(-2880),(-960)⟩⟩
def initial : Vector Box 11 := ⟨#[v0,v1,v2,v3,v4,v5,v6,v7,v8,v9,v10],rfl⟩
private def e1 : List (Edit 11) := [.pair 1 2 .x 1198,.pair 2 4 .y 1198,.pair 4 7 .y 1198,.pair 6 7 .x 1198,.pair 5 8 .y 1198,.pair 8 9 .x 1198,.pair 6 10 .y 1198,.pair 9 10 .x 1198]
private def s1 : Vector Box 11 := ⟨#[v0,v11,v12,v3,v13,v14,v15,v16,v17,v18,v19],rfl⟩
private theorem c1 : e1.foldl (perform 1536) initial = s1 := by decide +kernel
private def e2 : List (Edit 11) := [.pair 2 4 .y 1198,.pair 8 9 .x 1198]
private def s2 : Vector Box 11 := ⟨#[v0,v11,v20,v3,v13,v14,v15,v16,v21,v18,v19],rfl⟩
private theorem c2 : e2.foldl (perform 1536) s1 = s2 := by decide +kernel
private def b3 : Vector Box 11 := ⟨#[v0,v11,v20,v3,v13,v14,v22,v16,v21,v18,v19],rfl⟩
private theorem bc3 : lowerBranch s2 6 .x 2281 = b3 := by decide +kernel
private def e4 : List (Edit 11) := [.pair 5 6 .x 1355,.pair 5 8 .y 1224,.pair 6 9 .y 1088,.pair 8 9 .x 1290,.pair 9 10 .x 1290,.pair 6 9 .y 1172,.pair 8 9 .x 1341,.pair 7 10 .y 877]
private def s4 : Vector Box 11 := ⟨#[v0,v11,v20,v3,v13,v23,v22,v16,v24,v25,v26],rfl⟩
private theorem c4 : e4.foldl (perform 1536) b3 = s4 := by decide +kernel
private def e5 : List (Edit 11) := [.pair 9 10 .x 1341,.pair 6 9 .y 1214,.pair 8 9 .x 1363,.pair 10 7 .x 520,.pair 7 10 .y 1007,.pair 9 10 .x 1363,.pair 5 6 .x 1363,.pair 4 7 .y 1198]
private def s5 : Vector Box 11 := ⟨#[v0,v11,v20,v3,v27,v28,v29,v30,v31,v32,v33],rfl⟩
private theorem c5 : e5.foldl (perform 1536) s4 = s5 := by decide +kernel
private def e6 : List (Edit 11) := [.pair 5 8 .y 1230,.pair 6 9 .y 1230,.pair 8 9 .x 1371,.pair 10 7 .x 520,.pair 7 10 .y 1056,.pair 9 10 .x 1371,.pair 2 4 .y 1198,.pair 5 6 .x 1371]
private def s6 : Vector Box 11 := ⟨#[v0,v11,v34,v3,v27,v35,v36,v37,v38,v39,v40],rfl⟩
private theorem c6 : e6.foldl (perform 1536) s5 = s6 := by decide +kernel
private def e7 : List (Edit 11) := [.pair 4 7 .y 1198,.pair 5 8 .y 1236,.pair 6 9 .y 1236,.pair 8 9 .x 1374,.pair 10 7 .x 520,.pair 7 10 .y 1073,.pair 9 10 .x 1374,.pair 2 4 .y 1198]
private def s7 : Vector Box 11 := ⟨#[v0,v11,v41,v3,v42,v43,v44,v45,v46,v47,v48],rfl⟩
private theorem c7 : e7.foldl (perform 1536) s6 = s7 := by decide +kernel
private def e8 : List (Edit 11) := [.pair 5 6 .x 1374,.pair 4 7 .y 1198,.pair 5 8 .y 1238,.pair 6 9 .y 1238,.pair 8 9 .x 1375,.pair 10 7 .x 520,.pair 7 10 .y 1079,.pair 9 10 .x 1375]
private def s8 : Vector Box 11 := ⟨#[v0,v11,v41,v3,v49,v50,v51,v52,v53,v54,v55],rfl⟩
private theorem c8 : e8.foldl (perform 1536) s7 = s8 := by decide +kernel
private def e9 : List (Edit 11) := [.pair 2 4 .y 1198,.pair 5 6 .x 1375,.pair 4 7 .y 1198,.pair 5 8 .y 1239,.pair 6 9 .y 1239,.pair 8 9 .x 1376,.pair 10 7 .x 520,.pair 7 10 .y 1081]
private def s9 : Vector Box 11 := ⟨#[v0,v11,v56,v3,v57,v58,v59,v60,v61,v62,v63],rfl⟩
private theorem c9 : e9.foldl (perform 1536) s8 = s9 := by decide +kernel
private def e10 : List (Edit 11) := [.pair 9 10 .x 1376,.pair 2 4 .y 1198,.pair 5 6 .x 1376,.pair 4 7 .y 1198,.pair 5 8 .y 1240,.pair 6 9 .y 1240,.pair 8 9 .x 1376,.pair 10 7 .x 520]
private def s10 : Vector Box 11 := ⟨#[v0,v11,v64,v3,v65,v66,v67,v68,v69,v70,v71],rfl⟩
private theorem c10 : e10.foldl (perform 1536) s9 = s10 := by decide +kernel
private def e11 : List (Edit 11) := [.pair 7 10 .y 1083,.pair 2 4 .y 1198,.pair 4 7 .y 1198,.pair 2 4 .y 1198]
private def s11 : Vector Box 11 := ⟨#[v0,v11,v72,v3,v73,v66,v67,v74,v69,v70,v75],rfl⟩
private theorem c11 : e11.foldl (perform 1536) s10 = s11 := by decide +kernel
private def b12 : Vector Box 11 := ⟨#[v0,v11,v72,v3,v73,v66,v67,v74,v69,v76,v75],rfl⟩
private theorem bc12 : lowerBranch s11 9 .y 3500 = b12 := by decide +kernel
private def e13 : List (Edit 11) := [.pair 6 9 .y 1240,.pair 1 6 .y 1355,.pair 6 4 .x 1108,.pair 4 7 .y 1303,.pair 10 7 .x 750,.pair 7 10 .y 1083,.pair 1 2 .x 1240,.pair 2 4 .y 1303]
private def s13 : Vector Box 11 := ⟨#[v0,v77,v78,v3,v79,v66,v80,v81,v69,v76,v82],rfl⟩
private theorem c13 : e13.foldl (perform 1536) b12 = s13 := by decide +kernel
private def e14 : List (Edit 11) := [.pair 1 6 .y 1376,.pair 6 4 .x 1200,.pair 4 7 .x 492,.pair 4 7 .y 1356,.pair 10 7 .x 980,.pair 7 10 .y 1083,.pair 9 10 .x 1376,.pair 9 10 .y 392]
private def s14 : Vector Box 11 := ⟨#[v0,v83,v78,v3,v84,v66,v80,v85,v69,v86,v87],rfl⟩
private theorem c14 : e14.foldl (perform 1536) s13 = s14 := by decide +kernel
private def e15 : List (Edit 11) := [.pair 1 2 .x 1255,.pair 4 2 .x 627,.pair 2 4 .y 1356,.pair 6 4 .x 1241,.pair 4 6 .y 827,.pair 9 6 .x 869]
private def s15 : Vector Box 11 := ⟨#[v0,v88,v89,v3,v90,v66,v91,v85,v69,v92,v87],rfl⟩
private theorem c15 : e15.foldl (perform 1536) s14 = s15 := by decide +kernel
private theorem n12 : ¬ ∃ p : Fin 11 → Point, fits b12 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h13 := edits_sound h0 hd e13
  rw [c13] at h13
  have h14 := edits_sound h13 hd e14
  rw [c14] at h14
  have h15 := edits_sound h14 hd e15
  rw [c15] at h15
  have inv : ((s15[6]).span .x).hi < ((s15[6]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h15 6) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private def b16 : Vector Box 11 := ⟨#[v0,v11,v72,v3,v73,v66,v67,v74,v69,v93,v75],rfl⟩
private theorem bc16 : upperBranch s11 9 .y 3500 = b16 := by decide +kernel
private def e17 : List (Edit 11) := [.pair 9 10 .x 1492,.pair 8 9 .x 1376,.pair 8 9 .y 655,.pair 10 7 .x 520,.pair 7 10 .y 1188,.pair 10 9 .x 1514]
private def s17 : Vector Box 11 := ⟨#[v0,v11,v72,v3,v73,v66,v67,v94,v95,v96,v97],rfl⟩
private theorem c17 : e17.foldl (perform 1536) b16 = s17 := by decide +kernel
private theorem n16 : ¬ ∃ p : Fin 11 → Point, fits b16 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h17 := edits_sound h0 hd e17
  rw [c17] at h17
  have inv : ((s17[9]).span .x).hi < ((s17[9]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h17 9) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
private theorem n3 : ¬ ∃ p : Fin 11 → Point, fits b3 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h4 := edits_sound h0 hd e4
  rw [c4] at h4
  have h5 := edits_sound h4 hd e5
  rw [c5] at h5
  have h6 := edits_sound h5 hd e6
  rw [c6] at h6
  have h7 := edits_sound h6 hd e7
  rw [c7] at h7
  have h8 := edits_sound h7 hd e8
  rw [c8] at h8
  have h9 := edits_sound h8 hd e9
  rw [c9] at h9
  have h10 := edits_sound h9 hd e10
  rw [c10] at h10
  have h11 := edits_sound h10 hd e11
  rw [c11] at h11
  rcases branch_choice h11 9 .y 3500 with hb | hb
  · rw [bc12] at hb
    exact n12 ⟨p,hb,hd⟩
  · rw [bc16] at hb
    exact n16 ⟨p,hb,hd⟩
private def b18 : Vector Box 11 := ⟨#[v0,v11,v20,v3,v13,v14,v98,v16,v21,v18,v19],rfl⟩
private theorem bc18 : upperBranch s2 6 .x 2281 = b18 := by decide +kernel
private def e19 : List (Edit 11) := [.pair 6 7 .x 1198,.pair 6 10 .y 1414,.pair 6 4 .x 921,.pair 4 7 .y 1397,.pair 2 4 .y 1355,.pair 6 4 .x 1100,.pair 4 7 .y 1465,.pair 2 4 .x 595]
private def s19 : Vector Box 11 := ⟨#[v0,v11,v99,v3,v100,v14,v101,v102,v21,v18,v103],rfl⟩
private theorem c19 : e19.foldl (perform 1536) b18 = s19 := by decide +kernel
private def e20 : List (Edit 11) := [.pair 2 4 .y 1355,.pair 1 2 .x 1198,.pair 2 1 .y 775,.pair 3 1 .x 1022,.pair 1 3 .y 1084,.pair 5 3 .x 1320]
private def s20 : Vector Box 11 := ⟨#[v0,v104,v105,v106,v100,v107,v101,v102,v21,v18,v103],rfl⟩
private theorem c20 : e20.foldl (perform 1536) s19 = s20 := by decide +kernel
private theorem n18 : ¬ ∃ p : Fin 11 → Point, fits b18 p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h19 := edits_sound h0 hd e19
  rw [c19] at h19
  have h20 := edits_sound h19 hd e20
  rw [c20] at h20
  have inv : ((s20[3]).span .x).hi < ((s20[3]).span .x).lo := by decide
  obtain ⟨hl,hh⟩ := Box.holds_span (h20 3) .x
  exact (not_lt_of_ge (hl.trans hh)) inv
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,h0,hd⟩
  have h1 := edits_sound h0 hd e1
  rw [c1] at h1
  have h2 := edits_sound h1 hd e2
  rw [c2] at h2
  rcases branch_choice h2 6 .x 2281 with hb | hb
  · rw [bc3] at hb
    exact n3 ⟨p,hb,hd⟩
  · rw [bc18] at hb
    exact n18 ⟨p,hb,hd⟩
end CirclePackingQuarter.C00000000070D0A0D

open CirclePackingTileOctagons CirclePackingSignedBounds CirclePackingDeductionTable
namespace CirclePackingQuarter.C000000000B060D0B
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
def initial : Vector Box 11 := ⟨#[⟨⟨0,960⟩,⟨0,960⟩,⟨0,1920⟩,⟨(-960),960⟩⟩,⟨⟨960,1920⟩,⟨0,960⟩,⟨960,2880⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨0,960⟩,⟨2880,4800⟩,⟨1920,3840⟩⟩,⟨⟨0,960⟩,⟨960,1920⟩,⟨960,2880⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨960,1920⟩,⟨2880,4800⟩,⟨0,1920⟩⟩,⟨⟨2880,3840⟩,⟨960,1920⟩,⟨3840,5760⟩,⟨960,2880⟩⟩,⟨⟨960,1920⟩,⟨1920,2880⟩,⟨2880,4800⟩,⟨(-1920),0⟩⟩,⟨⟨1920,2880⟩,⟨1920,2880⟩,⟨3840,5760⟩,⟨(-960),960⟩⟩,⟨⟨0,960⟩,⟨2880,3840⟩,⟨2880,4800⟩,⟨(-3840),(-1920)⟩⟩,⟨⟨960,1920⟩,⟨2880,3840⟩,⟨3840,5760⟩,⟨(-2880),(-960)⟩⟩,⟨⟨2880,3840⟩,⟨2880,3840⟩,⟨5760,7680⟩,⟨(-960),960⟩⟩],rfl⟩
private def page0 : Pages := .page #[0x0,0x8008,0x10000,0x18000,0x10008,0x18008,0x5000400030002000100000000078000000780077f0780095c000203,0x8,0x700060f00095c000204,0x8000,0x900060000095c000205,0x18018,0x18,0x8018,0xd000c00090008000b000200000780000005a4077f0780095c008603,0x10018]
private def page1 : Pages := .page #[0x303fe00000bbc008605,0x23f03cf0ab2139e1e500002420022,0x3c503cf08ff139e0a9e0002630022,0x23f03c20ab2112306710002478022,0x3c5023f000503c403c203c108ff0ab2000001b211230e38056c00080b,0x3cf0404139e056c00080c,0x3fa04040bb9056c00080d,0x40603cf03fa040503c503c41125139e0bb90e3208ff01b2090800880b,0x23f04070ab2090800880c,0x504070000090800880d,0x403040203f703f603c803c706710a9e0a050e381abd0f4c0f1001080b,0x401040a1e500f1001080c,0x3f5040a0bb70f1001080d,0x1b03cc0409023f03ca03cf0000059809070ab2168f139e056c000423,0x406040d1125056c000425,0x3d00016040e001403cd03cc1b851e0016911e0009670598096a008a13]
private def page2 : Pages := .branch page0 page1
private def page3 : Pages := .page #[0xd01fe0000086a000c1d,0x200016d000d01ff018e01e508690ab20000024810db0e94056c008c1b,0x1f2020113fc056c008c1c,0x1fd01a501f701f601e801e70b9606290e9409231a230ffe0eb8010c1b,0x1fc02031eae0eb8010c1c,0x19f02030b6f0eb8010c1d,0x1fb0153020501fc01ea01a51817213a1a271eae03c506290f68018833,0x1fd02060b960f68018835,0x16101ee119d12fb2499000266803a,0x2801ee168012fb0384000247803a,0x1610028018e01f201ee016d119d168010db13fc12fb0ab20a96000e33,0x200020a08690a96000e35,0x20501fc017d004401fd01f01a271eae167f23a40b9614330e0c018c43,0x1a5020c06290e0c018c44,0x3f00330200016d01f301f2095b0f0008690ab21adf13fc0a06009233,0x36020e1e000a06009234]
private def page4 : Pages := .page #[0x5fa05e305ff003605f805dc15b116761dbd1e0014ed0d5c08a6000e4b,0x5a30600152e08a6000e4c,0x5fc06000c6b08a6000e4d,0x5fc0601060205a305ff05e30c6b0c881511152e1dbd1676083200923b,0x3606031e00083200923c,0x5fa060315b1083200923d,0x505ee000305e905e705e600000182000000f80bd7024a0be6000203,0x56006060e220be6000204,0x9060600000be6000205,0xd05f10009060705ea05e90000005e0000023c0bc500f80bc8008603,0x5f406090c4e0bc8008604,0x3060900000bc8008605,0x5f505fe060b05f405f205f1125312960bc70c4e09ab005e09e0000c1b,0x5f7060c09ec09e0000c1c,0xd060c000009e0000c1d,0x60e05f7000d060d05f505f409df09ec0000000c12530c4e06bc008c1b]
private def page5 : Pages := .branch page3 page4
private def page6 : Pages := .branch page2 page5
private def page7 : Pages := .page #[0x8d008c00f800f700ee008a0780078004f804fa2e6d2d000b7a01143b,0xf60100230d0b7a01143d,0x2200f20066000700f000460eff14200b630f00083103c0083800880b,0x501020000083800880d,0x1c00190103002900f300f2095b0f0008370d2418df142009e4000a23,0x1601041e0009e4000a24,0x2201040eff09e4000a25,0x2d00fe0055000f00f5004b0eff141e0b630f00083303c0083a000c1b,0xd01070000083a000c1d,0xfa00fc118d118f231d000266803a,0xfa0025118d168004f2000263003a,0x2800fc1680118f04f0000247803a,0xfc00250022010500fa0029118f16800eff141c118d0d24095c008e23,0x103010c0837095c008e25,0x10d0028002d00fe00fc002f119316800eff141e118f0d24095c000e33,0x108010e0839095c000e35]
private def page8 : Pages := .page #[0x4c704d1091513920a7c0002630022,0x23f04c40ab2112b06790002478022,0x4c7023f000504c604c404c309150ab20000019c112b0e28056c00080b,0x4d105021392056c00080c,0x4c404d104b9050304c704c6112b13920bbf0e260915019c091800880b,0x23f05040ab2091800880c,0x505040000091800880d,0x501050004f704f604ca04c906790a7c0a230e281ad90f2a0f1e01080b,0x4ff05071e440f1e01080c,0x4f505070bbf0f1e01080d,0x4cf00190506023f04d204d1096d0f0009170ab21b9913920a70000a23,0x16050a1e000a70000a24,0x4c4050a112b0a70000a25,0x4e7016d13900ab21e420002420032,0x4da016d112b0ab206790002630032,0x4e704d7139009170a780002478032]
private def page9 : Pages := .branch page7 page8
private def page10 : Pages := .page #[0x2f702ff1e780eea01080c,0x2b502ff0b9f0eea01080d,0x1c001902fe023f02cd02cc095b0f0008d30ab21b4513c60a48000a23,0x1603021e000a48000a24,0x2fb030211130a48000a25,0x2e2016d13be0ab21e700002420032,0x2d6016d110f0ab2065d0002630032,0x2e202d313be08c70af60002478032,0x2d602e202f602d502d302d2110f13be0bab0e6208c701ea08de000c1b,0x16d03080ab208de000c1c,0xd0308000008de000c1d,0x30a016d000d030902d602d508dd0ab2000001d4110f0e62056c008c1b,0x2e2030b13be056c008c1c,0x2f6030b0bab056c008c1d,0x307030602f302f202d902d80af6065d0e6209b91a790fa00ef0010c1b,0x305030e1e700ef0010c1c]
private def page11 : Pages := .branch page9 page10
private def page12 : Pages := .branch page6 page11
private def page13 : Pages := .page #[0x7100731113111b222f000266803a,0x71002511131680056c000263003a,0x2800731680111b0564000247803a,0x7300250022007c00710029111b16800eff146211130d24095c008e23,0x7a008307d5095c008e25,0x840028002d00750073002f113116800eff1472111b0d24095c000e33,0x7f008507db095c000e35,0x3f0033007f002f00760075095b0f0007db0d24188d147209a2009233,0x3600871e0009a2009234,0x2d00870eff09a2009235,0x20038,0x28050,0x30050,0x38050,0x8d008c00820081008b008a078007800564056c2cff2d000af801143b,0x80008e222f0af801143d]
private def page14 : Pages := .page #[0x444000d0bbd00000bbd000266801a,0x444045d0bbd01a00a1d000263001a,0x460000d0e2a00000e2a000247801a,0xd045d0009047e04440443000001a0000002700bbd02700bbe008603,0x46004830e2a0bbe008604,0x23f04570ab213961e480002420022,0x44d0457090b13960a8a0002630022,0x23f044a0ab2112706750002478022,0x44d023f0005044c044a0449090b0ab2000001a611270e2e056c00080b,0x45704881396056c00080c,0x47f04880bbd056c00080d,0x48a0457047f0489044d044c112913960bbd0e2a090b01a6091200880b,0x23f048b0ab2091200880c,0x5048b0000091200880d,0x4870486047c047b0450044f06750a8a0a150e2e1acd0f380f1801080b,0x485048e1e480f1801080c]
private def page15 : Pages := .branch page13 page14
private def page16 : Pages := .page #[0x5026000030259025702560000023c000002f60b9503140ba0000203,0x24202800eaa0ba0000204,0x9028000000ba0000205,0x25a000d0b9700000b97000266801a,0x25a02690b97021e0979000263001a,0xd026900090281025a02590000021e0000030a0b9702f60b9a008603,0x21f02850e8e0b9a008604,0x3028500000b9a008605,0x23f02660ab213f21ea40002420022,0x2610266087513f20b7c0002630022,0x23f025e0ab21101064f0002478022,0x261023f00050260025e024208750ab20000023c11010eaa056c00080b,0x266028b13f2056c00080c,0x282028b0b9f056c00080d,0x28d02660282028c02610260110b13f20b9f0e860875023c08a200880b,0x23f028e0ab208a200880c]
private def page17 : Pages := .branch page15 page16
private def page18 : Pages := .page #[0x3f00330147016d01380137095b0f0008410ab218e9141609ea009233,0x174018010cf09ea009235,0x17301710eaa0270111a000242001a,0x5501710b63027008f3000263001a,0x173000d0eaa00000eaa000247801a,0xd01710009006500550054000002700000039c0b63039c0b70008603,0x17301850eaa0b70008604,0x3018500000b70008605,0x174014710cf084119110002668032,0x174016d10cf0ab2061d0002630032,0x1740137018701730147017110cf14160b6f0eaa08410270084e000c1b,0x16d018a0ab2084e000c1c,0xd018a0000084e000c1d,0x18c016d000d018b01740173084d0ab20000026410cf0eaa056c008c1b,0x187018d0b6f056c008c1d,0x159018901840183018801820bd4061d0eaa08f31911111a0ea4010c1b]
private def page19 : Pages := .page #[0x3e057e00000970001245,0x550024f1a371e0003c80002630052,0x24b054e1e001a3703c80002478052,0x550024b05770028054e00251a371e0013db16801a371680066600143b,0x579058313db066600143d,0x584024f05790025055000281a411e0013db16801a371680066600943b,0x577058513db066600943d,0x5820581054805750553055203c803c802a802a837592c540fb001143b,0x36a05873c000fb001143c,0x574058727af0fb001143d,0x5055800000bc10bc1000266800a,0x5056000000e220e22000263000a,0x563055801960bc10a2b000247800a,0x505630003055b0558055700000196000002600bc102620bc2000203,0x560058d0e220bc2000204,0x55c000d0bc100000bc1000266801a]
private def page20 : Pages := .branch page18 page19
private def page21 : Pages := .page #[0x23f037f0ab208f600880c,0x5037f000008f600880d,0x37b037a036f036e033f033e06690ac409e50e4c1a9d0f740f0201080b,0x37903821e5e0f0201080c,0x36d03820baf0f0201080d,0x1b03430381023f034103460000059e08f50ab2168713ac056c000423,0x37e0385111f056c000425,0x347001603860014034403431b6f1e00168b1e000961059e0966008a13,0x1903870f000966008a14,0x1b038700000966008a15,0x38900190381023f0347034609650f0008f50ab21b6f13ac0a5c000a23,0x16038a1e000a5c000a24,0x37e038a111f0a5c000a25,0x35e016d13a80ab21e5a0002420032,0x350016d111d0ab2066b0002630032,0x35e034d13a808ed0aba0002478032]
private def page22 : Pages := .branch page20 page21
private def page23 : Pages := .branch page17 page22
private def page24 : Pages := .branch page12 page23
private def page25 : Pages := .page #[0x1a001405a41e0023a40002420012,0x1a001505a4167f10db0002478012,0x2900220d240eff01db0002478022,0x2d002f0eff0d2401db0002630032,0x3a003d1e0005a423a40002420042,0x3b003d167f05a410db0002630042,0x3c0010009,0x46000703c00f0012c0000242000a,0x5004600030010000a0008000003c0000005a4095b05a40a96000203,0x700480f000a96000204,0x9004800000a96000205,0x3c0000019,0xf004b0f0003c012c0000242001a,0xd004b0009004900110010000003c00000046a095b05a40b26008603,0xf004d0f000b26008604,0x3004d00000b26008605]
private def page26 : Pages := .page #[0x40004190bbb01a60a15000263001a,0x41c000d0e2e00000e2e000247801a,0xd04190009043d040003ff000001a6000002760bbb02780bbe008603,0x41c04420e2e0bbe008604,0x3044200000bbe008605,0x23f04130ab2139a1e4c0002420022,0x40904130907139a0a920002630022,0x23f04060ab2112506730002478022,0x409023f000504080406040509070ab2000001aa11250e32056c00080b,0x4130448139a056c00080c,0x43e04480bbb056c00080d,0x44a0413043e0449040904081127139a0bbb0e2e090701aa090c00880b,0x23f044b0ab2090c00880c,0x5044b0000090c00880d,0x4470446043b043a040c040b06730a920a0f0e321ac70f400f1401080b,0x445044e1e4c0f1401080c]
private def page27 : Pages := .branch page25 page26
private def page28 : Pages := .page #[0x23f01410ab214161ec80002420022,0x157023f000500460022000708410ab2000003c00eff0f00056c00080b,0x14102411416056c00080c,0x6602410b63056c00080d,0x2430141006602420157004610cf14160b630eaa084103c0084200880b,0x23f02440ab2084200880c,0x1c00190157023f01420141095b0f0008410ab218e9141609ea000a23,0x243024610cf09ea000a25,0x2280025024301410161023f1301168010cf1416119d0ab20a8e008e23,0x157024808410a8e008e25,0x8050,0x10050,0x18050,0x24c024b02490028024a0025167f1e0012cf1680167f1680045000143b,0x228024d1301045000143d,0x50]
private def page29 : Pages := .branch page27 page28
private def page30 : Pages := .page #[0x1c0019013f0029012c012b095b0f00083f0d2418e7141809ea000a23,0x1601401e0009ea000a24,0x2201400eff09ea000a25,0x137002f14160d24213a0002420032,0x2d012e0eff083f173f0002668032,0x137012e1416083f0bd60002478032,0x2d01370055000f012e004b0eff14160b630f00083f03c00842000c1b,0xd014600000842000c1d,0x13c013b0144014300420043173d213c173f213a01db01db0db4018833,0x14501480bd60db4018835,0x13301351199119b2335000266803a,0x13300251199168004e6000263003a,0x2801351680119b04e4000247803a,0x13500250022014101330029119b16800eff141611990d24095c008e23,0x13f014d083f095c008e25,0x14e0028002d01370135002f119b16800eff1416119b0d24095c000e33]
private def page31 : Pages := .page #[0x5200512138e09190a740002478032,0x512016d000d051104da051409190ab200000198112b0e24056c008c1b,0x5200541138e056c008c1c,0x540050e0530052f051705160a7406790e240a271add0f240f20010c1b,0x53f05431e400f20010c1c,0x4fa05430bbf0f20010c1d,0x51c051e13d513d727ad000266803a,0x51c002513d5168002aa000263003a,0x28051e168013d702a8000247803a,0x51e002504c4053d051c023f13d71680112b138e13d50ab20abe008e23,0x539054909190abe008e25,0x527024f1a351e0003ca0002630052,0x24b05251e001a3303cc0002478052,0x527024b054a0028052500251a351e0013d716801a331680066000143b,0x51e054d13d7066000143d,0x54e024f051e0025052700281a371e0013d716801a351680066000943b]
private def page32 : Pages := .branch page30 page31
private def page33 : Pages := .page #[0x1b001a033c023f00150303000005a408e70ab2167f13b8056c000423,0x3390340111b056c000425,0x304001603410014001c001a1b5b1e0016871e00095b05a40962008a13,0x1903420f000962008a14,0x1b034200000962008a15,0x3440019033c023f0304030309610f0008e70ab21b5b13b80a54000a23,0x1603451e000a54000a24,0x3390345111b0a54000a25,0x31b016d13b20ab21e640002420032,0x30d016d11170ab206650002630032,0x31b030a13b208dd0ad40002478032,0x30d031b0333030c030a0309111713b20bb10e5208dd01d408ee000c1b,0x16d034b0ab208ee000c1c,0xd034b000008ee000c1d,0x34d016d000d034c030d030c08ed0ab2000001c411170e52056c008c1b,0x31b034e13b2056c008c1c]
private def page34 : Pages := .branch page32 page33
private def page35 : Pages := .branch page29 page34
private def page36 : Pages := .page #[0xb00025002200b900ae0029116316800eff1434115f0d24095c008e23,0xb700c00813095c008e25,0xc10028002d00b200b0002f116f16800eff143e11630d24095c000e33,0xbc00c20817095c000e35,0x3f003300bc002f00b300b2095b0f0008170d2418c1143e09ce009233,0x3600c41e0009ce009234,0x2d00c40eff09ce009235,0x8d008c00bf00be00b5008a07800780051c05202dcf2d000b5001143b,0xbd00c722c30b5001143d,0x2200b90066000700b700460eff14340b630f00081303c0082200880b,0x500c90000082200880d,0x1c001900ca002900ba00b9095b0f0008210d2418cb143409d4000a23,0x1600cb1e0009d4000a24,0x2200cb0eff09d4000a25,0x2d00c50055000f00bc004b0eff14320b630f00081703c00824000c1b,0xd00ce00000824000c1d]
private def page37 : Pages := .page #[0x48d0494091113940a820002630022,0x23f048a0ab2112906770002478022,0x48d023f0005048c048a048909110ab2000001a011290e2a056c00080b,0x49404c21394056c00080c,0x4b904c20bbf056c00080d,0x4c4049404b904c3048d048c112b13940bbf0e28091101a0091600880b,0x23f04c50ab2091600880c,0x504c50000091600880d,0x4c104c004b604b50490048f06770a820a1d0e2a1ad30f300f1c01080b,0x4bf04c81e460f1c01080c,0x4b404c80bbd0f1c01080d,0x1b045404c7023f049204940000059409150ab216951394056c000423,0x4c404cb112b056c000425,0x495001604cc0014045504541b951e0016971e00096b0594096e008a13,0x1904cd0f00096e008a14,0x1b04cd0000096e008a15]
private def page38 : Pages := .branch page36 page37
private def page39 : Pages := .page #[0x23f02950ab213d61e880002420022,0x290029508a113d60b340002630022,0x23f028d0ab2110b06590002478022,0x290023f0005028f028d028c08a10ab200000210110b0e86056c00080b,0x29502c313d6056c00080c,0x28d0295028202c40290028f110b13d60b9f0e6a08a1021008be00880b,0x23f02c50ab208be00880c,0x502c5000008be00880d,0x2c202c102b702b60293029206590b34098f0e861a550fe40eda01080b,0x2c002c81e880eda01080c,0x2b502c80b9f0eda01080d,0x1c001902c7023f02960295095b0f0008bd0ab21b3513d60a3a000a23,0x1602cb1e000a3a000a24,0x28d02cb110b0a3a000a25,0x2ab016d13ce0ab21e800002420032,0x29f016d11050ab206530002630032]
private def page40 : Pages := .branch page38 page39
private def page41 : Pages := .page #[0x1b00165007801a101a3004703a30bd407a30f0017b712c00c9601080b,0x7701c00b630c9601080d,0x1b8016d14060ab21eb80002420032,0x1b801a9140608570bae0002478032,0x18e01b8018701ab01a901a810db14060b6f0ea00857025a0860000c1b,0x16d01c40ab20860000c1c,0xd01c400000860000c1d,0x1c6016d000d01c5018e01ab085f0ab20000025210db0ea0056c008c1b,0x1b801c71406056c008c1c,0x1c301a501bd01bc01ae01ad0bae06290ea009151a1910140eb0010c1b,0x1c201c91eb80eb0010c1c,0x19f01c90b6f0eb0010c1d,0x1c1015301cb01c201b001a517f9213a1a1f1eb803a306290f64018833,0x1c301cc0bae0f64018835,0x16101b4119d12ed248b000266803a,0x2801b4168012ed0392000247803a]
private def page42 : Pages := .page #[0x5bf003605bc003a05ae05ad1ca11e0017f71e0009cd042c0a5e001243,0x5ab05c00dfa0a5e001244,0x3e05c000000a5e001245,0x5b2024b05a5002805b005a31acf1e00146916801b0f152e073400143b,0x5ba05c31415073400143d,0x5c4024f05ba05a305b200281b491e001415152e1acf168006be00943b,0x5a505c5146906be00943d,0xd05b40009058e055c055b00000152000002600bc102600bc2008603,0x5b605c70da40bc2008604,0x5b705be055c05b6057105b411ab130a0bc10da4091b01520988000c1b,0x5b905c90a340988000c1c,0xd05c900000988000c1d,0x5cb05b9000d05ca05b705b609870a34000000ac11ab0da4064c008c1b,0x5be05cc130a064c008c1c,0x55c05cc0bc1064c008c1d,0x5a5002805ce05be05ba05b914691680120d130a14150a340b24000e33]
private def page43 : Pages := .branch page41 page42
private def page44 : Pages := .page #[0x381023f00050380037e037d08f50ab2000001bc111f0e40056c00080b,0x38b03c013a4056c00080c,0x3b603c00bb7056c00080d,0x3c2038b03b603c103810380112313a40bb70e3808f501bc090000880b,0x23f03c30ab2090000880c,0x503c30000090000880d,0x3bf03be03b303b203840383066d0aae09f70e401ab10f5c0f0a01080b,0x3bd03c61e560f0a01080c,0x3b103c60bb30f0a01080d,0x1b038803c5023f0386038b0000059a08ff0ab2168b13a4056c000423,0x3c203c91123056c000425,0x38c001603ca0014038903881b7b1e00168f1e000965059a0968008a13,0x1903cb0f000968008a14,0x1b03cb00000968008a15,0x3cd001903c5023f038c038b09670f0008ff0ab21b7b13a40a62000a23,0x1603ce1e000a62000a24]
private def page45 : Pages := .branch page43 page44
private def page46 : Pages := .branch page40 page45
private def page47 : Pages := .branch page35 page46
private def page48 : Pages := .branch page24 page47
private def page49 : Pages := .page #[0x1c0019001f001e0017001d095b0f00077f0f00167f1680095c000a23,0x1600201e00095c000a24,0x8020,0x2200200eff095c000a25,0x18038,0x38,0x8038,0x260025002200210024001e0eff16800eff14a40eff0f00095c008e23,0x10038,0x2800271680095c008e24,0x1f0027077f095c008e25,0x30,0x10030,0x18030,0x2a0028002d002c0026002b10db16800eff16800eff0f00095c000e33,0x25002e1680095c000e34]
private def page50 : Pages := .page #[0x3fb041e0bb90f14010c1d,0x3e103e313b913c1277b000266803a,0x3e1002513b9168002c6000263003a,0x2803e3168013c102be000247803a,0x3e300250406041303e1023f13c116801125139a13b90ab20abc008e23,0x409042409070abc008e25,0x4250028041d03e703e3016d13c316801127139a13c10ab20abc000e33,0x41a0426090b0abc000e35,0x3e03ea041a016d03e503e700000596090b0ab21691139a056c009033,0x41d04281127056c009035,0x3eb0033041a016d03e803e709690f00090b0ab21b8b139a0a6a009233,0x36042a1e000a6a009234,0x41d042a11270a6a009235,0x42c00360429003a03eb03ea1b911e0016931e0009690596096c001243,0x33042d0f00096c001244,0x3e042d0000096c001245]
private def page51 : Pages := .branch page49 page50
private def page52 : Pages := .page #[0x21a01a502140213020502040b9006290e9009271a270ff60eba010c1b,0x21902201eac0eba010c1c,0x19f02200b6f0eba010c1d,0x218015302220219020701a51821213a1a291eac03d106290f6a018833,0x21a02230b900f6a018835,0x161020b119d12ff249d000266803a,0x28020b168012ff0380000247803a,0x1610028018e020f020b016d119d168010db13fa12ff0ab20a96000e33,0x21d0227086b0a96000e35,0x2220219017d0044021a020d1a291eac167f23a40b9014350e0e018c43,0x1a5022906290e0e018c44,0x8d008c0226016a0212008a07800780038004e2302d2d000b9401143b,0x225022b249d0b9401143d,0x187021c0b6f02460929000263001a,0x21f000d0e8e00000e8e000247801a,0xd021c0009006501870216000002460000039c0b6f03200b70008603]
private def page53 : Pages := .branch page51 page52
private def page54 : Pages := .page #[0x116011f083b095c008e25,0x1200028002d0111010f002f119716800eff141a11950d24095c000e33,0x11b0121083d095c000e35,0x3f0033011b002f01120111095b0f00083d0d2418e5141a09e8009233,0x3601231e0009e8009234,0x2d01230eff09e8009235,0x8d008c011e011d0114008a0780078004ea04ec2e9f2d000b8801143b,0x11c012623290b8801143d,0x22011800660007011600460eff141a0b630f00083b03c0083e00880b,0x501280000083e00880d,0x1c00190129002901190118095b0f00083d0d2418e5141a09e8000a23,0x16012a1e0009e8000a24,0x22012a0eff09e8000a25,0x2d01240055000f011b004b0eff14180b630f00083d03c00840000c1b,0xd012d00000840000c1d,0x1200122119711992331000266803a]
private def page55 : Pages := .page #[0x36051f1e000a72009234,0x4da051f112b0a72009235,0x4f1024f1a2f1e0003d00002630052,0x24b04ef1e001a2f03d00002478052,0x4f1024b051c002804ef00251a2f1e0013d516801a2f1680065c00143b,0x51e052413d7065c00143d,0x525024f051e002504f100281a331e0013d716801a2f1680066000943b,0x51c052613d5066000943d,0x5230522051a051904f404f303d003d002aa02ac37452c5c0faa01143b,0x36a05283c000faa01143c,0x518052827a90faa01143d,0x5050300000e260e26000263000a,0x50504b9019a0bbf0a25000247800a,0x50505000304fe04b904f90000019a000002660bbf02680bc0000203,0x503052d0e260bc0000204,0x4be05110bbf01980a27000263001a]
private def page56 : Pages := .branch page54 page55
private def page57 : Pages := .page #[0x2e9024f19271e0004d80002630052,0x24b02e71e00191d04e20002478052,0x2e9024b0315002802e7002519271e0013851680191d168005d600143b,0x3170322139105d600143d,0x323024f0317002502e9002819671e00139116801927168005ea00943b,0x3150324138505ea00943d,0x32103200313031202eb008a04e204d80308031435632d000ef801143b,0x311032626e30ef801143d,0x502f000000ba70ba7000266800a,0x502fa00000e5a0e5a000263000a,0x2fd02f001de0ba709c9000247800a,0x502fd000302f502f002ef000001de000002b60ba702c20bb0000203,0x2fa032b0e5a0bb0000204,0x9032b00000bb0000205,0x2f6000d0bab00000bab000266801a,0x2f603090bab01d409d7000263001a]
private def page58 : Pages := .branch page56 page57
private def page59 : Pages := .branch page53 page58
private def page60 : Pages := .page #[0x2d009e0eff09b4009235,0x8d008c00990098008f008a078007800548054e2d272d000b1c01143b,0x9700a122690b1c01143d,0x22009300660007009100460eff14500b630f0007ed03c0080400880b,0x500a30000080400880d,0x1c001900a4002900940093095b0f0008030d2418af145009c0000a23,0x1600a51e0009c0000a24,0x2200a50eff09c0000a25,0x2d009f0055000f0096004b0eff144c0b630f0007f303c00808000c1b,0xd00a800000808000c1d,0x9b009d1149114f2299000266803a,0x9b0025114916800536000263003a,0x28009d1680114f0530000247803a,0x9d0025002200a6009b0029114f16800eff144011490d24095c008e23,0xa400ad0803095c008e25,0xae0028002d009f009d002f115f16800eff144c114f0d24095c000e33]
private def page61 : Pages := .page #[0x480049e0bbd0f1c010c1d,0x469046b13c713cf2797000266803a,0x469002513c7168002b8000263003a,0x28046b168013cf02b0000247803a,0x46b0025048a04940469023f13cf16801129139413c70ab20abe008e23,0x48d04a409110abe008e25,0x4a500280461046f046b016d13cf16801129139413cf0ab20abe000e33,0x49b04a609130abe000e35,0x42f0033049b016d0470046f096b0f0009130ab21b9513940a6e009233,0x3604a81e000a6e009234,0x46104a811290a6e009235,0x476024f1a1b1e0003e40002630052,0x24b04741e001a1503ea0002478052,0x476024b04a50028047400251a1b1e0013cf16801a151680065400143b,0x4a704ad13d1065400143d,0x4ae024f04a70025047600281a251e0013d116801a1b1680065600943b]
private def page62 : Pages := .branch page60 page61
private def page63 : Pages := .page #[0x2990298022e0284023602350b4c06510e8e09791a2b0ff00ed2010c1b,0x29702a01e920ed2010c1c,0x28302a00b970ed2010c1d,0x2700272131f133d265d000266803a,0x2700025131f16800360000263003a,0x2802721680133d0342000247803a,0x2720025028d02950270023f133d1680110b13d6131f0ab20aae008e23,0x29002a608a10aae008e25,0x2a70028029f02740272016d134f1680110513e0133d0ab20aac000e33,0x29c02a808ad0aac000e35,0x3f0033029c016d02750274095b0f0008ad0ab21b2313e00a32009233,0x3602aa1e000a32009234,0x29f02aa11050a32009235,0x27b024f186b1e0005940002630052,0x24b02791e00184b05b40002478052,0x27b024b02a7002802790025186b1e00134f1680184b1680057000143b]
private def page64 : Pages := .branch page62 page63
private def page65 : Pages := .page #[0x187018b0b6f0264090b000263001a,0x30008,0x1930165007801a101640047035d0bd407a30f00174112c00c5401080b,0x7701a20b630c5401080d,0x19b016d140c0ab21ebe0002420032,0x18e016d10db0ab206290002630032,0x19b018c140c084d0bbe0002478032,0x18e019b01870173018c018b10db140c0b6f0eaa084d02640858000c1b,0x16d01a70ab20858000c1c,0xd01a700000858000c1d,0x1a9016d000d01a8018e017308570ab20000025a10db0eaa056c008c1b,0x19b01aa140c056c008c1c,0x1a601a5018401a0019101900bbe06290eaa090b1a0710240eaa010c1b,0x1a401ac1ebe0eaa010c1c,0x19f01ac0b6f0eaa010c1d,0x1a3015301ae01a4019301a517b7213a1a191ebe035d06290f62018833]
private def page66 : Pages := .page #[0x59f059e059d059c0589058803be03be02a402a4375f2c500fb401143b,0x36a05a03c000fb401143c,0x59b05a027b70fb401143d,0x152e000039,0x57905a30561053d0577023f13db152e112d138e13db0ab20b4e008e23,0x56405a4091b0b4e008e25,0x5a50028057305200579016d14691680112d138e13db0ab20ac0000e33,0x5a305a6152e0ac0000e34,0x3e057f057105a7057b052000000590091b0a6e1699138e05ea009033,0x57305a8112d05ea009035,0x5a50028057d003605790033146916801b9f1e0013db0f000734000e4b,0x5a305aa152e0734000e4c,0x57d003605a9003a0580057f1b9f1e0017171e00096f059009ce001243,0x5ab05ac0dfa09ce001244,0x3e05ac000009ce001245,0x586024b05a50028058405a31a411e00146916801a41152e073400143b]
private def page67 : Pages := .branch page65 page66
private def page68 : Pages := .page #[0x3e03610392016d035c035e0000059c08fb0ab2168913a8056c009033,0x39503a01121056c009035,0x36200330392016d035f035e09630f0008fb0ab21b7513a80a60009233,0x3603a21e000a60009234,0x39503a211210a60009235,0x3a4003603a1003a036203611b811e00168d1e000963059c0966001243,0x3303a50f000966001244,0x3e03a500000966001245,0x368024f19ab1e0004540002630052,0x24b03661e0019a5045a0002478052,0x368024b039d00280366002519ab1e0013ad168019a51680061c00143b,0x39f03aa13b5061c00143d,0x3ab024f039f00250368002819d11e0013b5168019ab1680062800943b,0x39d03ac13ad062800943d,0x3a903a8039b039a036c036b045a045402da02e236432cd40f5601143b,0x36a03ae3c000f5601143c]
private def page69 : Pages := .branch page67 page68
private def page70 : Pages := .branch page64 page69
private def page71 : Pages := .branch page59 page70
private def page72 : Pages := .page #[0x5c005f07a1095c000e35,0x3f0033005c002f00380037095b0f0007a10d24185b14a40976009233,0x3600611e000976009234,0x2d00610eff0976009235,0x500460003005400520051000003c00000039c0b5b03a40b64000203,0x700640f000b64000204,0x9006400000b64000205,0x55000d0b6300000b63000266801a,0x55004b0b6303c007a3000263001a,0x22005900660007005700460eff14920b630f00079703c007b800880b,0x50069000007b800880d,0x1c0019006a0029005a0059095b0f0007b70d24186d14920988000a23,0x16006b1e000988000a24,0x22006b0eff0988000a25,0x2d00620055000f005c004b0eff148a0b630f0007a103c007c0000c1b,0xd006e000007c0000c1d]
private def page73 : Pages := .page #[0x42b045f1396056c008c1c,0x444045f0bbd056c008c1d,0x45b045a044104400420041f0a8a06750e2e0a151acd0f380f18010c1b,0x45904621e480f18010c1c,0x43f04620bbb0f18010c1d,0x425042713c313c7278b000266803a,0x425002513c3168002bc000263003a,0x280427168013c702b8000247803a,0x4270025044a04570425023f13c716801127139613c30ab20abc008e23,0x44d0468090b0abc008e25,0x46900280461042b0427016d13c716801129139613c70ab20abe000e33,0x45e046a09110abe000e35,0x3e042e045e016d0429042b0000059409110ab216931396056c009033,0x461046c1129056c009035,0x42f0033045e016d042c042b096b0f0009110ab21b9113960a6c009233,0x36046e1e000a6c009234]
private def page74 : Pages := .branch page72 page73
private def page75 : Pages := .page #[0x23f025f0ab2087600880c,0x5025f0000087600880d,0x25c016502540253025b0252061d0bd408f30eaa1911111a0ea401080b,0x24002621ec80ea401080c,0x7702620b630ea401080d,0x1c00190261023f02470141095b0f0008750ab21ab914160a0e000a23,0x1602651e000a0e000a24,0x25e026511010a0e000a25,0x18e020f025a021f021d021c10db13fa0b970e8e086b02460894000c1b,0x16d02680ab20894000c1c,0xd026800000894000c1d,0x26a016d000d0269018e021f08930ab20000021e10db0e8e056c008c1b,0x25a026b0b97056c008c1d,0x249022812cf130125d1000266803a,0x249002512cf168003b0000263003a,0x2280025025e02660249023f13011680110113f212cf0ab20aaa008e23]
private def page76 : Pages := .branch page74 page75
private def page77 : Pages := .page #[0x150002500220141014e0029119d16800eff1416119b0d24095c008e23,0x15701600841095c008e25,0x8d008c015f015e0152008a0780078004e204e42ec52d000b9201143b,0x15d016223390b9201143d,0x157002208410eff17410002668022,0x1570141084114160bd40002630022,0x164015301580143015c015b1741213a1741213a01df01dd0db6018833,0x16501660bd40db6018834,0x15901660bd40db6018835,0x1610150119d119d233b000266803a,0x1610025119d168004e2000263003a,0x8d008c015f016a0163008a0780078004e204e22ecb2d000b9401143b,0x169016b233b0b9401143d,0xab2000031,0x137016d14160ab21ec80002420032,0x2d016d0eff0ab2044d0002630032]
private def page78 : Pages := .page #[0x53d055f138e056c00080c,0x558055f0bc1056c00080d,0x561053d0558056005390538112d138e0bc10e2209190198091c00880b,0x23f05620ab2091c00880c,0x505620000091c00880d,0x501055e055505540509053b06790a740a270e241add0f240f2001080b,0x55d05651e400f2001080c,0x4f505650bbf0f2001080d,0x1b04ce0564023f04cc053d00000592091b0ab21697138e056c000423,0x5610568112d056c000425,0x53e00160569001404cf04ce1b9d1e0016991e00096d05920970008a13,0x19056a0f000970008a14,0x1b056a00000970008a15,0x56c00190564023f053e053d096f0f00091b0ab21b9d138e0a72000a23,0x561056d112d0a72000a25,0x4da0520055c054205120511112b138e0bc10e2209190198091c000c1b]
private def page79 : Pages := .branch page77 page78
private def page80 : Pages := .page #[0x35f0036035c003a031f031e1b751e0016891e00095d05a20964001243,0x3303600f000964001244,0x3e036000000964001245,0x325024f196f1e0004900002630052,0x24b03231e00196704980002478052,0x325024b0358002803230025196f1e00139d168019671680060000143b,0x35a036513a5060000143d,0x366024f035a00250325002819a51e0013a51680196f1680060e00943b,0x3580367139d060e00943d,0x3640363035603550327008a0498049002ee02fa35db2d000f2c01143b,0x20050,0x36a03693c000f2c01143c,0x354036927170f2c01143d,0x5032d00000baf0baf000266800a,0x5033800000e4c0e4c000263000a,0x33b032d01ca0baf09e5000247800a]
private def page81 : Pages := .branch page79 page80
private def page82 : Pages := .branch page76 page81
private def page83 : Pages := .page #[0x2200de0eff09da000a25,0x2d00d80055000f00cf004b0eff142a0b630f00082303c0082c000c1b,0xd00e10000082c000c1d,0xd400d6117d117f22fd000266803a,0xd40025117d16800502000263003a,0x2800d61680117f0500000247803a,0xd60025002200df00d40029117f16800eff1426117d0d24095c008e23,0xdd00e60829095c008e25,0xe70028002d00d800d6002f118516800eff142a117f0d24095c000e33,0xe200e8082b095c000e35,0x3f003300e2002f00d900d8095b0f00082b0d2418d5142a09dc009233,0x3600ea1e0009dc009234,0x2d00ea0eff09dc009235,0x8d008c00e500e400db008a07800780050005022e452d000b7001143b,0xe300ed22fd0b7001143d,0x2200df0066000700dd00460eff14260b630f00082903c0083200880b]
private def page84 : Pages := .page #[0x4a7002504c404d104a5023f13d11680112b139213cf0ab20abe008e23,0x4c704e009150abe008e25,0x4e1002804da04a904a7016d13d31680112b139213d10ab20abe000e33,0x4d704e209170abe000e35,0x3e042e04d7016d046d04a90000059409170ab216951392056c009033,0x4da04e4112b056c009035,0x42f003304d7016d04aa04a9096b0f0009170ab21b9713920a70009233,0x3604e61e000a70009234,0x4da04e6112b0a70009235,0x4e8003604e5003a042f042e1b9b1e0016971e00096b0594096e001243,0x3304e90f00096e001244,0x3e04e90000096e001245,0x4b0024f1a251e0003da0002630052,0x24b04ae1e001a2503da0002478052,0x4b0024b04e1002804ae00251a251e0013d316801a251680065a00143b,0x4e304ee13d5065a00143d]
private def page85 : Pages := .branch page83 page84
private def page86 : Pages := .page #[0x2d302df08c70ab0000e35,0x3f003302d3016d02ac02ab095b0f0008c70ab21b3713ce0a42009233,0x3602e11e000a42009234,0x2d602e1110f0a42009235,0x2b2024f18d31e00052c0002630052,0x24b02b01e0018c905360002478052,0x2b2024b02de002802b0002518d31e00136b168018c9168005a600143b,0x2e002e6137705a600143d,0x2e7024f02e0002502b20028191d1e001377168018d3168005bc00943b,0x2de02e8136b05bc00943d,0x2e502e402dc02db02b4008a0536052c0326033034af2d000eba01143b,0x2da02ea26a90eba01143d,0x502c400000e6a0e6a000263000a,0x2c6028201f40b9f09ab000247800a,0x502c6000302be028202b9000001f4000002d00b9f02e60ba8000203,0x2c402ee0e6a0ba8000204]
private def page87 : Pages := .branch page85 page86
private def page88 : Pages := .page #[0x1d501c61400085f0ba00002478032,0x18e01d5018701c801c601c510db14000b6f0e9a085f02520866000c1b,0x16d01e10ab20866000c1c,0xd01e100000866000c1d,0x1e3016d000d01e2018e01c808650ab20000024c10db0e9a056c008c1b,0x1d501e41400056c008c1c,0x1e001a501da01d901cb01ca0ba006290e9a091d1a1f10080eb4010c1b,0x1df01e61eb20eb4010c1c,0x19f01e60b6f0eb4010c1d,0x1de015301e801df01cd01a51809213a1a231eb203b506290f66018833,0x1e001e90ba00f66018835,0x16101d1119d12f52493000266803a,0x2801d1168012f5038a000247803a,0x1610028018e01d501d1016d119d168010db140012f50ab20a96000e33,0x1e301ed08650a96000e35,0x1e801df017d004401e001d31a231eb2167f23a40ba014310e0a018c43]
private def page89 : Pages := .page #[0x5c6024b05d3002805c405a31b271e0014e716801b49152e07d200143b,0x5d105e014ab07d200143d,0x5e1024f05d105a305c600281c7d1e0014ab152e1b271680078a00943b,0x24b05e21e00078a00943c,0x5d305e214e7078a00943d,0x50563000305c80558058e00000196000001e20bc102600bd8000203,0x56005e50e220bd8000204,0x905e500000bd8000205,0xd05ca000905e6055c05c8000000ac0000024a0bc101e20bc6008603,0x5cd05e80cbe0bc6008604,0x305e800000bc6008605,0x564023f0005056305610560091b0ab200000196112d0e22056c00080b,0x5e705eb0bd7056c00080d,0x5ec053d05e70560056405631143138e0bd70e22091b0196093000880b,0x23f05ed0ab2093000880c,0x505ed0000093000880d]
private def page90 : Pages := .branch page88 page89
private def page91 : Pages := .page #[0x39f002503c203cf039d023f13b516801123139e13ad0ab20aba008e23,0x3c503e008ff0aba008e25,0x3e1002803d903a3039f016d13b91680112513a013b50ab20abc000e33,0x3d603e209050abc000e35,0x3e03a603d6016d03a103a30000059a09050ab2168d13a0056c009033,0x3d903e41125056c009035,0x3a7003303d6016d03a403a309650f0009050ab21b8113a00a66009233,0x3603e61e000a66009234,0x3d903e611250a66009235,0x3e8003603e5003a03a703a61b8b1e0016911e000965059a096a001243,0x3303e90f00096a001244,0x3e03e90000096a001245,0x3ad024f19d51e00042a0002630052,0x24b03ab1e0019d1042e0002478052,0x3ad024b03e1002803ab002519d51e0013b9168019d11680063000143b,0x3e303ee13c1063000143d]
private def page92 : Pages := .branch page90 page91
private def page93 : Pages := .branch page87 page92
private def page94 : Pages := .branch page82 page93
private def page95 : Pages := .branch page71 page94
private def page96 : Pages := .branch page48 page95
private def page97 : Pages := .page #[0xf000e0f00095c008604,0x3000e0000095c008605,0x10010,0x18028,0x10,0x8010,0x28,0x8028,0x1700160015001400130012167f1e00167f1e00077f0780095c008a13,0x10028,0x1900180f00095c008a14,0x18010,0x1b00180000095c008a15,0x20,0x10020,0x18020]
private def page98 : Pages := .page #[0x19040f0f00096a008a14,0x1b040f0000096a008a15,0x41100190409023f03d003cf09690f0009070ab21b85139e0a66000a23,0x1604121e000a66000a24,0x406041211250a66000a25,0x3e7016d139a0ab21e4c0002420032,0x3d9016d11250ab206730002630032,0x3e703d6139a09050a940002478032,0x3d903e7040003d803d603d51125139a0bbb0e34090501ac090c000c1b,0x16d04180ab2090c000c1c,0xd04180000090c000c1d,0x41a016d000d041903d903d8090b0ab2000001a611250e34056c008c1b,0x3e7041b139a056c008c1c,0x400041b0bbb056c008c1d,0x417041603fd03fc03dc03db0a9406730e340a0d1ac30f440f14010c1b,0x415041e1e4c0f14010c1c]
private def page99 : Pages := .branch page97 page98
private def page100 : Pages := .page #[0x18e020e10db0a06009235,0x8d008c0209016a01f5008a07800780038404e230272d000b9401143b,0x208021124990b9401143d,0x18701ff0b6f02480927000263001a,0x202000d0e9000000e90000247801a,0xd01ff00090065018701f9000002480000039c0b6f03240b70008603,0x20202150e900b70008604,0x2070165007801a101fb004703d10bd407a30f00181712c00cbe01080b,0x7702170b630cbe01080d,0x20f016d13fa0ab21eac0002420032,0x20f020013fa08690b900002478032,0x18e020f01870202020001ff10db13fa0b6f0e9008690248086c000c1b,0x16d021b0ab2086c000c1c,0xd021b0000086c000c1d,0x21d016d000d021c018e0202086b0ab20000024610db0e90056c008c1b,0x20f021e13fa056c008c1c]
private def page101 : Pages := .page #[0x5fe060f129606bc008c1c,0x60b060f0bc706bc008c1d,0x61105fe05fa0604060e05a31283129615b115ce09df152e0b88000c3b,0x5f7061209ec0b88000c3c,0x602061215110b88000c3d,0x61405f7209909ec000036]
private def page102 : Pages := .branch page100 page101
private def page103 : Pages := .branch page99 page102
private def page104 : Pages := .page #[0x3f00330108002f00ff00fe095b0f0008390d2418e1141e09e6009233,0x3601101e0009e6009234,0x2d01100eff09e6009235,0x8d008c010b010a0101008a0780078004f004f22e872d000b8201143b,0x1090113231d0b8201143d,0x22010500660007010300460eff141c0b630f00083703c0083c00880b,0x501150000083c00880d,0x1c00190116002901060105095b0f00083b0d2418e3141c09e6000a23,0x1601171e0009e6000a24,0x2201170eff09e6000a25,0x2d01110055000f0108004b0eff141a0b630f00083903c0083e000c1b,0xd011a0000083e000c1d,0x10d010f119311952329000266803a,0x10d00251193168004ec000263003a,0x28010f1680119504ea000247803a,0x10f002500220118010d0029119516800eff141a11930d24095c008e23]
private def page105 : Pages := .page #[0x4da04e704be04d904d704d6112b13900bbf0e260917019a091a000c1b,0x16d05100ab2091a000c1c,0xd05100000091a000c1d,0x512016d000d051104da04d909190ab200000198112b0e26056c008c1b,0x4e705131390056c008c1c,0x50f050e04fc04fb04a004dc0a7806790e260a251ad90f280f1e010c1b,0x50d05151e420f1e010c1c,0x4fa05150bbf0f1e010c1d,0x4e104e313d313d527a9000266803a,0x4e1002513d3168002ac000263003a,0x2804e3168013d502aa000247803a,0x4e3002504c4050b04e1023f13d51680112b139013d30ab20abe008e23,0x506051b09170abe008e25,0x51c002804da04e704e3016d13d51680112b139013d50ab20abe000e33,0x512051d09190abe000e35,0x4eb00330512016d04e804e7096d0f0009190ab21b9b13900a72009233]
private def page106 : Pages := .branch page104 page105
private def page107 : Pages := .page #[0x2f1030e0ba30ef0010c1d,0x2de02e0136b137726e3000266803a,0x2de0025136b16800314000263003a,0x2802e0168013770308000247803a,0x2e0002502fb030302de023f13771680111313b8136b0ab20ab2008e23,0x2fe031408d30ab2008e25,0x3150028030d02e202e0016d13851680111713be13770ab20ab4000e33,0x30a031608dd0ab4000e35,0x3e003d030a016d003b02e2000005a408dd0ab2167f13be056c009033,0x30d03181117056c009035,0x3f0033030a016d02e302e2095b0f0008dd0ab21b5113be0a4e009233,0x36031a1e000a4e009234,0x30d031a11170a4e009235,0x31c00360319003a003f003d1b651e0016831e00095b05a4095e001243,0x33031d0f00095e001244,0x3e031d0000095e001245]
private def page108 : Pages := .branch page106 page107
private def page109 : Pages := .branch page103 page108
private def page110 : Pages := .page #[0x22007c00660007007a00460eff14620b630f0007d503c007ee00880b,0x50090000007ee00880d,0x1c001900910029007d007c095b0f0007ed0d24189d146209b0000a23,0x1600921e0009b0000a24,0x2200920eff09b0000a25,0x2d00880055000f007f004b0eff145e0b630f0007db03c007f4000c1b,0xd0095000007f4000c1d,0x840086113111372269000266803a,0x84002511311680054e000263003a,0x280086168011370548000247803a,0x8600250022009300840029113716800eff145011310d24095c008e23,0x91009a07ed095c008e25,0x9b0028002d00880086002f114916800eff145e11370d24095c000e33,0x96009c07f3095c000e35,0x3f00330096002f00890088095b0f0007f30d2418a1145e09b4009233,0x36009e1e0009b4009234]
private def page111 : Pages := .page #[0x47a048e0bbb0f1801080d,0x1b0454048d023f045204570000059409110ab216931396056c000423,0x48a04911129056c000425,0x4550019048d023f04580457096b0f0009110ab21b9113960a6c000a23,0x1604931e000a6c000a24,0x48a049311290a6c000a25,0x46f016d13940ab21e460002420032,0x461016d11290ab206770002630032,0x46f045e139409110a820002478032,0x461046f04440460045e045d112913940bbd0e2a091101a00914000c1b,0x16d04990ab20914000c1c,0xd049900000914000c1d,0x49b016d000d049a0461046009130ab20000019e11290e2a056c008c1b,0x46f049c1394056c008c1c,0x498049704820481046404630a8206770e2a0a1d1ad30f300f1c010c1b,0x496049e1e460f1c010c1c]
private def page112 : Pages := .branch page110 page111
private def page113 : Pages := .page #[0x5028e000008a200880d,0x28a0289027f025302640263064f0b7c09590eaa1a0710240ec001080b,0x28802911ea40ec001080c,0x27e02910b950ec001080d,0x1c00190290023f02670266095b0f0008a10ab21b0f13f20a2a000a23,0x1602941e000a2a000a24,0x28d0294110b0a2a000a25,0x274016d13e00ab21e920002420032,0x26c016d11030ab206510002630032,0x274026a13e008930b4c0002478032,0x26c02740287021f026a0269110313e00b990e8e0893021e08ae000c1b,0x16d029a0ab208ae000c1c,0xd029a000008ae000c1d,0x29c016d000d029b026c021f08ad0ab20000020411030e8e056c008c1b,0x274029d13e0056c008c1c,0x287029d0b99056c008c1d]
private def page114 : Pages := .branch page112 page113
private def page115 : Pages := .page #[0x16e018f1ec80ea4010c1c,0x67018f0b630ea4010c1d,0x16401530191016e017a01891741213a1a071ec802b9061d0f32018833,0x15901920bd40f32018835,0x161017c119d12cf246d000266803a,0x28017c168012cf03b0000247803a,0x1610028018e0137017c016d119d168010db141612cf0ab20a96000e33,0x18c0196084d0a96000e35,0x191016e017d00440159017f1a071ec8167f23a40bd4111d0df8018c43,0x1890198061d0df8018c44,0x3f0033018c016d01810137095b0f00084d0ab21ab9141609f4009233,0x36019a1e0009f4009234,0x18e019a10db09f4009235,0x8d008c0195016a016c008a0780078003b004e22ecf2d000b9401143b,0x194019d246d0b9401143d,0x187000d0b6f00000b6f000266801a]
private def page116 : Pages := .page #[0x55c05700bc101960a2b000263001a,0x564053d091b138e0a720002630022,0x23f05610ab2112d067b0002478022,0x5920591058c058b05670566067b0a720a2b0e221adf0f200f2201080b,0x55d05931e400f2201080c,0x58a05930bc10f2201080d,0x573016d112d0ab2067b0002630032,0x5200571138e091b0a720002478032,0x597059605590590054505440a72067b0e220a2b1adf0f200f22010c1b,0x53f05981e400f22010c1c,0x58f05980bc10f22010c1d,0x577057913db13db27b7000266803a,0x577002513db168002a4000263003a,0x280579168013db02a4000247803a,0x586024f1a411e0003be0002630052,0x24b05841e001a4103be0002478052]
private def page117 : Pages := .branch page115 page116
private def page118 : Pages := .page #[0x350035e0378034f034d034c111d13a80bb50e4608ed01c408fc000c1b,0x16d03900ab208fc000c1c,0xd0390000008fc000c1d,0x392016d000d03910350034f08fb0ab2000001b6111d0e46056c008c1b,0x35e039313a8056c008c1c,0x37803930bb5056c008c1d,0x38f038e03750374035303520aba066b0e4609ed1aa70f680f06010c1b,0x38d03961e5a0f06010c1c,0x37303960bb10f06010c1d,0x358035a139d13a52743000266803a,0x3580025139d168002e2000263003a,0x28035a168013a502da000247803a,0x35a0025037e038b0358023f13a51680111f13a4139d0ab20ab8008e23,0x381039c08f50ab8008e25,0x39d00280395035e035a016d13ad1680112113a813a50ab20aba000e33,0x392039e08fb0aba000e35]
private def page119 : Pages := .branch page117 page118
private def page120 : Pages := .branch page114 page119
private def page121 : Pages := .branch page109 page120
private def page122 : Pages := .page #[0x500460003004e004a0049000003c0000003da0a95046a0b5c000203,0x700500f000b5c000204,0x9005000000b5c000205,0xd004b00090051004f004e000003c0000003a40b2503da0b64008603,0xf00530f000b64008604,0x3005300000b64008605,0x22002100520007001f00460eff14a40b5b0f00077f03c0079800880b,0x500560000079800880d,0x1c00190057002900230021095b0f0007970d24185b14a4096e000a23,0x1600581e00096e000a24,0x2200580eff096e000a25,0x2d00370055000f0030004b0eff14a40b630f00077f03c007a2000c1b,0xd005b000007a2000c1d,0x31002500220059002a002910db16800eff149210db0d24095c008e23,0x57005d0797095c008e25,0x5e0028002d00370031002f10f316800eff14a410db0d24095c000e33]
private def page123 : Pages := .page #[0x439044e0bb90f1401080d,0x1b0410044d023f040e041300000596090b0ab21691139a056c000423,0x44a04511127056c000425,0x414001604520014041104101b8b1e0016931e0009690596096c008a13,0x1904530f00096c008a14,0x1b04530000096c008a15,0x4550019044d023f04140413096b0f00090b0ab21b8b139a0a6a000a23,0x1604561e000a6a000a24,0x44a045611270a6a000a25,0x42b016d13960ab21e480002420032,0x41d016d11270ab206750002630032,0x42b041a1396090b0a8a0002478032,0x41d042b0444041c041a0419112713960bbd0e2e090b01a60912000c1b,0x16d045c0ab20912000c1c,0xd045c00000912000c1d,0x45e016d000d045d041d041c09110ab2000001a011270e2e056c008c1b]
private def page124 : Pages := .branch page122 page123
private def page125 : Pages := .page #[0x24e024f02280025024c002817511e0013011680167f168004ca00943b,0x249025012cf04ca00943d,0x245024202700eaa111a000242000a,0x5024200000eaa0eaa000263000a,0x245006602700b6308f3000247800a,0x502450003023000660065000002700000031e0b63039c0b96000203,0x24202550eaa0b96000204,0x9025500000b96000205,0xd021c000902560187023000000246000003140b6f031e0b98008603,0x21f02580e8e0b98008604,0x3025800000b98008605,0x1570243084110cf19110002668022,0x23f02430ab210cf061d0002478022,0x157023f000502450243024208410ab20000027010cf0eaa056c00080b,0x257025d0b95056c00080d,0x25e01410257024201570245110114160b950eaa08410270087600880b]
private def page126 : Pages := .branch page124 page125
private def page127 : Pages := .page #[0x147014f0841095c000e35,0x8d008c014c014b013a008a0780078004e404e62ebf2d000b9001143b,0x14a015123350b9001143d,0x2901410d241416213a0002420022,0x13f0022083f0eff173f0002668022,0x13f0141083f14160bd60002630022,0x22014100660007013f00460eff14160b630f00083f03c0084200880b,0x501560000084200880d,0x2d01470eff084117410002668032,0x1370147141608410bd40002478032,0x15401530158014301490043173f213a1741213a01dd01db0db4018833,0x155015a0bd60db4018834,0x159015a0bd40db4018835,0x14e0150119b119d2339000266803a,0x14e0025119b168004e4000263003a,0x2801501680119d04e2000247803a]
private def page128 : Pages := .page #[0x54a054f13d7066000943d,0x54c054b05480547052a052903cc03ca02a802aa37532c560fac01143b,0x36a05513c000fac01143c,0x546055127ad0fac01143d,0x5053600000e240e24000263000a,0x53804b901980bbf0a27000247800a,0x505380003053204b9052e00000198000002640bbf02660bc2000203,0x53605560e240bc2000204,0x9055600000bc2000205,0x542000d0e2200000e22000247801a,0xd05110009055704be053200000198000002620bbf02640bc2008603,0x542055a0e220bc2008604,0x3055a00000bc2008605,0x23f053d0ab2138e1e400002420022,0x539053d0919138e0a740002630022,0x539023f0005053804c4053609190ab200000198112b0e24056c00080b]
private def page129 : Pages := .branch page127 page128
private def page130 : Pages := .page #[0x333034e0bb1056c008c1d,0x34a03490330032f0310030f0ad406650e5209d71a930f800efc010c1b,0x34803511e640efc010c1c,0x32e03510bab0efc010c1d,0x3150317138513912717000266803a,0x31500251385168002fa000263003a,0x2803171680139102ee000247803a,0x3170025033903460315023f13911680111b13ac13850ab20ab6008e23,0x33c035708e70ab6008e25,0x35800280350031b0317016d139d1680111d13b213910ab20ab8000e33,0x34d035908ed0ab8000e35,0x3e031e034d016d0319031b000005a208ed0ab2168313b2056c009033,0x350035b111d056c009035,0x31f0033034d016d031c031b095d0f0008ed0ab21b6513b20a58009233,0x36035d1e000a58009234,0x350035d111d0a58009235]
private def page131 : Pages := .branch page129 page130
private def page132 : Pages := .branch page126 page131
private def page133 : Pages := .page #[0xc100c3116f117322e3000266803a,0xc10025116f16800510000263003a,0x2800c316801173050c000247803a,0xc30025002200cc00c10029117316800eff142c116f0d24095c008e23,0xca00d30821095c008e25,0xd40028002d00c500c3002f117d16800eff143211730d24095c000e33,0xcf00d50823095c000e35,0x3f003300cf002f00c600c5095b0f0008230d2418cd143209d6009233,0x3600d71e0009d6009234,0x2d00d70eff09d6009235,0x8d008c00d200d100c8008a07800780050c05102e132d000b6201143b,0xd000da22e30b6201143d,0x2200cc0066000700ca00460eff142c0b630f00082103c0082a00880b,0x500dc0000082a00880d,0x1c001900dd002900cd00cc095b0f0008290d2418d3142c09da000a23,0x1600de1e0009da000a24]
private def page134 : Pages := .page #[0x4cf001904c7023f04950494096d0f0009150ab21b9513940a6e000a23,0x1604d01e000a6e000a24,0x4c404d0112b0a6e000a25,0x4a9016d13920ab21e440002420032,0x4a9049b139209130a7e0002478032,0x46104a904be049d049b049a112913920bbf0e280913019e0918000c1b,0x16d04d50ab20918000c1c,0xd04d500000918000c1d,0x4d7016d000d04d60461049d09170ab20000019a11290e28056c008c1b,0x4a904d81392056c008c1c,0x4be04d80bbf056c008c1d,0x4d4049704bb04ba04a0049f0a7e06770e280a1f1ad90f2a0f1c010c1b,0x4d304db1e440f1c010c1c,0x4a504a713cf13d127a1000266803a,0x4a5002513cf168002b0000263003a,0x2804a7168013d102ae000247803a]
private def page135 : Pages := .branch page133 page134
private def page136 : Pages := .page #[0x2ab029c13ce08ad0b200002478032,0x29f02ab02bf029e029c029b110513ce0ba30e7408ad020408c8000c1b,0x16d02d10ab208c8000c1c,0xd02d1000008c8000c1d,0x2d3016d000d02d2029f029e08c70ab2000001ea11050e74056c008c1b,0x2ab02d413ce056c008c1c,0x2bf02d40ba3056c008c1d,0x2d002cf02bc02bb02a202a10b2006530e7409951a690fc00ee0010c1b,0x2ce02d71e800ee0010c1c,0x2ba02d70b990ee0010c1d,0x2a702a9134f135926a9000266803a,0x2a70025134f16800330000263003a,0x2802a9168013590326000247803a,0x2a90025028d02cc02a7023f13591680110b13c6134f0ab20aae008e23,0x2c702dd08bd0aae008e25,0x2de002802d602ab02a9016d136b1680110f13ce13590ab20ab0000e33]
private def page137 : Pages := .branch page135 page136
private def page138 : Pages := .page #[0x1610028018e01b801b4016d119d168010db140612ed0ab20a96000e33,0x1c601d0085f0a96000e35,0x1cb01c2017d004401c301b61a1f1eb8167f23a40bae142d0e08018c43,0x1a501d206290e08018c44,0x3f003301c6016d01b901b8095b0f00085f0ab21ad514060a00009233,0x3601d41e000a00009234,0x18e01d410db0a00009235,0x8d008c01cf016a01bb008a07800780039204e230152d000b9401143b,0x1ce01d7248b0b9401143d,0x18701c50b6f0252091d000263001a,0x1c8000d0e9a00000e9a000247801a,0xd01c500090065018701bf000002520000039c0b6f03300b70008603,0x1c801db0e9a0b70008604,0x1cd0165007801a101c1004703b50bd407a30f0017f912c00ca601080b,0x7701dd0b630ca601080d,0x1d5016d14000ab21eb20002420032]
private def page139 : Pages := .page #[0x5a305cf152e0b24000e34,0x5cb05cf09870b24000e35,0x5d105a305cb05d005a505be14ab152e09870a0a1469130a02da008e33,0x5ce05d2120d02da008e35,0x3e05c105cb05d005bc05be0000039c09870a0a17f7130a068e009033,0x5ce05d4120d068e009035,0x5bf003605ce05be05c205d01ca11e00120d130a0a5d0a0a010e001233,0x5cb05d60987010e001235,0x5d705ab05cb05d005bf05be0a950dfa09870a0a1ca1130a0b24009233,0x3605d81e000b24009234,0x5ce05d8120d0b24009235,0x5d3002805da003605d105ab14e716801d311e0014ab0dfa07d2000e4b,0x5a305db152e07d2000e4c,0x5da003605d5003a05d705c11d311e00189b1e000a95039c0ab6001243,0x5dc05dd0d5c0ab6001244,0x3e05dd00000ab6001245]
private def page140 : Pages := .branch page138 page139
private def page141 : Pages := .page #[0x3c203ce11230a62000a25,0x3a3016d13a00ab21e520002420032,0x395016d11210ab2066f0002630032,0x3a3039213a008fb0aa40002478032,0x39503a303bc039403920391112113a00bb90e3c08fb01b60906000c1b,0x16d03d40ab20906000c1c,0xd03d400000906000c1d,0x3d6016d000d03d50395039409050ab2000001ac11210e3c056c008c1b,0x3a303d713a0056c008c1c,0x3bc03d70bb9056c008c1d,0x3d303d203b903b8039803970aa4066f0e3c09ff1ab70f540f0e010c1b,0x3d103da1e520f0e010c1c,0x3b703da0bb50f0e010c1d,0x39d039f13ad13b52763000266803a,0x39d002513ad168002d2000263003a,0x28039f168013b502ca000247803a]
private def page142 : Pages := .branch page140 page141
private def page143 : Pages := .branch page137 page142
private def page144 : Pages := .branch page132 page143
private def page145 : Pages := .branch page121 page144
private def page146 : Pages := .page #[0x8030,0x30002e077f095c000e35,0x18048,0x48,0x8048,0x3400330030002f0032002c077f0f00077f0d24167f1680095c009233,0x10048,0x3600351e00095c009234,0x2d00350eff095c009235,0x40,0x10040,0x18040,0x380036003b003a00340039185b1e00167f1e00077f0780095c001243,0x33003c0f00095c001244,0x8040,0x3e003c0000095c001245]
private def page147 : Pages := .page #[0x3f1024f19f51e00040a0002630052,0x24b03ef1e0019f1040e0002478052,0x3f1024b0425002803ef002519f51e0013c3168019f11680064000143b,0x427043213c7064000143d,0x433024f0427002503f100281a071e0013c7168019f51680064600943b,0x425043413c3064600943d,0x43104300423042203f403f3040e040a02be02c636d32c900f8401143b,0x36a04363c000f8401143c,0x4210436277b0f8401143d,0x503fa00000bb90bb9000266800a,0x5040500000e320e32000263000a,0x40803fa01aa0bb90a0f000247800a,0x50408000303ff03fa03f9000001aa000002780bb9027e0bbc000203,0x405043c0e320bbc000204,0x9043c00000bbc000205,0x400000d0bbb00000bbb000266801a]
private def page148 : Pages := .branch page146 page147
private def page149 : Pages := .page #[0x21f022f0e8e0b70008604,0x2240165007801a10218004703d90bd407a30f00182112c00cc601080b,0x7702310b630cc601080d,0x20f021d13fa086b0b8e0002478032,0x23301a5022e022d022202210b8e06290e8e09291a290ff20ebc010c1b,0x21902341eac0ebc010c1c,0x19f02340b6f0ebc010c1d,0x232015302360219022401a51829213a1a2b1eac03d906290f6a018833,0x23302370b8e0f6a018835,0x1610228119d1301249f000266803a,0x28022816801301037e000247803a,0x2360219017d00440233022a1a2b1eac167f23a40b8e14370e10018c43,0x1a5023b06290e10018c44,0x8d008c023a016a022c008a07800780037e04e230312d000b9401143b,0x239023d249f0b9401143d,0xab2010021]
private def page150 : Pages := .branch page148 page149
private def page151 : Pages := .page #[0x12000251197168004e8000263003a,0x2801221680119904e6000247803a,0x12200250022012b01200029119916800eff141811970d24095c008e23,0x1290132083d095c008e25,0x1330028002d01240122002f119916800eff141811990d24095c000e33,0x12e0134083f095c000e35,0x3f0033012e002f01250124095b0f00083f0d2418e7141809ea009233,0x3601361e0009ea009234,0x2d01360eff09ea009235,0x8d008c013101300127008a0780078004e604e82eb12d000b8e01143b,0x12f013923310b8e01143d,0x29012b0d241418213c0002420022,0x1290022083d0eff173d0002668022,0x129012b083d14180bda0002630022,0x22012b00660007012900460eff14180b630f00083d03c0084000880b,0x5013e0000084000880d]
private def page152 : Pages := .page #[0x514000d0e2400000e24000247801a,0xd05110009052e04be04fe00000198000002660bbf02660bc0008603,0x51405310e240bc0008604,0x23f050b0ab213901e420002420022,0x506050b091713900a780002630022,0x506023f0005050504c4050309170ab20000019a112b0e26056c00080b,0x50b05351390056c00080c,0x4c4050b04b9053605060505112b13900bbf0e240917019a091a00880b,0x23f05370ab2091a00880c,0x505370000091a00880d,0x5010534052c052b0509050806790a780a250e261add0f260f1e01080b,0x533053a1e420f1e01080c,0x4cf00190539023f050c050b096d0f0009190ab21b9b13900a72000a23,0x16053c1e000a72000a24,0x4c4053c112b0a72000a25,0x520016d138e0ab21e400002420032]
private def page153 : Pages := .branch page151 page152
private def page154 : Pages := .page #[0x30c000d0e5200000e52000247801a,0xd03090009032c02f602f5000001d4000002aa0bab02b60bb2008603,0x30c03310e520bb2008604,0x3033100000bb2008605,0x23f03030ab213b81e6a0002420022,0x2fe030308d313b80ae40002630022,0x23f02fb0ab2111306610002478022,0x2fe023f000502fd02fb02fa08d30ab2000001de11130e5a056c00080b,0x303033713b8056c00080c,0x32d03370baf056c00080d,0x3390303032d033802fe02fd111b13b80baf0e4c08d301de08e800880b,0x23f033a0ab208e800880c,0x5033a000008e800880d,0x3360335032a03290301030006610ae409c90e5a1a890f8e0ef601080b,0x334033d1e6a0ef601080c,0x328033d0ba70ef601080d]
private def page155 : Pages := .branch page153 page154
private def page156 : Pages := .branch page150 page155
private def page157 : Pages := .page #[0xa900af0807095c000e35,0x3f003300a9002f00a0009f095b0f0008070d2418b3144c09c2009233,0x3600b11e0009c2009234,0x2d00b10eff09c2009235,0x8d008c00ac00ab00a2008a07800780053005362d852d000b3601143b,0xaa00b422990b3601143d,0x2200a60066000700a400460eff14400b630f00080303c0081400880b,0x500b60000081400880d,0x1c001900b7002900a700a6095b0f0008130d2418bf144009cc000a23,0x1600b81e0009cc000a24,0x2200b80eff09cc000a25,0x2d00b20055000f00a9004b0eff143e0b630f00080703c00818000c1b,0xd00bb00000818000c1d,0xae00b0115f116322c3000266803a,0xae0025115f16800520000263003a,0x2800b016801163051c000247803a]
private def page158 : Pages := .page #[0x4a504af13cf065600943d,0x4ac04ab04a304a20479047803ea03e402b002b8371d2c6e0f9a01143b,0x36a04b13c000f9a01143c,0x4a104b127970f9a01143d,0x5047f00000bbd0bbd000266800a,0x5048900000e2a0e2a000263000a,0x48c047f01a00bbd0a1d000247800a,0x5048c00030484047f047e000001a00000026c0bbd02700bc0000203,0x48904b70e2a0bc0000204,0x904b700000bc0000205,0x444049a0bbd019e0a1f000263001a,0x49d000d0e2800000e28000247801a,0xd049a000904b8044404840000019e0000026a0bbd026c0bc0008603,0x49d04bc0e280bc0008604,0x304bc00000bc0008605,0x23f04940ab213941e460002420022]
private def page159 : Pages := .branch page157 page158
private def page160 : Pages := .page #[0x2a902af1359057000143d,0x2b0024f02a90025027b002818c91e0013591680186b1680058400943b,0x2a702b1134f058400943d,0x2ae02ad02a502a4027d008a05b4059403420360333b2d000e5201143b,0x2a302b3265d0e5201143d,0x5028200000b9f0b9f000266800a,0x5028c00000e860e86000263000a,0x28f028202100b9f098f000247800a,0x5028f000302860282028100000210000002f40b9f030a0ba0000203,0x28c02b80e860ba0000204,0x287000d0b9900000b99000266801a,0x287029b0b9902040995000263001a,0x29e000d0e7400000e74000247801a,0xd029b000902b90287028600000204000002e60b9902f40ba4008603,0x29e02bd0e740ba4008604,0x302bd00000ba4008605]
private def page161 : Pages := .branch page159 page160
private def page162 : Pages := .page #[0x1a601af0bbe0f62018835,0x1610197119d12e32481000266803a,0x280197168012e3039c000247803a,0x1610028018e019b0197016d119d168010db140c12e30ab20a96000e33,0x1a901b308570a96000e35,0x1ae01a4017d004401a601991a191ebe167f23a40bbe14150e04018c43,0x1a501b506290e04018c44,0x3f003301a9016d019c019b095b0f0008570ab21acf140c09fa009233,0x3601b71e0009fa009234,0x18e01b710db09fa009235,0x8d008c01b2016a019e008a07800780039c04e230012d000b9401143b,0x1b101ba24810b9401143d,0x18701a80b6f025a0915000263001a,0x1ab000d0ea000000ea0000247801a,0xd01a800090065018701860000025a0000039c0b6f033a0b70008603,0x1ab01be0ea00b70008604]
private def page163 : Pages := .page #[0x57905af13db073400143d,0x5b0024f057905a3058600281b0f1e0013db152e1a411680066600943b,0x5a505b11469066600943d,0x5730520055c054205710570112d138e0bc10e22091b0196091c000c1b,0x5a705b30a6e091c000c1c,0x57105a7000d05b405730542091b0a6e00000152112d0e2205ea008c1b,0x52005b5138e05ea008c1c,0x55c05b50bc105ea008c1d,0x5a5002805b70520057905a71469168011ab138e13db0a6e0afa000e33,0x5a305b8152e0afa000e34,0x57105b8091b0afa000e35,0x3e05ad057105b905a905200000042c091b0a341717138e064c009033,0x5b705bb11ab064c009035,0x5ae05ab057105b9057d052009cd0dfa091b0a341b9f138e0af6009233,0x3605bd1e000af6009234,0x5b705bd11ab0af6009235]
private def page164 : Pages := .branch page162 page163
private def page165 : Pages := .page #[0x39903ae27430f5601143d,0x5037200000bb30bb3000266800a,0x5037d00000e400e40000263000a,0x380037201bc0bb309f7000247800a,0x503800003037703720371000001bc000002900bb302980bb8000203,0x37d03b40e400bb8000204,0x903b400000bb8000205,0x378000d0bb500000bb5000266801a,0x37803910bb501b609ff000263001a,0x394000d0e3c00000e3c000247801a,0xd0391000903b503780377000001b6000002880bb502900bba008603,0x39403ba0e3c0bba008604,0x303ba00000bba008605,0x23f038b0ab213a41e560002420022,0x381038b08f513a40aae0002630022,0x23f037e0ab2111f066d0002478022]
private def page166 : Pages := .branch page164 page165
private def page167 : Pages := .branch page161 page166
private def page168 : Pages := .branch page156 page167
private def page169 : Pages := .page #[0x6000250022006c005e002910fd16800eff147810f30d24095c008e23,0x6a007007b7095c008e25,0x710028002d00620060002f111316800eff148a10fd0d24095c000e33,0x6f007207bf095c000e35,0x3f0033006f002f00630062095b0f0007bf0d241875148a098e009233,0x3600741e00098e009234,0x2d00740eff098e009235,0x5006600000b630b63000266800a,0x46006603c00b6307a3000247800a,0x22006c00660007006a00460eff14780b630f0007b703c007d600880b,0x50079000007d600880d,0x1c0019007a0029006d006c095b0f0007d50d2418871478099e000a23,0x16007b1e00099e000a24,0x22007b0eff099e000a25,0x2d00750055000f006f004b0eff14720b630f0007bf03c007dc000c1b,0xd007e000007dc000c1d]
private def page170 : Pages := .page #[0x461046e11290a6c009235,0x435024f1a091e0003f60002630052,0x24b04331e001a0703f80002478052,0x435024b04690028043300251a091e0013c716801a071680064600143b,0x46b047313cf064600143d,0x474024f046b0025043500281a151e0013cf16801a091680065400943b,0x469047513c7065400943d,0x4720471046704660438043703f803f602b802bc36ff2c7c0f9201143b,0x36a04773c000f9201143c,0x4650477278b0f9201143d,0x5043e00000bbb0bbb000266800a,0x5044900000e2e0e2e000263000a,0x44c043e01a60bbb0a15000247800a,0x5044c00030443043e043d000001a6000002700bbb02760bbe000203,0x449047d0e2e0bbe000204,0x9047d00000bbe000205]
private def page171 : Pages := .branch page169 page170
private def page172 : Pages := .page #[0x261026f08750aaa008e25,0x2700028026c020f0228016d131f1680110313fa13010ab20aaa000e33,0x26a027108930aaa000e35,0x3f0033026a016d0210020f095b0f0008930ab21ae113fa0a20009233,0x3602731e000a20009234,0x26c027311030a20009235,0x251024f17991e0006660002630052,0x24b024e1e00175106ae0002478052,0x251024b02700028024e002517991e00131f168017511680050e00143b,0x2720278133d050e00143d,0x279024f0272002502510028184b1e00133d168017991680054c00943b,0x270027a131f054c00943d,0x2770276023a026e023e008a06ae0666037e03b030332d000d6a01143b,0x26d027c25d10d6a01143d,0x5025700000b950b95000266800a,0x2600257023c0b950959000247800a]
private def page173 : Pages := .branch page171 page172
private def page174 : Pages := .page #[0x2d01370055000f0147004b0eff14160b630f00084103c00842000c1b,0x16d01700ab20842000c1c,0x147016d000d0171002d000f08410ab2000002700eff0f00056c008c1b,0x13701721416056c008c1c,0x5501720b63056c008c1d,0x38018,0x159016f017500680158004c0bd4044d0f0007a3174112c00d26010c1b,0x16e01761ec80d26010c1c,0x6701760b630d26010c1d,0x16401530178016e0168016f1741213a18891ec801e1044d0e8e018833,0x15901790bd40e8e018835,0x1610028017401370150016d119d168010cf1416119d0ab20a8e000e33,0x147017b08410a8e000e35,0x28040,0x178016e017d00440159004518891ec8167f23a40bd410db0cd0018c43,0x16f017e044d0cd0018c44]
private def page175 : Pages := .page #[0x16d056f0ab2091c000c1c,0xd056f0000091c000c1d,0x571016d000d057004da0542091b0ab200000196112b0e22056c008c1b,0x55c05720bc1056c008c1d,0x54a051e13d713d727af000266803a,0x54a002513d7168002a8000263003a,0x51e00250561053d054a023f13d71680112d138e13d70ab20ac0008e23,0x5640576091b0ac0008e25,0x577002805730520051e016d13db1680112d138e13d70ab20ac0000e33,0x5710578091b0ac0000e35,0x3e04ea0571016d04e5052000000592091b0ab21697138e056c009033,0x573057a112d056c009035,0x4eb00330571016d05210520096d0f00091b0ab21b9d138e0a72009233,0x573057c112d0a72009235,0x57d0036057b003a04eb04ea1b9f1e0016991e00096d05920970001243,0x33057e0f000970001244]
private def page176 : Pages := .branch page174 page175
private def page177 : Pages := .page #[0x5033b00030332032d032c000001ca000002a00baf02aa0bb4000203,0x33803700e4c0bb4000204,0x9037000000bb4000205,0x333000d0bb100000bb1000266801a,0x333034c0bb101c409ed000263001a,0x34f000d0e4600000e46000247801a,0xd034c0009037103330332000001c4000002980bb102a00bb6008603,0x34f03760e460bb6008604,0x3037600000bb6008605,0x23f03460ab213ac1e5e0002420022,0x33c034608e713ac0ac40002630022,0x23f03390ab2111b06690002478022,0x33c023f0005033b0339033808e70ab2000001ca111b0e4c056c00080b,0x346037c13ac056c00080c,0x372037c0bb3056c00080d,0x37e03460372037d033c033b111f13ac0bb30e4008e701ca08f600880b]
private def page178 : Pages := .branch page176 page177
private def page179 : Pages := .branch page173 page178
private def page180 : Pages := .page #[0x500ef0000083200880d,0x1c001900f0002900e000df095b0f0008310d2418d9142609e0000a23,0x1600f11e0009e0000a24,0x2200f10eff09e0000a25,0x2d00eb0055000f00e2004b0eff14240b630f00082b03c00834000c1b,0xd00f400000834000c1d,0xe700e911851187230d000266803a,0xe700251185168004fa000263003a,0x2800e91680118704f8000247803a,0xe90025002200f200e70029118716800eff142011850d24095c008e23,0xf000f90831095c008e25,0xfa0028002d00eb00e9002f118d16800eff142411870d24095c000e33,0xf500fb0833095c000e35,0x3f003300f5002f00ec00eb095b0f0008330d2418db142409e2009233,0x3600fd1e0009e2009234,0x2d00fd0eff09e2009235]
private def page181 : Pages := .page #[0x4ef024f04e3002504b000281a2f1e0013d516801a251680065c00943b,0x4e104f013d3065c00943d,0x4ed04ec04df04de04b304b203da03da02ae02b037312c660fa401143b,0x36a04f23c000fa401143c,0x4dd04f227a10fa401143d,0x504b900000bbf0bbf000266800a,0x504c300000e280e28000263000a,0x4c604b9019c0bbf0a23000247800a,0x504c6000304bd04b904b80000019c000002680bbf026a0bc0000203,0x4c304f80e280bc0000204,0x4be000d0bbf00000bbf000266801a,0x4be04d60bbf019a0a25000263001a,0x4d9000d0e2600000e26000247801a,0xd04d6000904f904be04bd0000019a000002680bbf02680bc0008603,0x4d904fd0e260bc0008604,0x23f04d10ab213921e440002420022]
private def page182 : Pages := .branch page180 page181
private def page183 : Pages := .page #[0x902ee00000ba8000205,0x2bf000d0ba300000ba3000266801a,0x2bf02d20ba301ea09b9000263001a,0x2d5000d0e6200000e62000247801a,0xd02d2000902ef02bf02be000001ea000002c20ba302d00bac008603,0x2d502f40e620bac008604,0x302f400000bac008605,0x23f02cc0ab213c61e780002420022,0x2c702cc08bd13c60b080002630022,0x2c7023f000502c6028d02c408bd0ab2000001f4110b0e6a056c00080b,0x2cc02f913c6056c00080c,0x2f002f90ba7056c00080d,0x2fb02cc02f002fa02c702c6111313c60ba70e5a08bd01f408d400880b,0x23f02fc0ab208d400880c,0x502fc000008d400880d,0x2c202f802ed02ec02ca02c906590b0809ab0e6a1a790fae0eea01080b]
private def page184 : Pages := .branch page182 page183
private def page185 : Pages := .page #[0x1a501ef06290e0a018c44,0x3f003301e3016d01d601d5095b0f0008650ab21adb14000a04009233,0x3601f11e000a04009234,0x18e01f110db0a04009235,0x8d008c01ec016a01d8008a07800780038a04e2301f2d000b9401143b,0x1eb01f424930b9401143d,0x18701e20b6f024c0923000263001a,0x1e5000d0e9400000e94000247801a,0xd01e200090065018701dc0000024c0000039c0b6f032a0b70008603,0x1e501f80e940b70008604,0x1ea0165007801a101de004703c50bd407a30f00180912c00cb401080b,0x7701fa0b630cb401080d,0x1f2016d13fc0ab21eae0002420032,0x1f201e313fc08650b960002478032,0x18e01f2018701e501e301e210db13fc0b6f0e940865024c086a000c1b,0x16d01fe0ab2086a000c1c]
private def page186 : Pages := .page #[0x5ce05d905ea05cd05cb05ca120d12dc0bc50cbe098700ac09ac000c1b,0x5d005f00a0a09ac000c1c,0xd05f0000009ac000c1d,0x5f205d0000d05f105ce05cd09ab0a0a0000005e120d0cbe068e008c1b,0x5d905f312dc068e008c1c,0x5ea05f30bc5068e008c1d,0x5d305e305f505d905d105d014e71676125312dc14ab0a0a0b42000e33,0x5a305f6152e0b42000e34,0x5f205f609ab0b42000e35,0x5f805a305f205f705d305d914ed152e09ab09ec14e712dc035e008e33,0x5f505f91253035e008e35,0x5da003605f505d905df05f71d311e00125312dc0ab509ec02c0001233,0x5f205fb09ab02c0001235,0x5fc05dc05f205f705da05d90c6b0d5c09ab09ec1d3112dc0b6a009233,0x3605fd1e000b6a009234,0x5f505fd12530b6a009235]
private def page187 : Pages := .branch page185 page186
private def page188 : Pages := .page #[0x3ef024f03e3002503ad002819f11e0013c1168019d51680063c00943b,0x3e103f013b9063c00943d,0x3ed03ec03df03de03b003af042e042a02ca02d236992caa0f7001143b,0x36a03f23c000f7001143c,0x3dd03f227630f7001143d,0x503b600000bb70bb7000266800a,0x503c100000e380e38000263000a,0x3c403b601b20bb70a05000247800a,0x503c4000303bb03b603b5000001b2000002820bb702880bba000203,0x3c103f80e380bba000204,0x903f800000bba000205,0x3bc000d0bb900000bb9000266801a,0x3bc03d50bb901ac0a0d000263001a,0x3d8000d0e3400000e34000247801a,0xd03d5000903f903bc03bb000001ac0000027e0bb902820bbc008603,0x3d803fe0e340bbc008604]
private def page189 : Pages := .branch page187 page188
private def page190 : Pages := .branch page184 page189
private def page191 : Pages := .branch page179 page190
private def page192 : Pages := .branch page168 page191
private def page193 : Pages := .branch page145 page192
private def page194 : Pages := .branch page96 page193
private def data1 : Reader 11 := page194.read (by decide)
private def assumptions1 : List (Fact 11) := [(.bound 1 (.pos .y) 480),(.bound 3 (.pos .x) 480),(.bound 6 (.pos .x) 1369),(.bound 4 (.pos .y) 1369),(.bound 7 (.pos .x) 2711)]
private theorem part1_0 : Segment initial assumptions1 data1 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part1_48 : Segment initial assumptions1 data1 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part1_96 : Segment initial assumptions1 data1 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part1_144 : Segment initial assumptions1 data1 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part1_192 : Segment initial assumptions1 data1 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part1_240 : Segment initial assumptions1 data1 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part1_288 : Segment initial assumptions1 data1 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part1_336 : Segment initial assumptions1 data1 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part1_384 : Segment initial assumptions1 data1 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part1_432 : Segment initial assumptions1 data1 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part1_480 : Segment initial assumptions1 data1 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part1_528 : Segment initial assumptions1 data1 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part1_576 : Segment initial assumptions1 data1 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part1_624 : Segment initial assumptions1 data1 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part1_672 : Segment initial assumptions1 data1 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part1_720 : Segment initial assumptions1 data1 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part1_768 : Segment initial assumptions1 data1 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part1_816 : Segment initial assumptions1 data1 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part1_864 : Segment initial assumptions1 data1 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part1_912 : Segment initial assumptions1 data1 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part1_960 : Segment initial assumptions1 data1 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part1_1008 : Segment initial assumptions1 data1 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem part1_1056 : Segment initial assumptions1 data1 1056 1104 := segment_of_test 1056 48 (by decide +kernel)
private theorem part1_1104 : Segment initial assumptions1 data1 1104 1152 := segment_of_test 1104 48 (by decide +kernel)
private theorem part1_1152 : Segment initial assumptions1 data1 1152 1200 := segment_of_test 1152 48 (by decide +kernel)
private theorem part1_1200 : Segment initial assumptions1 data1 1200 1248 := segment_of_test 1200 48 (by decide +kernel)
private theorem part1_1248 : Segment initial assumptions1 data1 1248 1296 := segment_of_test 1248 48 (by decide +kernel)
private theorem part1_1296 : Segment initial assumptions1 data1 1296 1344 := segment_of_test 1296 48 (by decide +kernel)
private theorem part1_1344 : Segment initial assumptions1 data1 1344 1392 := segment_of_test 1344 48 (by decide +kernel)
private theorem part1_1392 : Segment initial assumptions1 data1 1392 1440 := segment_of_test 1392 48 (by decide +kernel)
private theorem part1_1440 : Segment initial assumptions1 data1 1440 1488 := segment_of_test 1440 48 (by decide +kernel)
private theorem part1_1488 : Segment initial assumptions1 data1 1488 1536 := segment_of_test 1488 48 (by decide +kernel)
private theorem part1_1536 : Segment initial assumptions1 data1 1536 1558 := segment_of_test 1536 22 (by decide +kernel)
private theorem leaf1 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .y) 480) (hl2 : Upper (p 3) (.pos .x) 480) (hl3 : Upper (p 6) (.pos .x) 1369) (hl4 : Upper (p 4) (.pos .y) 1369) (hl5 : Upper (p 7) (.pos .x) 2711) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions1) (read:=data1) (last:=1557) hs hd ?_ (append_segment (append_segment (append_segment (append_segment (append_segment part1_0 part1_48) (append_segment part1_96 part1_144)) (append_segment (append_segment part1_192 part1_240) (append_segment part1_288 part1_336))) (append_segment (append_segment (append_segment part1_384 part1_432) (append_segment part1_480 part1_528)) (append_segment (append_segment part1_576 part1_624) (append_segment part1_672 part1_720)))) (append_segment (append_segment (append_segment (append_segment part1_768 part1_816) (append_segment part1_864 part1_912)) (append_segment (append_segment part1_960 part1_1008) (append_segment part1_1056 part1_1104))) (append_segment (append_segment (append_segment part1_1152 part1_1200) (append_segment part1_1248 part1_1296)) (append_segment (append_segment part1_1344 part1_1392) (append_segment part1_1440 (append_segment part1_1488 part1_1536)))))) (by decide +kernel)
  unfold assumptions1
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl <;> assumption
private def page195 : Pages := .page #[0x76f07f7000507eb07e907e809d90a440000009e11a90ccc063200080b,0x7f208001274063200080c,0x76408000bcf063200080d,0x80207f207640801076f07eb120112740bcf0c4209d9009e09fc00880b,0x7f708030a4409fc00880c,0x50803000009fc00880d,0x1b07ef080507f707ed07f20000030609fb0a44178312740632000423,0x802080612010632000425,0x7f300160807001407f007ef1d351e0018331e000a1503060a80008a13,0x7fa08080cde0a80008a14,0x1b080800000a80008a15,0x80a07fa080507f707f307f20a7f0cde09fb0a441d3512740ba4000a23,0x16080b1e000ba4000a24,0x802080b12010ba4000a25,0x7f807e2080507f707f5080c14d3153e09fb0a441569125c0422000e23,0x7fc080e16460422000e24]
private def page196 : Pages := .branch page0 page195
private def page197 : Pages := .branch page196 page1
private def page198 : Pages := .page #[0x5f205fe113d0a7a009235,0x600003605fd003a0580057f1bb71e0016a91e00096f0590097c001243,0x3306010f00097c001244,0x3e06010000097c001245,0x5d4024f1c451e0001ba0002630052,0x24b05d21e001c0301fc0002478052,0x5d4024b05fb05ab05d200251c451e00147115de1c031680073e00143b,0x5a30606152f073e00143d,0x607024f05a3002505d405ab1c6d1e00152f16801c4515de082200943b,0x5fb06081471082200943d,0x605060405b405f905bb05ba01fc01ba00ae025c393b2bd0106401143b,0x36a060a3c00106401143c,0x5f8060a2953106401143d,0x505e100000d660d66000263000a,0x5e3055801000bc10ac1000247800a,0x505e3000305dc055805d800000100000002500bc1020a0bc6000203]
private def page199 : Pages := .branch page3 page198
private def page200 : Pages := .branch page197 page199
private def page201 : Pages := .page #[0x24b06ca1e001c9f01600002478052,0x70006ff05b406f406cf06ce0160014600ae01e83a612b6010a201143b,0x36a07013c0010a201143c,0x6f3070129c710a201143d,0x506d500000bcb0bcb000266800a,0x6a306d500de0bcb0aed000247800a,0x506a3000306dc06d506d4000000de000002200bcb01720bce000203,0x6a007060d3e0bce000204,0x9070600000bce000205,0x1b06a9000506a306d706a0000003e8000000de17210d3e0b5600040b,0x70807090bcd0b5600040d,0x69b06e90be7015c0a8b000263001a,0x6ec000d0e0400000e04000247801a,0xd06e900090707069b06dc0000015c000001700be702200be8008603,0x6ec070d0e040be8008604,0x6a4023f000506a306df06a009d30ab2000000de11370d3e056c00080b]
private def page202 : Pages := .branch page10 page201
private def page203 : Pages := .branch page9 page202
private def page204 : Pages := .branch page200 page203
private def page205 : Pages := .page #[0x36067f1e000a8c009234,0x66c067f117d0a8c009235,0x6810036067e003a064206411c091e0016e91e000987057809ac001243,0x3306820f0009ac001244,0x3e0682000009ac001245,0x648024f1cad1e0001520002630052,0x24b06461e001c8f01700002478052,0x648024b067c05ab064600251cad1e00149115de1c8f1680076800143b,0x5a30687152f076800143d,0x688024f05a30025064805ab1c971e00152f16801cad15de082200943b,0x67c06891491082200943d,0x686068505b4067a064b064a0170015200ae01f43a312b70109e01143b,0x36a068b3c00109e01143c,0x679068b29bb109e01143d,0x5065100000bc70bc7000266800a,0x5065e00000d400d40000263000a]
private def page206 : Pages := .branch page16 page205
private def page207 : Pages := .branch page15 page206
private def page208 : Pages := .page #[0x7720752077f071e074c074b1b6d1d541bb91e2006a507eb10be018833,0x76a078008d010be018834,0x75005a3149d152f29cd000266803a,0x7500025149d168001e2000263003a,0x5a30025076c07770750023f152f1680113b12a6149d0ab20ac6008e23,0x76f078409d90ac6008e25,0x5b40783074c076a0782075200ae01e206a508d029cd1d540e0c010e23,0x75e07862b5c0e0c010e24,0x3e0730077c016d075406fa0000051a09570ab2173b136e056c009033,0x779078811d1056c009035,0x7310033077c016d075606fa09e50f0009570ab21c61136e0a94009233,0x36078a1e000a94009234,0x779078a11d10a94009235,0x78c00360789003a073107301c651e00173d1e0009e5051a09e8001243,0x33078d0f0009e8001244,0x3e078d000009e8001245]
private def page209 : Pages := .branch page21 page208
private def page210 : Pages := .branch page20 page209
private def page211 : Pages := .branch page207 page210
private def page212 : Pages := .branch page204 page211
private def page213 : Pages := .page #[0x63f0036063c003a060306021bd31e0016b91e00097b05840988001243,0x3306400f000988001244,0x3e064000000988001245,0x609024f1c931e00016c0002630052,0x24b06071e001c6d01920002478052,0x609024b063a05ab060700251c931e00148b15de1c6d1680076000143b,0x5a30645152f076000143d,0x646024f05a30025060905ab1c8f1e00152f16801c9315de082200943b,0x63a0647148b082200943d,0x644064305b40638060c060b0192016c00ae020e39b72b9c109001143b,0x36a06493c00109001143c,0x637064929a1109001143d,0x5061100000bc50bc5000266800a,0x5061c00000d480d48000263000a,0x61f061100e80bc50add000247800a,0x5061f0003061706110610000000e8000002400bc501a00bc8000203]
private def page214 : Pages := .branch page28 page213
private def page215 : Pages := .branch page27 page214
private def page216 : Pages := .page #[0x710071b0708073f07130712113912a80bcd0d3c09d500dc09d800880b,0x23f07400ab209d800880c,0x50740000009d800880d,0x726073d073706d10716071506a308d20af10d3e1b670dbc0f9e01080b,0x72a07431d560f9e01080c,0x73607430bcd0f9e01080d,0x71c001607390014071907181c911e0017251e0009d503e609d8008a13,0x5b607460dbc09d8008a14,0x1b0746000009d8008a15,0x6f1072407e51bb711cf0004d58032,0x745072a0724071e072606f11b6b1d561bb71e2006a307e510be018833,0x73d074a08d210be018834,0x71f074a0a1810be018835,0x72805a3149b152f29cb000266803a,0x7280025149b168001e4000263003a,0x5a300250710071b0728023f152f1680113912a8149b0ab20ac6008e23]
private def page217 : Pages := .branch page33 page216
private def page218 : Pages := .branch page32 page217
private def page219 : Pages := .branch page215 page218
private def page220 : Pages := .page #[0x6ad06bf11b3056c009035,0x684003306b2016d0681068009ab0f0009510ab21c0913740a90009233,0x3606c11e000a90009234,0x6ad06c111b30a90009235,0x6c3003606c0003a068406831c431e00171f1e0009ab055409d4001243,0x3306c40f0009d4001244,0x3e06c4000009d4001245,0x68a024f1cb31e00014c0002630052,0x24b06881e001c9701680002478052,0x68a024b06be05ab068800251cb31e00149715de1c971680077000143b,0x5a306c9152f077000143d,0x6ca024f05a30025068a05ab1c9f1e00152f16801cb315de082200943b,0x6be06cb1497082200943d,0x6c806c705b406bc068d068c0168014c00ae01ee3a592b6210a001143b,0x36a06cd3c0010a001143c,0x6bb06cd29c110a001143d]
private def page221 : Pages := .branch page39 page220
private def page222 : Pages := .branch page38 page221
private def page223 : Pages := .page #[0x564023f0005056305610560091b0ab200000196112d0e22056c00080b,0x5b205c01338056c00080c,0x56105b2055805c105640563112d13380bc10dcc091b0196096400880b,0x23f05c20ab2096400880c,0x505c20000096400880d,0x59205bf058c058b05950594067b0a1c0a2b0e221ae30f1e0f2201080b,0x5be05c51dea0f2201080c,0x5b3001605bd0014056c05b01bf51e0016af1e00096f04ee0982008a13,0x5b605c70dbc0982008a14,0x1b05c700000982008a15,0x5c905b605c4023f05b305b209810dbc09630ab21bf513380b2e000a23,0x1605ca1e000b2e000a24,0x56105ca112d0b2e000a25,0x59505be059a053f059205961ae31dea1ae31e40067b067b109e018833,0x5bf05cd0a1c109e018834,0x5a30025056105cb0577023f152f1680112d12d213db0ab20ac0008e23]
private def page224 : Pages := .branch page41 page223
private def page225 : Pages := .page #[0x7bf07be05b407b4079807970156013e00ae01e03a732b5a10a601143b,0x7b307c029cf10a601143d,0x507a100000d3a0d3a000263000a,0x5076e0003076807640763000000d8000002180bcf016c0bd0000203,0x7a107c30d3a0bd0000204,0x76907a90be901580a91000263001a,0x7ac000d0e0000000e00000247801a,0xd07a9000907c407690768000001580000016a0be902180bea008603,0x7ac07c70e000bea008604,0x7b2079f079a07c207a407a306a908cc0af70d3a1b6f0db00fa201080b,0x7b607c91d4c0fa201080c,0x79907c90bcf0fa201080d,0x7b107af07f11bbd11d70004d58032,0x78b07aa136c09590a120002478032,0x7cd07b107c607c507af07ae0a1207f10e000a911bbd0e4a0fd6010c1b,0x7a607ce1e1e0fd6010c1c]
private def page226 : Pages := .branch page44 page225
private def page227 : Pages := .branch page224 page226
private def page228 : Pages := .branch page222 page227
private def page229 : Pages := .branch page219 page228
private def page230 : Pages := .branch page212 page229
private def page231 : Pages := .page #[0x5061e000009ca00880d,0x592061a060e060d05e705e6067b09020ac10d661b0d0e380f7a01080b,0x61906211d660f7a01080c,0x58a06210bc10f7a01080d,0x5ed00160613001405ea05e91c791e0017131e0009b9040209cc008a13,0x5b606240dbc09cc008a14,0x1b0624000009cc008a15,0x62605b60620023f05ed05ec09cb0dbc09c90ab21c7912b40b54000a23,0x1606271e000b54000a24,0x61d062711310b54000a25,0x5ff016d13860ab21e380002420032,0x5ff05f0138609290a5c0002478032,0x5f205ff0618054205f005ef113d13860be10e2209290188093e000c1b,0x16d062c0ab2093e000c1c,0xd062c0000093e000c1d,0x62e016d000d062d05f20542093d0ab200000174113d0e22056c008c1b]
private def page232 : Pages := .branch page52 page231
private def page233 : Pages := .branch page51 page232
private def page234 : Pages := .page #[0x6ea016d000d06e9071d06ec09550ab20000015c11cd0e04056c008c1b,0x6fa0720136e056c008c1c,0x71f06f1070c070b06ef06ee0a1807e50e040a8b1bb30e560fd0010c1b,0x71e07221e200fd0010c1c,0x6d807220be70fd0010c1d,0x71606f60724071e06f206f11b671d581bb71e20069d07e510bc018833,0x71f07250a1810bc018835,0x5a300250710071b06be023f152f1680113912a814970ab20ac6008e23,0x713072709d50ac6008e25,0x5b406f4072606dd06f306f600ae01e806a308d629c71d580e08010e23,0x70207292b5e0e08010e24,0x3e06fd06ea016d06f806fa0000052209550ab2172f136e056c009033,0x71d072b11cd056c009035,0x6fe003306ea016d06fb06fa09dd0f0009550ab21c55136e0a92009233,0x71d072d11cd0a92009235,0x72e0036072c003a06fe06fd1c5f1e0017391e0009dd052209e6001243]
private def page235 : Pages := .branch page57 page234
private def page236 : Pages := .branch page56 page235
private def page237 : Pages := .branch page233 page236
private def page238 : Pages := .page #[0x66a069f12aa056c00080c,0x693069f0bc9056c00080d,0x6a1066a069306a006620661113512aa0bc90d3e09cf00e209d400880b,0x23f06a20ab209d400880c,0x506a2000009d400880d,0x69e069d0690068f06650664068108da0ae50d401b4f0dd40f8e01080b,0x69c06a51d5c0f8e01080c,0x68e06a50bc70f8e01080d,0x66b001606950014066806671c891e00171f1e0009cf03ec09d4008a13,0x5b606a80dbc09d4008a14,0x1b06a8000009d4008a15,0x6aa05b606a4023f066b066a09d30dbc09d30ab21c8912aa0b56000a23,0x6a106ab11350b56000a25,0x678067607d31b9311b30004d58032,0x680016d13740ab21e260002420032,0x68006711374094b0a280002478032]
private def page239 : Pages := .branch page63 page238
private def page240 : Pages := .branch page62 page239
private def page241 : Pages := .page #[0x59f059e059d059c0589058803be03be02a402a4375f2c500fb401143b,0x36a05a03c000fb401143c,0x59b05a027b70fb401143d,0x152f008039,0x57705a313db152f290b000266803a,0x2805a31680152f0150000247803a,0x5a30025056e001605770019152f16801b9f1e0013db0f000822008e2b,0x2805a616800822008e2c,0x586024b05770028058400251a411e0013db16801a411680066600143b,0x5a305a8152f066600143d,0x5a9024f05a30025058600281b951e00152f16801a411680082200943b,0x24b05aa1e00082200943c,0x57705aa13db082200943d,0x59f059e05a5059c05a205a103be03be015002a4376b2c4c0fb401143b,0x5a405ad290b0fb401143d,0x56e001605690014056c056b1b9f1e0016991e00096f05900970008a13]
private def page242 : Pages := .branch page65 page241
private def page243 : Pages := .page #[0x76f023f0005076e076c073f09d90ab2000000d8113b0d3c056c00080b,0x77707a012a6056c00080c,0x74c079f079a07600772077106a508cc0af70d3c1b6d0db40fa001080b,0x78707a21d500fa001080c,0x79907a20bcf0fa001080d,0x781077f07ed1bb911d30004d58032,0x78b016d136c0ab21e1e0002420032,0x78b077c136c09570a140002478032,0x7a5078b07690721077c077b11d3136c0be90e020957015a095a000c1b,0x16d07a80ab2095a000c1c,0xd07a80000095a000c1d,0x7aa016d000d07a907a5072109590ab20000015811d30e02056c008c1b,0x78b07ab136c056c008c1c,0x7a70781073a079e077f077e0a1407ed0e020a8f1bb90e4e0fd4010c1b,0x7a607ad1e1e0fd4010c1c,0x79d07ad0be90fd4010c1d]
private def page244 : Pages := .branch page68 page243
private def page245 : Pages := .branch page242 page244
private def page246 : Pages := .branch page240 page245
private def page247 : Pages := .branch page237 page246
private def page248 : Pages := .page #[0x65f06280651065e0620061f113312ac0bc70d4009c900e809d000880b,0x23f06600ab209d000880c,0x50660000009d000880d,0x65c065b064e064d06230622067f08e20add0d481b3b0dec0f8a01080b,0x65a06631d5e0f8a01080c,0x64c06630bc50f8a01080d,0x629001606530014062606251c851e00171b1e0009cb03f009d0008a13,0x5b606660dbc09d0008a14,0x1b0666000009d0008a15,0x66805b60662023f0629062809cf0dbc09cf0ab21c8512ac0b56000a23,0x1606691e000b56000a24,0x65f066911330b56000a25,0x636063407af1b4b117d0004d58032,0x63e016d137a0ab21e2c0002420032,0x63e062e137a093d0a3c0002478032,0x66c063e06590630062e062d117d137a0be50e1a093d0174094c000c1b]
private def page249 : Pages := .branch page75 page248
private def page250 : Pages := .branch page74 page249
private def page251 : Pages := .page #[0x5073f00000d3c0d3c000263000a,0x741070800da0bcd0af3000247800a,0x507410003073c07080707000000da0000021a0bcd01700bd0000203,0x73f07620d3c0bd0000204,0x9076200000bd0000205,0x1b0747000507410739073f000003e4000000da17250d3c0b5800040b,0x76407650bcf0b5800040d,0xd06e900090763069b073c0000015c0000016c0be7021a0bea008603,0x72107670e020bea008604,0x3076700000bea008605,0x742071b09d712a808d00002630022,0x742023f000507410710073f09d70ab2000000da11390d3c056c00080b,0x764076b0bcf056c00080d,0x76c071b0764073f07420741113b12a80bcf0d3c09d700da09da00880b,0x23f076d0ab209da00880c,0x5076d000009da00880d]
private def page252 : Pages := .branch page80 page251
private def page253 : Pages := .branch page79 page252
private def page254 : Pages := .branch page250 page253
private def page255 : Pages := .page #[0x6ba06dd06d206d106a706a6068f08d60aeb0d3e1b550dce0f9601080b,0x69c06e01d5c0f9601080c,0x6d006e00bc90f9601080d,0x6aa05b606a4023f06ac066a09d30dbc09d30ab21c8b12aa0b56000a23,0x6df06e311370b56000a25,0x6b906b707dd1ba911c30004d58032,0x6c2016d13700ab21e220002420032,0x6c206b2137009510a1e0002478032,0x6e506c2069b06b406b206b111c313700be70e08095101600956000c1b,0x16d06e80ab20956000c1c,0xd06e800000956000c1d,0x6ea016d000d06e906e506b409550ab20000015c11c30e08056c008c1b,0x6c206eb1370056c008c1c,0x6e706b906da06d906b706b60a1e07dd0e080a871ba90e620fcc010c1b,0x6e606ed1e220fcc010c1c,0x6d806ed0be70fcc010c1d]
private def page256 : Pages := .branch page86 page255
private def page257 : Pages := .branch page85 page256
private def page258 : Pages := .page #[0x5c4023f000505c3056105c109630ab20000014e112d0dcc056c00080b,0x5cb05e012d2056c00080c,0x56105cb055805e105c405c3112d12d20bc10d660963014e09b200880b,0x23f05e20ab209b200880c,0x505e2000009b200880d,0x59205df05d605d5059505c6067b096e0a730dcc1ae30ec80f4c01080b,0x5de05e51d840f4c01080c,0x58a05e50bc10f4c01080d,0x5cc001605da001405c905c81c5b1e0016fb1e000981043a09ba008a13,0x5b605e80dbc09ba008a14,0x1b05e8000009ba008a15,0x5ea05b605e4023f05cc05cb09b90dbc09b10ab21c5b12d20b4c000a23,0x1605eb1e000b4c000a24,0x56105eb112d0b4c000a25,0x573052005dd054205710570112d138e0bd10e22091b0196092a000c1b,0x16d05ee0ab2092a000c1c]
private def page259 : Pages := .branch page88 page258
private def page260 : Pages := .page #[0x3307df0f0009ee001244,0x3e07df000009ee001245,0x153e010039,0x5a30025076c07770785023f152f1680113b12a6149f0ab20ac6008e23,0x7e207e3153e0ac6008e24,0x5a3002507780016078505b6152f16801c951e00149f0dbc0822008e2b,0x7e207e5153e0822008e2c,0x76f07e40005076e076c07a109d90a78000000d8113b0d3a05da00080b,0x77707e712a605da00080c,0x76407e70bcf05da00080d,0x7e90777076407e8076f076e11a912a60bcf0ccc09d900d809da00880b,0x7e407ea0a7809da00880c,0x1b0774076f07e4079c0777000003e209d90a78172912a605da000423,0x7e907ec11a905da000425,0x778001607ed0014077507741c951e0017831e0009d903e20a16008a13,0x7e607ee0d1c0a16008a14]
private def page261 : Pages := .branch page91 page260
private def page262 : Pages := .branch page259 page261
private def page263 : Pages := .branch page257 page262
private def page264 : Pages := .branch page254 page263
private def page265 : Pages := .branch page247 page264
private def page266 : Pages := .branch page230 page265
private def page267 : Pages := .page #[0x802080e12010422000e25,0x81007fc0802080f07f807f7162316461201122414d30a440b36008e23,0x7e20811153e0b36008e24,0x805081109fb0b36008e25,0x81307e207ff024b0810024f1531153e1d331e0016231e000824000e53,0x7fc081416460824000e54,0x7fd08141d230824000e55,0x81607fc2547164600003e]
private def page268 : Pages := .branch page97 page267
private def page269 : Pages := .branch page268 page98
private def page270 : Pages := .page #[0x5e1060f0d660bc6000204,0x9060f00000bc6000205,0x1b05e9000505e305da05e1000004020000010016fb0d660b4e00040b,0x61106120bc50b4e00040d,0x5dd000d0bd100000bd1000266801a,0x5dd05ef0bd101880a49000263001a,0xd05ef0009061005dd05dc00000188000001a00bd102500be2008603,0x54206160e220be2008604,0x3061600000be2008605,0x23f05ec0ab212b41d660002420022,0x5e405ec09b112b409020002630022,0x5e4023f000505e3056105e109b10ab200000100112d0d66056c00080b,0x5ec061b12b4056c00080c,0x611061b0bc5056c00080d,0x61d05ec0611061c05e405e3113112b40bc50d4809b1010009ca00880b,0x23f061e0ab209ca00880c]
private def page271 : Pages := .branch page100 page270
private def page272 : Pages := .branch page269 page271
private def page273 : Pages := .page #[0x708070f0bcd056c00080d,0x710066a070806a006a406a3113912aa0bcd0d3e09d300de09d600880b,0x23f07110ab209d600880c,0x50711000009d600880d,0x6f206dd070506d106e206e1069d08d60aed0d3e1b5f0dc60f9c01080b,0x6f607141d580f9c01080c,0x70407140bcb0f9c01080d,0x6e40016070a001406aa06a91c8d1e0017231e0009d303e809d6008a13,0x5b607170dbc09d6008a14,0x1b0717000009d6008a15,0x71905b60713023f06e4066a09d50dbc09d50ab21c8d12aa0b58000a23,0x16071a1e000b58000a24,0x710071a11390b58000a25,0x6f106ef07e51bb311cd0004d58032,0x6fa016d136e0ab21e200002420032,0x6fa06ea136e09550a180002478032]
private def page274 : Pages := .branch page107 page273
private def page275 : Pages := .branch page106 page274
private def page276 : Pages := .branch page272 page275
private def page277 : Pages := .page #[0x661065100e20bc70ae5000247800a,0x506610003065806510650000000e2000002340bc701800bca000203,0x65e06910d400bca000204,0x9069100000bca000205,0x1b0667000506610653065e000003ec000000e2171b0d400b5600040b,0x69306940bc90b5600040d,0x659000d0be500000be5000266801a,0x65906700be501660a7f000263001a,0x673000d0e0e00000e0e000247801a,0xd0670000906920659065800000166000001760be502340be8008603,0x67306990e0e0be8008604,0x3069900000be8008605,0x23f066a0ab212aa1d5c0002420022,0x662066a09cf12aa08da0002630022,0x23f065f0ab2113306810002478022,0x662023f00050661065f065e09cf0ab2000000e211330d40056c00080b]
private def page278 : Pages := .branch page113 page277
private def page279 : Pages := .branch page112 page278
private def page280 : Pages := .page #[0x75c024f1cbf1e0001400002630052,0x24b075a1e001ca701580002478052,0x75c024b078505ab075a00251cbf1e00149f15de1ca71680077a00143b,0x5a30792152f077a00143d,0x793024f05a30025075c05ab1ca91e00152f16801cbf15de082200943b,0x7850794149f082200943d,0x791079005b40783075f075e0158014000ae01e23a6f2b5c10a601143b,0x36a07963c0010a601143c,0x782079629cd10a601143d,0x5076400000bcf0bcf000266800a,0x76e076400d80bcf0af7000247800a,0x1b07740005076e0766073f000003e2000000d817270d3c0b5a00040b,0x764079b0bcf0b5a00040d,0x769000d0be900000be9000266801a,0x769077b0be9015a0a8f000263001a,0x76f077709d912a608cc0002630022]
private def page281 : Pages := .branch page118 page280
private def page282 : Pages := .branch page117 page281
private def page283 : Pages := .branch page279 page282
private def page284 : Pages := .branch page276 page283
private def page285 : Pages := .page #[0x61c064f0d480bc8000204,0x9064f00000bc8000205,0x1b06250005061f0613061c000003f0000000e817130d480b5400040b,0x65106520bc70b5400040d,0x618000d0be100000be1000266801a,0x618062d0be101740a6d000263001a,0x630000d0e1a00000e1a000247801a,0xd062d000906500618061700000174000001800be102400be6008603,0x63006570e1a0be6008604,0x3065700000be6008605,0x23f06280ab212ac1d5e0002420022,0x620062809c912ac08e20002630022,0x23f061d0ab21131067f0002478022,0x620023f0005061f061d061c09c90ab2000000e811310d48056c00080b,0x628065d12ac056c00080c,0x651065d0bc7056c00080d]
private def page286 : Pages := .branch page125 page285
private def page287 : Pages := .branch page124 page286
private def page288 : Pages := .page #[0x742074f09d70ac6008e25,0x5b4074e074c073d074d072a00ae01e406a508d229cb1d560e0a010e23,0x70207512b5e0e0a010e24,0x3e073006ea016d072c06fa0000051a09550ab21739136e056c009033,0x749075311cf056c009035,0x731003306ea016d072e06fa09e50f0009550ab21c5f136e0a92009233,0x749075511cf0a92009235,0x735024f1cbd1e0001420002630052,0x24b07331e001ca5015a0002478052,0x735024b075005ab073300251cbd1e00149d15de1ca51680077800143b,0x5a30759152f077800143d,0x75a024f05a30025073505ab1ca71e00152f16801cbd15de082200943b,0x750075b149d082200943d,0x758075705b4074e07030702015a014200ae01e43a692b5e10a401143b,0x36a075d3c0010a401143c,0x74d075d29cb10a401143d]
private def page289 : Pages := .branch page130 page288
private def page290 : Pages := .branch page129 page289
private def page291 : Pages := .branch page287 page290
private def page292 : Pages := .page #[0x5069300000bc90bc9000266800a,0x506a000000d3e0d3e000263000a,0x6a3069300de0bc90aeb000247800a,0x506a30003069a06930692000000de000002260bc901760bcc000203,0x6a006d30d3e0bcc000204,0x906d300000bcc000205,0x1b06a9000506a3069506a0000003e8000000de171f0d3e0b5600040b,0x6d506d60bcb0b5600040d,0x69b000d0be700000be7000266801a,0x69b06b10be701600a87000263001a,0x6b4000d0e0800000e08000247801a,0xd06b1000906d4069b069a00000160000001720be702260be8008603,0x6b406db0e080be8008604,0x6a4066a09d312aa08d60002630022,0x6a4023f000506a306a106a009d30ab2000000de11350d3e056c00080b,0x6d506de0bcb056c00080d]
private def page293 : Pages := .branch page136 page292
private def page294 : Pages := .branch page135 page293
private def page295 : Pages := .page #[0x5c405cf09630ac0008e25,0x5ac024b05d005ab05a900251bfd1e00142315de1b95168006d400143b,0x5a305d1152f06d400143d,0x5d2024f05a3002505ac05ab1c031e00152f16801bfd15de082200943b,0x5d005d31423082200943d,0x505c100000dcc0dcc000263000a,0x5c30558014e0bc10a73000247800a,0x505c30003055b0558058e0000014e000002600bc102600bc2000203,0x5c105d70dcc0bc2000204,0x1b05c8000505c305bd05c10000043a0000014e16af0dcc0b3a00040b,0x55805d90bc10b3a00040d,0xd0570000905d8055c055b000001960000020a0bc102600bd2008603,0x54205db0e220bd2008604,0x305db00000bd2008605,0x23f05cb0ab212d21d840002420022,0x5c405cb096312d2096e0002630022]
private def page296 : Pages := .branch page138 page295
private def page297 : Pages := .page #[0x79d07ce0be90fd6010c1d,0x7cb07b607d007a607b207b11b711d4c1bbf1e1e06a907f110be018833,0x7cd07d10a1210be018835,0x3e07bc07aa016d07b8078b0000051609590ab2173f136c056c009033,0x7cc07d311d7056c009035,0x7bd003307aa016d07ba078b09e90f0009590ab21c67136c0a94009233,0x7cc07d511d70a94009235,0x7d6003607d4003a07bd07bc1c6b1e0017431e0009e9051609ec001243,0x3307d70f0009ec001244,0x3e07d7000009ec001245,0x7b107d007f11bbf11d90004d58032,0x3e07d807aa016d07d4078b0000051409590ab21743136c056c009033,0x7da07db11d9056c009035,0x7d9003307aa016d07d6078b09eb0f0009590ab21c6b136c0a94009233,0x7da07dd11d90a94009235,0x7de003607dc003a07d907d81c6d1e0017451e0009eb051409ee001243]
private def page298 : Pages := .branch page141 page297
private def page299 : Pages := .branch page296 page298
private def page300 : Pages := .branch page294 page299
private def page301 : Pages := .branch page291 page300
private def page302 : Pages := .branch page284 page301
private def page303 : Pages := .page #[0x5ff062f1386056c008c1c,0x618062f0be1056c008c1d,0x62b05f70559061505f505f40a5c07370e220a491ae50f1c0f7a010c1b,0x62a06321e380f7a010c1c,0x61406320bd10f7a010c1d,0x62306190634062a059205f71b3b1d661b4b1e38067b073710b2018833,0x61a0635090210b2018834,0x5fb05a31471152f29a1000266803a,0x5fb002514711680020e000263003a,0x5a30025061d062805fb023f152f1680113112ac14710ab20ac2008e23,0x620063909c90ac2008e25,0x3e0602062e016d05fd05ff00000584093d0ab216a91386056c009033,0x631063b114d056c009035,0x6030033062e016d060005ff097b0f00093d0ab21bb713860a86009233,0x36063d1e000a86009234,0x631063d114d0a86009235]
private def page304 : Pages := .branch page149 page303
private def page305 : Pages := .branch page148 page304
private def page306 : Pages := .page #[0x33072f0f0009e6001244,0x3e072f000009e6001245,0x6cc024b072805ab06ca00251cb91e00149b15de1c9f1680077600143b,0x5a30732152f077600143d,0x733024f05a3002506cc05ab1ca51e00152f16801cb915de082200943b,0x7280734149b082200943d,0x5070800000bcd0bcd000266800a,0x712070800dc0bcd0af1000247800a,0x1b071800050712070a06a0000003e6000000dc17230d3e0b5800040b,0x70807380bcd0b5800040d,0x721000d0e0200000e02000247801a,0xd06e900090707069b070e0000015c000001700be7021c0be8008603,0x721073b0e020be8008604,0x713071b09d512a808d20002630022,0x713023f00050712071006a009d50ab2000000dc11390d3e056c00080b,0x71b073e12a8056c00080c]
private def page307 : Pages := .branch page154 page306
private def page308 : Pages := .branch page153 page307
private def page309 : Pages := .branch page305 page308
private def page310 : Pages := .page #[0x6ad0680069b06730671067011b313740be70e0e094b01660952000c1b,0x16d06b00ab20952000c1c,0xd06b000000952000c1d,0x6b2016d000d06b106ad067309510ab20000016011b30e0e056c008c1b,0x68006b31374056c008c1c,0x6af067806980697067606750a2807d30e0e0a7f1b930e7a0fc4010c1b,0x6ae06b51e260fc4010c1c,0x69606b50be50fc4010c1d,0x6a7069c06b706ae069e06781b551d5c1ba91e26068107d310b8018833,0x69d06b808da10b8018834,0x6af06b80a2810b8018835,0x67c05a31491152f29c1000266803a,0x67c00251491168001ee000263003a,0x5a3002506a1066a067c023f152f1680113512aa14910ab20ac4008e23,0x6a406bd09d30ac4008e25,0x3e068306b2016d067e06800000055409510ab216e91374056c009033]
private def page311 : Pages := .branch page160 page310
private def page312 : Pages := .branch page159 page311
private def page313 : Pages := .page #[0x5a705af0e5e0970008a14,0x56c05a70564023f056e053d096f0e5e091b0ab21b9f138e0ac8000a23,0x1605b11e000ac8000a24,0x56105b1112d0ac8000a25,0x5ab05a315de152f00ae000247803a,0x5a3002505b30016057705a7152f16801bf51e0013db0e5e0822008e2b,0x5ab05b515de0822008e2c,0x5ac024f1bfd1e0002020002630052,0x24b05a91e001b95026a0002478052,0x5b805b705b4059c05ae05a1026a020200ae02a438bf2c4c103001143b,0x36a05b93c00103001143c,0x5a405b9290b103001143d,0x1b05b00005056305690560000004ee0000019616990e220aee00040b,0x55805bc0bc10aee00040d,0x23f05b20ab213381dea0002420022,0x56405b2091b13380a1c0002630022]
private def page314 : Pages := .branch page162 page313
private def page315 : Pages := .page #[0x7a4078707af07a6074c07811b6f1d501bbd1e1e06a507ed10be018833,0x79f07b008cc10be018834,0x7a707b00a1410be018835,0x78505a3149f152f29cf000266803a,0x7850025149f168001e0000263003a,0x5b407b407b2079f07b3078700ae01e006a908cc29cf1d500e0e010e23,0x79707b52b5a0e0e010e24,0x3e078e07aa016d0789078b0000051809590ab2173d136c056c009033,0x7a507b711d3056c009035,0x78f003307aa016d078c078b09e70f0009590ab21c65136c0a94009233,0x7a507b911d30a94009235,0x7ba003607b8003a078f078e1c671e00173f1e0009e7051809ea001243,0x3307bb0f0009ea001244,0x3e07bb000009ea001245,0x795024f1cc11e00013e0002630052,0x24b07931e001ca901560002478052]
private def page316 : Pages := .branch page165 page315
private def page317 : Pages := .branch page314 page316
private def page318 : Pages := .branch page312 page317
private def page319 : Pages := .branch page309 page318
private def page320 : Pages := .page #[0x16d066f0ab2094c000c1c,0xd066f0000094c000c1d,0x671016d000d0670066c0630094b0ab200000166117d0e1a056c008c1b,0x63e0672137a056c008c1c,0x66e063606560655063406330a3c07af0e1a0a6d1b4b0ebe0fb2010c1b,0x66d06741e2c0fb2010c1c,0x65406740be10fb2010c1d,0x665065a0676066d065c06361b4f1d5e1b931e2c067f07af10b6018833,0x65b067708e210b6018834,0x63a05a3148b152f29bb000266803a,0x63a0025148b168001f4000263003a,0x5a30025065f066a063a023f152f1680113312aa148b0ab20ac2008e23,0x662067b09cf0ac2008e25,0x3e06410671016d063c063e00000578094b0ab216b9137a056c009033,0x66c067d117d056c009035,0x64200330671016d063f063e09870f00094b0ab21bd3137a0a8c009233]
private def page321 : Pages := .branch page172 page320
private def page322 : Pages := .branch page171 page321
private def page323 : Pages := .page #[0x74c076a076107600745074406a508d00af30d3c1b6b0db80fa001080b,0x75207701d540fa001080c,0x73607700bcd0fa001080d,0x71c001607660014074807471c911e0017271e0009d703e409da008a13,0x5b607730dbc09da008a14,0x1b0773000009da008a15,0x77505b6076f023f071c071b09d90dbc09d90ab21c9112a80b5a000a23,0x1607761e000b5a000a24,0x76c0776113b0b5a000a25,0x74b072407eb1bb711d10004d58032,0x77906fa0769072106ea06e911d1136e0be90e020955015c0958000c1b,0x16d077a0ab20958000c1c,0xd077a00000958000c1d,0x71f074b073a070b072407230a1807eb0e020a8b1bb70e500fd2010c1b,0x71e077d1e200fd2010c1c,0x6d8077d0be70fd2010c1d]
private def page324 : Pages := .branch page177 page323
private def page325 : Pages := .branch page176 page324
private def page326 : Pages := .branch page322 page325
private def page327 : Pages := .page #[0x6e2069c06ef06e606ba06b91b5f1d5c1bb31e22068f07dd10bc018833,0x6dd06f008d610bc018834,0x6e706f00a1e10bc018835,0x6be05a31497152f29c7000266803a,0x6be00251497168001e8000263003a,0x5b406f406f206dd06f3069c00ae01e8069d08d629c71d5c0e08010e23,0x6ce06f52b600e08010e24,0x3e06c506ea016d06c006c20000052c09550ab2171f1370056c009033,0x6e506f711c3056c009035,0x6c6003306ea016d06c306c209d30f0009550ab21c4313700a92009233,0x3606f91e000a92009234,0x6e506f911c30a92009235,0x6fb003606f8003a06c606c51c551e00172f1e0009d3052c09de001243,0x3306fc0f0009de001244,0x3e06fc000009de001245,0x6cc024f1cb91e0001460002630052]
private def page328 : Pages := .branch page183 page327
private def page329 : Pages := .branch page182 page328
private def page330 : Pages := .page #[0xd05ee0000092a000c1d,0x5f0016d000d05ef0573054209290ab200000188112d0e22056c008c1b,0x5dd05f10bd1056c008c1d,0x59705ce05590590059a05990a7206810e220a2b1ae30f1e0f24010c1b,0x53f05f31e400f24010c1c,0x58f05f30bc10f24010c1d,0x5e705de05f5053f059205ce1b0d1d841ae51e40067b068110a6018833,0x5df05f6096e10a6018834,0x5d005a31423152f2953000266803a,0x5d0002514231680025c000263003a,0x5a30025056105ec05d0023f152f1680112d12b414230ab20ac0008e23,0x5e405fa09b10ac0008e25,0x3e057f05f0016d057b05200000059009290ab21699138e056c009033,0x5f205fc113d056c009035,0x580003305f0016d057d0520096f0f0009290ab21b9f138e0a7a009233,0x3605fe1e000a7a009234]
private def page331 : Pages := .branch page185 page330
private def page332 : Pages := .page #[0x1b07ee00000a16008a15,0x7f007e6076f07e4077807770a150d1c09d90a781c9512a60b8c000a23,0x1607f11e000b8c000a24,0x7e907f111a90b8c000a25,0x78507e2076f07e405a307f2149f153e09d90a78152f127403c0000e23,0x7e907f411a903c0000e25,0x7f5002507e907f2078507e41569168011a91274149f0a780afa008e23,0x7e207f6153e0afa008e24,0x76f07f609d90afa008e25,0x7f5002507f3001607f807e6156916801d351e0014d30d1c0860008e2b,0x7e207f9153e0860008e2c,0x795024b07f807e2079300251cc11e0014d3153e1ca9168007ba00143b,0x24f07fb1e0007ba00143c,0x7f507fb156907ba00143d,0x7fd024f07f507fc079507e21d231e00156916461cc1153e086000943b,0x7f807fe14d3086000943d]
private def page333 : Pages := .branch page188 page332
private def page334 : Pages := .branch page331 page333
private def page335 : Pages := .branch page329 page334
private def page336 : Pages := .branch page326 page335
private def page337 : Pages := .branch page319 page336
private def page338 : Pages := .branch page302 page337
private def page339 : Pages := .branch page266 page338
private def data2 : Reader 11 := page339.read (by decide)
private def assumptions2 : List (Fact 11) := [(.bound 1 (.pos .y) 480),(.bound 3 (.pos .x) 480),(.bound 6 (.pos .x) 1369),(.bound 4 (.pos .y) 1369),(.bound 7 (.neg .x) (-2712)),(.bound 7 (.pos .y) 2719)]
private theorem part2_0 : Segment initial assumptions2 data2 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part2_48 : Segment initial assumptions2 data2 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part2_96 : Segment initial assumptions2 data2 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part2_144 : Segment initial assumptions2 data2 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part2_192 : Segment initial assumptions2 data2 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part2_240 : Segment initial assumptions2 data2 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part2_288 : Segment initial assumptions2 data2 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part2_336 : Segment initial assumptions2 data2 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part2_384 : Segment initial assumptions2 data2 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part2_432 : Segment initial assumptions2 data2 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part2_480 : Segment initial assumptions2 data2 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part2_528 : Segment initial assumptions2 data2 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part2_576 : Segment initial assumptions2 data2 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part2_624 : Segment initial assumptions2 data2 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part2_672 : Segment initial assumptions2 data2 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part2_720 : Segment initial assumptions2 data2 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part2_768 : Segment initial assumptions2 data2 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part2_816 : Segment initial assumptions2 data2 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part2_864 : Segment initial assumptions2 data2 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part2_912 : Segment initial assumptions2 data2 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part2_960 : Segment initial assumptions2 data2 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part2_1008 : Segment initial assumptions2 data2 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem part2_1056 : Segment initial assumptions2 data2 1056 1104 := segment_of_test 1056 48 (by decide +kernel)
private theorem part2_1104 : Segment initial assumptions2 data2 1104 1152 := segment_of_test 1104 48 (by decide +kernel)
private theorem part2_1152 : Segment initial assumptions2 data2 1152 1200 := segment_of_test 1152 48 (by decide +kernel)
private theorem part2_1200 : Segment initial assumptions2 data2 1200 1248 := segment_of_test 1200 48 (by decide +kernel)
private theorem part2_1248 : Segment initial assumptions2 data2 1248 1296 := segment_of_test 1248 48 (by decide +kernel)
private theorem part2_1296 : Segment initial assumptions2 data2 1296 1344 := segment_of_test 1296 48 (by decide +kernel)
private theorem part2_1344 : Segment initial assumptions2 data2 1344 1392 := segment_of_test 1344 48 (by decide +kernel)
private theorem part2_1392 : Segment initial assumptions2 data2 1392 1440 := segment_of_test 1392 48 (by decide +kernel)
private theorem part2_1440 : Segment initial assumptions2 data2 1440 1488 := segment_of_test 1440 48 (by decide +kernel)
private theorem part2_1488 : Segment initial assumptions2 data2 1488 1536 := segment_of_test 1488 48 (by decide +kernel)
private theorem part2_1536 : Segment initial assumptions2 data2 1536 1584 := segment_of_test 1536 48 (by decide +kernel)
private theorem part2_1584 : Segment initial assumptions2 data2 1584 1632 := segment_of_test 1584 48 (by decide +kernel)
private theorem part2_1632 : Segment initial assumptions2 data2 1632 1680 := segment_of_test 1632 48 (by decide +kernel)
private theorem part2_1680 : Segment initial assumptions2 data2 1680 1728 := segment_of_test 1680 48 (by decide +kernel)
private theorem part2_1728 : Segment initial assumptions2 data2 1728 1776 := segment_of_test 1728 48 (by decide +kernel)
private theorem part2_1776 : Segment initial assumptions2 data2 1776 1824 := segment_of_test 1776 48 (by decide +kernel)
private theorem part2_1824 : Segment initial assumptions2 data2 1824 1872 := segment_of_test 1824 48 (by decide +kernel)
private theorem part2_1872 : Segment initial assumptions2 data2 1872 1920 := segment_of_test 1872 48 (by decide +kernel)
private theorem part2_1920 : Segment initial assumptions2 data2 1920 1968 := segment_of_test 1920 48 (by decide +kernel)
private theorem part2_1968 : Segment initial assumptions2 data2 1968 2016 := segment_of_test 1968 48 (by decide +kernel)
private theorem part2_2016 : Segment initial assumptions2 data2 2016 2064 := segment_of_test 2016 48 (by decide +kernel)
private theorem part2_2064 : Segment initial assumptions2 data2 2064 2072 := segment_of_test 2064 8 (by decide +kernel)
private theorem leaf2 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .y) 480) (hl2 : Upper (p 3) (.pos .x) 480) (hl3 : Upper (p 6) (.pos .x) 1369) (hl4 : Upper (p 4) (.pos .y) 1369) (hr5 : Upper (p 7) (.neg .x) (-2712)) (hl6 : Upper (p 7) (.pos .y) 2719) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions2) (read:=data2) (last:=2071) hs hd ?_ (append_segment (append_segment (append_segment (append_segment (append_segment part2_0 part2_48) (append_segment part2_96 (append_segment part2_144 part2_192))) (append_segment (append_segment part2_240 (append_segment part2_288 part2_336)) (append_segment part2_384 (append_segment part2_432 part2_480)))) (append_segment (append_segment (append_segment part2_528 part2_576) (append_segment part2_624 (append_segment part2_672 part2_720))) (append_segment (append_segment part2_768 (append_segment part2_816 part2_864)) (append_segment part2_912 (append_segment part2_960 part2_1008))))) (append_segment (append_segment (append_segment (append_segment part2_1056 part2_1104) (append_segment part2_1152 (append_segment part2_1200 part2_1248))) (append_segment (append_segment part2_1296 (append_segment part2_1344 part2_1392)) (append_segment part2_1440 (append_segment part2_1488 part2_1536)))) (append_segment (append_segment (append_segment part2_1584 part2_1632) (append_segment part2_1680 (append_segment part2_1728 part2_1776))) (append_segment (append_segment part2_1824 (append_segment part2_1872 part2_1920)) (append_segment part2_1968 (append_segment part2_2016 part2_2064)))))) (by decide +kernel)
  unfold assumptions2
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
private def page340 : Pages := .page #[0x3e07fe00000a2e001245,0x7ee024f1d611e00009e0002630052,0x24b07ec1e001d63009c0002478052,0x802080105b407f207f107f0009c009e00ae008c3b3f2b3010e801143b,0x36a08033c0010e801143c,0x7e408032a6f10e801143d,0x7d2079f079a07c207cb07ca06ab08cc0af70d3a1b710daa0fa201080b,0x7f408061d220fa201080c,0x7fa07f612e60a7e1d640002420032,0x7fa07aa12e60959098c0002478032,0x7da07fa076907ac07aa07a911d912e60be90e000959015809c0000c1b,0x7f6080a0a7e09c0000c1c,0xd080a000009c0000c1d,0x80c07f6000d080b07da07ac09bf0a7e000000be11d90e0005ce008c1b,0x7fa080d12e605ce008c1c,0x80907b107c607c507d007cf098c07f10e000a911bbf0e480fd6010c1b]
private def page341 : Pages := .branch page0 page340
private def page342 : Pages := .branch page341 page1
private def page343 : Pages := .branch page342 page199
private def page344 : Pages := .branch page343 page203
private def page345 : Pages := .page #[0x86a087e09ef0850008c25,0x8500859087d0871084d087f154f15ca124b12a015410a440b7a008e23,0x85c088115bc0b7a008e24,0x86a088109ef0b7a008e25,0x850085908720016088305b6154f15ca1d751e0015690dbc0844008e2b,0x85c088415bc0844008e2c,0x883085c088008540850087c156915bc123f1294154f0a500b7a000e33,0x878088609fb0b7a000e35,0x8550036088008540852087c1d811e00123f12940b490a500266001233,0x878088809fb0266001235,0x88908570878087c085508540c610d9609fb0a501d8112940b70009233,0x36088a1e000b70009234,0x880088a123f0b70009235,0x883085c088c003608870857156915bc1daf1e0015750d960860000e4b,0x859088d15ca0860000e4c,0x85d024b0883085c085a08591d851e00156915bc1d8515ca086000143b]
private def page346 : Pages := .branch page13 page345
private def page347 : Pages := .branch page346 page14
private def page348 : Pages := .branch page347 page206
private def page349 : Pages := .branch page348 page210
private def page350 : Pages := .branch page344 page349
private def page351 : Pages := .page #[0x821083f12a405d2008c1c,0x83b08160827082607d0081008e4080b0d180b2b1bbf0d8e1030010c1b,0x83a08411d201030010c1c,0x79d08410be91030010c1d,0x76f0819083908210812081d09d90aa011e512a4119d0a7c0828000833,0x83e084409ed0828000835,0x83e081d084507770839081909ed0a7c121512a611e50aa0083c008c23,0x821084612a4083c008c24,0x76f084609d9083c008c25,0x831081b0843083a081708161bb11d0a1c191d20074b080b10e6018833,0x79f084908cc10e6018834,0x83b084908e410e6018835,0x5a307eb0845077707e20847152f15cc121512a6153f0a680b68008e23,0x76f084c09d90b68008e25,0x84d05ab0848082105a3081d154115de121512a4152f0a7c0b62000e33,0x7eb084e15cc0b62000e34]
private def page352 : Pages := .branch page25 page351
private def page353 : Pages := .branch page352 page26
private def page354 : Pages := .branch page353 page214
private def page355 : Pages := .branch page354 page218
private def page356 : Pages := .page #[0x89008bf15a0087a000e54,0x89108bf1dd5087a000e55,0x8c10890264f15a000003e]
private def page357 : Pages := .branch page36 page356
private def page358 : Pages := .branch page357 page37
private def page359 : Pages := .branch page358 page221
private def page360 : Pages := .branch page359 page227
private def page361 : Pages := .branch page355 page360
private def page362 : Pages := .branch page350 page361
private def page363 : Pages := .page #[0x80007fd080c081d07fb07fa0a2d0d9809bf0a7c1cf312e60b5c009233,0x3608201e000b5c009234,0x814082011e30b5c009235,0x8220036081f003a080007ff1d3f1e0017b51e000a2d036a0a36001243,0x7fd08230d980a36001244,0x3e082300000a36001245,0x769080b0be900be0b2b000263001a,0x80e000d0d1800000d18000247801a,0xd080b000907c4076907c8000000be0000016a0be902160bea008603,0x80e08280d180bea008604,0x76f081209d9119d1b770002668022,0x76f08190005076e081207a109d90aa0000000d8119d0d3a059000080b,0x777082b12a6059000080c,0x81207770764082c076f076e119d12a60bcf0d1609d900d809da00880b,0x819082d0aa009da00880c,0x817079f079a07c2082a0807074b08cc0af70d3a1b770d800fe201080b]
private def page364 : Pages := .branch page49 page363
private def page365 : Pages := .branch page364 page50
private def page366 : Pages := .branch page365 page232
private def page367 : Pages := .branch page366 page236
private def page368 : Pages := .page #[0x8740885089f0882087208710b4b0d7809f70a421d7512a00b78000a23,0x1608a01e000b78000a24,0x87d08a0124b0b78000a25,0x880088b089a087a08780877123f12900bf90ca209fb006e0a06000c1b,0x87c08a30a500a06000c1c,0xd08a300000a06000c1d,0x89f08820880088b087d087c09f70a42123f1290124b0a50085e000833,0x8a108a61288085e000834,0x8a508a60a05085e000835,0x8a508a708a808a1088008820a050a2a12631288123f0a420874008c23,0x88b08a912900874008c24,0x89f08a909f70874008c25,0x887089008a808a1088308aa157515a01263128815690a1c0b8c008e23,0x89308ac15940b8c008e24,0x89f08ac09f70b8c008e25,0x8ae089308ab088b088708a715831594126b129015750a2a0b92000e33]
private def page369 : Pages := .branch page60 page368
private def page370 : Pages := .branch page369 page61
private def page371 : Pages := .branch page370 page239
private def page372 : Pages := .branch page371 page245
private def page373 : Pages := .branch page367 page372
private def page374 : Pages := .page #[0x9085e00000bf0000205,0x1b08350005082e0833082c000003de000000c6172d0d160b5a00040b,0x86008610bef0b5a00040d,0xd083d0009085f076908290000008e000001260be9012e0bf0008603,0x84008630cd20bf0008604,0x3086300000bf0008605,0x76f08470005082e0845082c09d90a68000000c612150d1605f600080b,0x777086612a605f600080c,0x845077708600867076f082e121512a60bef0cb009d900c609f000880b,0x84708680a6809f000880c,0x50868000009f000880d,0x1b0835086a084708620777000003de09ef0a68174912a605f6000423,0x845086b121505f6000425,0x8380016086c0014083608351cf71e00180b1e0009dd03de0a6a008a13,0x5b6086d0dbc0a6a008a14,0x1b086d00000a6a008a15]
private def page375 : Pages := .branch page72 page374
private def page376 : Pages := .branch page375 page73
private def page377 : Pages := .branch page376 page249
private def page378 : Pages := .branch page377 page253
private def page379 : Pages := .page #[0x3307df0f0009ee001244,0x3e07df000009ee001245,0x153f018039,0x79707e22b5a153f161a00028c003a,0x7e205a3153f152f2a6f000266803a,0x7e207e3153f161a00da000263003a,0x7e205ab07de003605a30033153f15de1c6d1e00152f0f000834000e4b,0x7e307e6161a0834000e4c,0x7de003607dc003a07e107e01c6d1e0017451e0009ed051209ee001243,0x7e707e80de609ee001244,0x795024b07e205ab079307e31cc11e00153f15de1ca9161a083400143b,0x24f07ea1e00083400143c,0x5a307ea152f083400143d,0x7ec024f05a307eb079505ab1d631e00152f15cc1cc115de082200943b,0x7e207ed153f082200943d,0x7bf07be05b407e507c107970156013e00ae00da3a752b5a10d001143b]
private def page380 : Pages := .branch page91 page379
private def page381 : Pages := .branch page259 page380
private def page382 : Pages := .branch page257 page381
private def page383 : Pages := .branch page378 page382
private def page384 : Pages := .branch page373 page383
private def page385 : Pages := .branch page362 page384
private def page386 : Pages := .page #[0x808080f1d640fd6010c1c,0x76f023f07da07fa076c07f609d90ab211d912e6113b0a7e07de000833,0x80c081109bf07de000835,0x80c07f60812077707da023f09bf0a7e119d12a611d90ab2080a008c23,0x76f081309d9080a008c25,0x7cb07f407d0080807d207b11b711d221bbf1d6406ab07f110d8018833,0x79f081508cc10d8018834,0x8090815098c10d8018835,0x5a307eb0812077707e2023f152f15cc119d12a6153f0ab20b3e008e23,0x5ab081815de0b3e008e24,0x5b407f20817079f07e407f400ae008c074b08cc2a6f1d220e0e010e23,0x804081a2b180e0e010e24,0x7e205ab081407fa05a307f6153f15de11e312e6152f0a7e0b50000e33,0x7eb081c15cc0b50000e34,0x3e07ff080c081d07f807fa0000036a09bf0a7c17a712e605d2009033,0x814081e11e305d2009035]
private def page387 : Pages := .branch page97 page386
private def page388 : Pages := .branch page387 page98
private def page389 : Pages := .branch page388 page271
private def page390 : Pages := .branch page389 page275
private def page391 : Pages := .page #[0x24f088f1e00086000143c,0x887088f1575086000143d,0x891024f08870890085d085c1dd51e00157515a01d8515bc086c00943b,0x24b08921e00086c00943c,0x88308921569086c00943d,0x50869000308640860085f00000078000000e20bef01260bf6000203,0x86708950cb00bf6000204,0x9089500000bf6000205,0xd087700090896086508640000006e000000ba0bef00e20bfa008603,0x87a08980ca20bfa008604,0x3089800000bfa008605,0x86a088200050869087d086709ef0a4200000078124b0cb0063600080b,0x871089b12a0063600080c,0x87d08710897089c086a0869124b12a00bf50c6a09ef007809f800880b,0x882089d0a4209f800880c,0x5089d000009f800880d]
private def page392 : Pages := .branch page110 page391
private def page393 : Pages := .branch page392 page111
private def page394 : Pages := .branch page393 page278
private def page395 : Pages := .branch page394 page282
private def page396 : Pages := .branch page390 page395
private def page397 : Pages := .page #[0x83e084e09ed0b62000e35,0x8220036084808210825084f1d3f1e00121512a40a350a6a015c001233,0x83e085109ed015c001235,0x85207fd083e084f082208210b490d9809ed0a6a1d3f12a40b6c009233,0x3608531e000b6c009234,0x848085312150b6c009235,0x84d05ab08550036085007fd154115de1d811e00154f0d980836000e4b,0x7eb085615cc0836000e4c,0x7ee024b084d05ab07ec07eb1d611e00154115de1d6315cc083600143b,0x24f08581e00083600143c,0x8500858154f083600143d,0x85a024f0850085907ee05ab1d851e00154f15ca1d6115de084400943b,0x24b085b1e00084400943c,0x84d085b1541084400943d,0x5082e00030829076407c4000000c60000012e0bcf016a0bf0000203,0x82c085e0d160bf0000204]
private def page398 : Pages := .branch page122 page397
private def page399 : Pages := .branch page398 page123
private def page400 : Pages := .branch page399 page286
private def page401 : Pages := .branch page400 page290
private def page402 : Pages := .branch page401 page300
private def page403 : Pages := .branch page396 page402
private def page404 : Pages := .page #[0x81b082f1d0a0fe201080c,0x799082f0bcf0fe201080d,0x1b0774076f0819079c0777000003e209d90aa0172912a60590000423,0x8120832119d0590000425,0x778001608330014077507741c951e00172d1e0009d903e209de008a13,0x5b608340dbc09de008a14,0x1b0834000009de008a15,0x83605b6076f08190778077709dd0dbc09d90aa01c9512a60b5a000a23,0x8120837119d0b5a000a25,0x81607d0080b1bbf11e50004d58032,0x821081d12a40a7c1d200002420032,0x821080c12a409bf08e40002478032,0x83908210769080e080c080b11e512a40be90d1809bf00be09ee000c1b,0x81d083c0a7c09ee000c1c,0xd083c000009ee000c1d,0x83e081d000d083d0839080e09ed0a7c0000008e11e50d1805d2008c1b]
private def page405 : Pages := .branch page146 page404
private def page406 : Pages := .branch page405 page147
private def page407 : Pages := .branch page406 page304
private def page408 : Pages := .branch page407 page308
private def page409 : Pages := .page #[0x89008af15a00b92000e34,0x8a508af0a050b92000e35,0x8b1089008a508b008ae088b159715a00a050a0e158312900308008e33,0x89308b215940308008e34,0x88c003608ab08b3088908b01daf1e00126b128c0c610a0e0320001233,0x8a508b40a050320001235,0x8b5088e08a508b0088c08b30d250d6a0a050a0e1daf128c0b82009233,0x3608b61e000b82009234,0x8ab08b6126b0b82009235,0x8ae089308b8003608b1088e158315941ded1e0015970d6a087a000e4b,0x89008b915a0087a000e4c,0x8b508b90d25087a000e4d,0x8b508ba08bb089008b808930d250d26159f15a01ded1594087c00923b,0x3608bc1e00087c00923c,0x8ae08bc1583087c00923d,0x8ae08bd0894024b08bb024f158315841dd51e00159f1e00087a000e53]
private def page410 : Pages := .branch page157 page409
private def page411 : Pages := .branch page410 page158
private def page412 : Pages := .branch page411 page311
private def page413 : Pages := .branch page412 page317
private def page414 : Pages := .branch page408 page413
private def page415 : Pages := .page #[0x86f05b6086a0847083807770a690dbc09ef0a681cf712a60b60000a23,0x1608701e000b60000a24,0x845087012150b60000a25,0x872001608450871086f08471d751e00121512a00a690a68015c008a23,0x86a087309ef015c008a25,0x84a084308191c1912190004d58032,0x875085408650840083e083d121912940bef0cd209ed008e09fc000c1b,0x84f08760a6a09fc000c1c,0xd0876000009fc000c1d,0x878084f000d08770875084009fb0a6a0000006e12190cd205f2008c1b,0x8540879129405f2008c1c,0x86a0847087508540845084f09ef0a681219129412150a6a0850000833,0x871087b12a00850000834,0x878087b09fb0850000835,0x878087c087d08710875084709fb0a50124b12a012190a680850008c23,0x854087e12940850008c24]
private def page416 : Pages := .branch page169 page415
private def page417 : Pages := .branch page416 page170
private def page418 : Pages := .branch page417 page321
private def page419 : Pages := .branch page418 page325
private def page420 : Pages := .page #[0x36a07ef3c0010d001143c,0x7e407ef2a6f10d001143d,0x7e207eb153f15cc008c000263003a,0x5b407f207d2079f07e407b600ae008c06ab08cc2a6f1d4c0e0e010e23,0x7f007f32b300e0e010e24,0x7e205ab07da078b05a3016d153f15de11d9136c152f0ab20b4e000e33,0x7eb07f515cc0b4e000e34,0x3e07e907aa07f607dc078b000003f809590a7e1745136c05ce009033,0x7da07f711d905ce009035,0x7e107e707aa07f607de078b09ed0de609590a7e1c6d136c0b1a009233,0x3607f91e000b1a009234,0x7da07f911d90b1a009235,0x7e205ab07fb003605a307e7153f15de1cf31e00152f0de60834000e4b,0x7eb07fc15cc0834000e4c,0x7fb003607f8003a07e107e91cf31e0017a71e0009ed03f80a2e001243,0x7fd07fe0d980a2e001244]
private def page421 : Pages := .branch page188 page420
private def page422 : Pages := .branch page331 page421
private def page423 : Pages := .branch page329 page422
private def page424 : Pages := .branch page419 page423
private def page425 : Pages := .branch page414 page424
private def page426 : Pages := .branch page403 page425
private def page427 : Pages := .branch page385 page426
private def data3 : Reader 11 := page427.read (by decide)
private def assumptions3 : List (Fact 11) := [(.bound 1 (.pos .y) 480),(.bound 3 (.pos .x) 480),(.bound 6 (.pos .x) 1369),(.bound 4 (.pos .y) 1369),(.bound 7 (.neg .x) (-2712)),(.bound 7 (.neg .y) (-2720))]
private theorem part3_0 : Segment initial assumptions3 data3 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part3_48 : Segment initial assumptions3 data3 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part3_96 : Segment initial assumptions3 data3 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part3_144 : Segment initial assumptions3 data3 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part3_192 : Segment initial assumptions3 data3 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part3_240 : Segment initial assumptions3 data3 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part3_288 : Segment initial assumptions3 data3 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part3_336 : Segment initial assumptions3 data3 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part3_384 : Segment initial assumptions3 data3 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part3_432 : Segment initial assumptions3 data3 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part3_480 : Segment initial assumptions3 data3 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part3_528 : Segment initial assumptions3 data3 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part3_576 : Segment initial assumptions3 data3 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part3_624 : Segment initial assumptions3 data3 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part3_672 : Segment initial assumptions3 data3 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part3_720 : Segment initial assumptions3 data3 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part3_768 : Segment initial assumptions3 data3 768 816 := segment_of_test 768 48 (by decide +kernel)
private theorem part3_816 : Segment initial assumptions3 data3 816 864 := segment_of_test 816 48 (by decide +kernel)
private theorem part3_864 : Segment initial assumptions3 data3 864 912 := segment_of_test 864 48 (by decide +kernel)
private theorem part3_912 : Segment initial assumptions3 data3 912 960 := segment_of_test 912 48 (by decide +kernel)
private theorem part3_960 : Segment initial assumptions3 data3 960 1008 := segment_of_test 960 48 (by decide +kernel)
private theorem part3_1008 : Segment initial assumptions3 data3 1008 1056 := segment_of_test 1008 48 (by decide +kernel)
private theorem part3_1056 : Segment initial assumptions3 data3 1056 1104 := segment_of_test 1056 48 (by decide +kernel)
private theorem part3_1104 : Segment initial assumptions3 data3 1104 1152 := segment_of_test 1104 48 (by decide +kernel)
private theorem part3_1152 : Segment initial assumptions3 data3 1152 1200 := segment_of_test 1152 48 (by decide +kernel)
private theorem part3_1200 : Segment initial assumptions3 data3 1200 1248 := segment_of_test 1200 48 (by decide +kernel)
private theorem part3_1248 : Segment initial assumptions3 data3 1248 1296 := segment_of_test 1248 48 (by decide +kernel)
private theorem part3_1296 : Segment initial assumptions3 data3 1296 1344 := segment_of_test 1296 48 (by decide +kernel)
private theorem part3_1344 : Segment initial assumptions3 data3 1344 1392 := segment_of_test 1344 48 (by decide +kernel)
private theorem part3_1392 : Segment initial assumptions3 data3 1392 1440 := segment_of_test 1392 48 (by decide +kernel)
private theorem part3_1440 : Segment initial assumptions3 data3 1440 1488 := segment_of_test 1440 48 (by decide +kernel)
private theorem part3_1488 : Segment initial assumptions3 data3 1488 1536 := segment_of_test 1488 48 (by decide +kernel)
private theorem part3_1536 : Segment initial assumptions3 data3 1536 1584 := segment_of_test 1536 48 (by decide +kernel)
private theorem part3_1584 : Segment initial assumptions3 data3 1584 1632 := segment_of_test 1584 48 (by decide +kernel)
private theorem part3_1632 : Segment initial assumptions3 data3 1632 1680 := segment_of_test 1632 48 (by decide +kernel)
private theorem part3_1680 : Segment initial assumptions3 data3 1680 1728 := segment_of_test 1680 48 (by decide +kernel)
private theorem part3_1728 : Segment initial assumptions3 data3 1728 1776 := segment_of_test 1728 48 (by decide +kernel)
private theorem part3_1776 : Segment initial assumptions3 data3 1776 1824 := segment_of_test 1776 48 (by decide +kernel)
private theorem part3_1824 : Segment initial assumptions3 data3 1824 1872 := segment_of_test 1824 48 (by decide +kernel)
private theorem part3_1872 : Segment initial assumptions3 data3 1872 1920 := segment_of_test 1872 48 (by decide +kernel)
private theorem part3_1920 : Segment initial assumptions3 data3 1920 1968 := segment_of_test 1920 48 (by decide +kernel)
private theorem part3_1968 : Segment initial assumptions3 data3 1968 2016 := segment_of_test 1968 48 (by decide +kernel)
private theorem part3_2016 : Segment initial assumptions3 data3 2016 2064 := segment_of_test 2016 48 (by decide +kernel)
private theorem part3_2064 : Segment initial assumptions3 data3 2064 2112 := segment_of_test 2064 48 (by decide +kernel)
private theorem part3_2112 : Segment initial assumptions3 data3 2112 2160 := segment_of_test 2112 48 (by decide +kernel)
private theorem part3_2160 : Segment initial assumptions3 data3 2160 2208 := segment_of_test 2160 48 (by decide +kernel)
private theorem part3_2208 : Segment initial assumptions3 data3 2208 2243 := segment_of_test 2208 35 (by decide +kernel)
private theorem leaf3 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .y) 480) (hl2 : Upper (p 3) (.pos .x) 480) (hl3 : Upper (p 6) (.pos .x) 1369) (hl4 : Upper (p 4) (.pos .y) 1369) (hr5 : Upper (p 7) (.neg .x) (-2712)) (hr6 : Upper (p 7) (.neg .y) (-2720)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions3) (read:=data3) (last:=2242) hs hd ?_ (append_segment (append_segment (append_segment (append_segment (append_segment part3_0 part3_48) (append_segment part3_96 (append_segment part3_144 part3_192))) (append_segment (append_segment part3_240 (append_segment part3_288 part3_336)) (append_segment part3_384 (append_segment part3_432 part3_480)))) (append_segment (append_segment (append_segment part3_528 (append_segment part3_576 part3_624)) (append_segment part3_672 (append_segment part3_720 part3_768))) (append_segment (append_segment part3_816 (append_segment part3_864 part3_912)) (append_segment part3_960 (append_segment part3_1008 part3_1056))))) (append_segment (append_segment (append_segment (append_segment part3_1104 (append_segment part3_1152 part3_1200)) (append_segment part3_1248 (append_segment part3_1296 part3_1344))) (append_segment (append_segment part3_1392 (append_segment part3_1440 part3_1488)) (append_segment part3_1536 (append_segment part3_1584 part3_1632)))) (append_segment (append_segment (append_segment part3_1680 (append_segment part3_1728 part3_1776)) (append_segment part3_1824 (append_segment part3_1872 part3_1920))) (append_segment (append_segment part3_1968 (append_segment part3_2016 part3_2064)) (append_segment part3_2112 (append_segment part3_2160 part3_2208)))))) (by decide +kernel)
  unfold assumptions3
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
private def page428 : Pages := .branch page0 page3
private def page429 : Pages := .page #[0x3e02fe00000a6a001245,0x2d1024d02f2002802cf02ce1c231e00161f16801c851562090c00143b,0x25003011e00090c00143c,0x2f50301144d090c00143d,0x502dd000302d802d402d3000001ee0000029e0ba1035e0bb4000203,0x703040f000bb4000204,0x9030400000bb4000205,0xd02e30009030502d902d8000001740000034c0b81029e0b88008603,0x2e603070db80b88008604,0x3030700000b88008605,0x2ee02fa089d12b40a160002c80032,0x2ee02e9089d1b7d120d0004d58032,0x30b02fa030902e602e402e3120d12b40b870db809390174099c000c1b,0x30a030c0a16099c000c1c,0xd030c0000099c000c1d,0x23f02f1030b02fa02ec030a0ab30b14120d12b411b70a1608ee000833]
private def page430 : Pages := .branch page7 page429
private def page431 : Pages := .branch page428 page430
private def page432 : Pages := .page #[0x27a025b022e022d023602350b6e08150e8e09291a2b0ff00fac010c1b,0x27902801e8c0fac010c1c,0x19f02800b6f0fac010c1d,0x23f025e027802640244016d0ab30c4a112113da10050ab207c0000833,0x27d0283089907c0000835,0x256027502820279025c025b1ab91f181b1b1e8c04a10815107c018833,0x2570285081a107c018834,0x27a02850b6e107c018835,0x228026b02840241025f025e1301162c105912ce14e90c4a0a7c008e23,0x28028816800a7c008e24,0x23f02880ab30a7c008e25,0x28a0028027802640228016d152f1680112113da13010ab20aba000e33,0x27d028b08990aba000e35,0x3a02691e00052023200002420042,0x3e0269027d016d003b02640000052008990ab2167f13da056c009033,0x278028e1121056c009035]
private def page433 : Pages := .branch page13 page432
private def page434 : Pages := .branch page433 page18
private def page435 : Pages := .branch page431 page434
private def page436 : Pages := .page #[0x1c0019023f002901420141095b0f000ab30d2418e914160b32000a23,0x1602401e000b32000a24,0x2202400eff0b32000a25,0x23f0029018e020f0022016d0ab30d2410db13fa0eff0ab2079a000833,0x21d0243086b079a000835,0x2280025024402410161002913011680100512ce119d0d240a18008e23,0x28024516800a18008e24,0x23f02450ab30a18008e25,0x2470028021000360228003314cb16801ae11e0013010f0007b0000e4b,0x250248168007b0000e4c,0x2100036003b003a003f003d1ae11e00167f1e00095b05a4095c001243,0x249024a0ed0095c001244,0x8050,0x10050,0x18050,0x24e024d02470028024c0025167f1e0014cb1680167f168007b000143b]
private def page437 : Pages := .branch page25 page436
private def page438 : Pages := .branch page437 page30
private def page439 : Pages := .page #[0x291003e174d0000174d0002c58042,0x3a02981e0004a422a40002420042,0x2c0003e174d0000174d0002668042,0x2b502ac02c202c102ad02911b551e3e174d22a40af2174d0f4c018c43,0x2b902c3087d0f4c018c44,0x299029602b0016d0294029309650e0a08e30ab21b95138c0ad4009233,0x3602c51e000ad4009234,0x2ab02c511bf0ad4009235,0x2bd002802c7003602bf029615a916801c931e0013e70e0a089e000e4b,0x29b02c815de089e000e4c,0x2c7003602c0003a029902981c931e00174d1e00096504a409f4001243,0x2c902ca0d4009f4001244,0x3e02ca000009f4001245,0x29e024d02bd0028029c029b1aa71e0015a916801b7515de089e00143b,0x25002cd1e00089e00143c,0x2bf02cd13e7089e00143d]
private def page440 : Pages := .branch page36 page439
private def page441 : Pages := .branch page440 page41
private def page442 : Pages := .branch page438 page441
private def page443 : Pages := .branch page435 page442
private def page444 : Pages := .branch page49 page52
private def page445 : Pages := .page #[0x31b031f09ae0308000c4c,0x300031f0a690308000c4d,0x321031b0d7109ae000036]
private def page446 : Pages := .branch page54 page445
private def page447 : Pages := .branch page444 page446
private def page448 : Pages := .page #[0x7029f0f000b9a000204,0x9029f00000b9a000205,0x274000d0b7f00000b7f000266801a,0x274027c0b7f02180967000263001a,0x27f000d0e6e00000e6e000247801a,0xd027c000902a00274027300000218000003660b7f030e0b80008603,0x27f02a50e6e0b80008604,0x28902410c0412ce1ed20002420022,0x23f02840ab310591b0d0002668022,0x284024102a10007023f0277105912ce0b990f000ab302b6099600880b,0x28902a90c04099600880c,0x286028208611b1b11bf0004d58032,0x293016d138c0ab21e3e0002420032,0x293027d138c08990af20002478032,0x2ab02930274027f027d027c11bf138c0b7f0e6e0899021808e4000c1b,0x16d02ae0ab208e4000c1c]
private def page449 : Pages := .branch page60 page448
private def page450 : Pages := .branch page449 page65
private def page451 : Pages := .branch page447 page450
private def page452 : Pages := .page #[0x3a024b1e00057423740002420042,0x2360219017d02600233023c1a2b1eac167f23740b8e14390e30018c43,0x25b026108150e30018c44,0x3f0249021d016d0210020f095b0ed0086b0ab21ae113fa0a26009233,0x3602631e000a26009234,0x18e026310db0a26009235,0x25f0028026500360228024914e916801b011e0013010ed007d4000e4b,0x2510266165007d4000e4c,0x2650036003b003a003f024b1b011e00167f1e00095b0574095c001243,0x26702680e7c095c001244,0x254024d025f00280252025119951e0014e916801ab1165007d400143b,0x250026a1e0007d400143c,0x228026a130107d400143d,0x26c02500228026b025400281ad51e001301162c1995168004ca00943b,0x25f026d14e904ca00943d,0x502590003023000660065000002fc0000031e0b63039c0b96000203]
private def page453 : Pages := .branch page72 page452
private def page454 : Pages := .branch page453 page77
private def page455 : Pages := .page #[0x2c602de132c0aae1dda0002420032,0x2c602b0132c08e30a480002478032,0x2df02c602d902b202b002af11e9132c0b810e2008e301ce093a000c1b,0x2de02e20aae093a000c1c,0xd02e20000093a000c1d,0x2e402de000d02e302df02b209390aae0000017411e90e200574008c1b,0x2c602e5132c0574008c1c,0x2e102b902d602d502b502b40a48087d0e2009b11b550e680ffe010c1b,0x2e002e71dda0ffe010c1c,0x2a202e70b7f0ffe010c1d,0x23f02bc02df02c602b702de0ab30b8a11e9132c10fd0aae087e000833,0x24102ea12ce087e000834,0x2e402ea0939087e000835,0x2db02da02e902e002ba02b91bb11e581b7d1dda05a5087d10b8018833,0x25702ed081a10b8018834,0x2e102ed0a4810b8018835]
private def page456 : Pages := .branch page83 page455
private def page457 : Pages := .branch page456 page88
private def page458 : Pages := .branch page454 page457
private def page459 : Pages := .branch page451 page458
private def page460 : Pages := .branch page443 page459
private def page461 : Pages := .branch page97 page100
private def page462 : Pages := .page #[0x241030f12ce08ee000834,0x30e030f099b08ee000835,0x30e031003110241030b02f1099b09e0128912ce120d0b1407b2008c23,0x2fa031212b407b2008c24,0x23f03120ab307b2008c25,0x2f20028023f031302f50241161f16800ab30b02144d12ce0226000e23,0x311031512890226000e25,0x31603020311024102f2031314af14f4128912ce161f0b020bc0008e23,0x28031716800bc0008e24,0x23f03170ab30bc0008e25,0x3190028031402fa0316031016731680126512b414af09e00b46000e33,0x302031a14f40b46000e34,0x30e031a099b0b46000e35,0x31c0302030e031b031902fa14e114f4099b09ae167312b403e4008e33,0x28031d168003e4008e34,0x314031e02fb0036030e02fd1265129c1d351e00099b0c560308000c4b]
private def page463 : Pages := .branch page104 page462
private def page464 : Pages := .branch page461 page463
private def page465 : Pages := .page #[0x2820279017d028d027a02621b1b1e8c167f23200b6e16450eec018c43,0x286029008610eec018c44,0x3f0267027d016d02650264095b0e7c08990ab21b0113da0a74009233,0x3602921e000a74009234,0x278029211210a74009235,0x28a002802940036028c0267152f16801b951e0013530e7c0822000e4b,0x26b0295162c0822000e4c,0x2940036028f003a003f02691b951e00168d1e00095b05200966001243,0x29602970e0a0966001244,0x3e029700000966001245,0x26e024d028a0028026c026b19b31e00152f16801ad5162c082200143b,0x250029a1e00082200143c,0x28c029a1353082200143d,0x29c0250028c029b026e00281b751e00135315de19b31680057800943b,0x28a029d152f057800943d,0x502770003027302710270000002b60000030e0b95036a0b9a000203]
private def page466 : Pages := .branch page110 page465
private def page467 : Pages := .branch page466 page115
private def page468 : Pages := .branch page464 page467
private def page469 : Pages := .page #[0x50,0x250024f1e0007b000143c,0x228024f130107b000143d,0x252025002280251024e00281ab11e0013011650167f168004ca00943b,0x247025314cb04ca00943d,0x24602410c6812ce1f360002420022,0x23f02440ab310051ab90002668022,0x23f02410ab312ce081a0002630022,0x244024100660007023f0046100512ce0b630f000ab303c0096c00880b,0x24602580c68096c00880c,0x256025502360219023801a51ab91f361a2b1eac03db06291030018833,0x257025a081a1030018834,0x233025a0b8e1030018835,0x2280251024402410247024613011650100512ce14cb0c680a36008e23,0x28025d16800a36008e24,0x23f025d0ab30a36008e25]
private def page470 : Pages := .branch page122 page469
private def page471 : Pages := .branch page470 page127
private def page472 : Pages := .page #[0x2cf025002bf02ce029e00281c851e0013e715621aa71680067a00943b,0x2bd02d015a9067a00943d,0x502aa000302a602a102a00000026e000002ee0b9903660ba2000203,0x702d20f000ba2000204,0x902d200000ba2000205,0x27402af0b7f01ce09b1000263001a,0x2b2000d0e2000000e20000247801a,0xd02af000902d3027402a6000001ce0000035e0b7f02ee0b82008603,0x2b202d70e200b82008604,0x302d700000b82008605,0x2bc02410b8a12ce1e580002420022,0x23f02b70ab310fd1bb10002668022,0x2b7024102d40007023f02aa10fd12ce0ba10f000ab3026e099c00880b,0x2bc02dc0b8a099c00880c,0x2b902c6087d132c0aae0002c80032,0x2b902b5087d1b5511e90004d58032]
private def page473 : Pages := .branch page133 page472
private def page474 : Pages := .branch page473 page138
private def page475 : Pages := .branch page471 page474
private def page476 : Pages := .branch page468 page475
private def page477 : Pages := .page #[0x21f022f0e8e0b70008604,0x2240165007801a10218004703d90bd407a30f00182112c00cc601080b,0x7702310b630cc601080d,0x20f021d13fa086b0b8e0002478032,0x23301a5022e022d022202210b8e06290e8e09291a290ff20ebc010c1b,0x21902341eac0ebc010c1c,0x19f02340b6f0ebc010c1d,0x232015302360219022401a51829213a1a2b1eac03d906290f6a018833,0x23302370b8e0f6a018835,0x1610228119d1301249f000266803a,0x28022816801301037e000247803a,0x2360219017d00440233022a1a2b1eac167f23a40b8e14370e10018c43,0x1a5023b06290e10018c44,0x8d008c023a016a022c008a07800780037e04e230312d000b9401143b,0x239023d249f0b9401143d,0xab3018021]
private def page478 : Pages := .branch page146 page477
private def page479 : Pages := .branch page478 page151
private def page480 : Pages := .page #[0xd02ae000008e4000c1d,0x2b0016d000d02af02ab027f08e30ab2000001ce11bf0e6e056c008c1b,0x29302b1138c056c008c1c,0x2ad028602a402a3028202810af208610e6e09671b1b0ee00fd6010c1b,0x2ac02b31e3e0fd6010c1c,0x2a202b30b7f0fd6010c1d,0x23f028902ab02930284016d0ab30c0411bf138c10590ab2081a000833,0x2b002b608e3081a000835,0x2a802a702b502ac028702861b0d1ed21b551e3e050d08611098018833,0x25702b8081a1098018834,0x2ad02b80af21098018835,0x28c029b02b70241028a0289135315de10fd12ce152f0c040af6008e23,0x2802bb16800af6008e24,0x23f02bb0ab30af6008e25,0x2bd002802ab0293028c016d15a9168011bf138c13530ab20b04000e33,0x2b002be08e30b04000e35]
private def page481 : Pages := .branch page157 page480
private def page482 : Pages := .branch page481 page162
private def page483 : Pages := .branch page479 page482
private def page484 : Pages := .page #[0x7026f0f000b96000204,0x9026f00000b96000205,0xd021c0009027001870230000002460000036a0b6f031e0b80008603,0x21f02720e8e0b80008604,0x3027200000b80008605,0x25e02410c4a12ce1f180002420022,0x244024102710007023f0259100512ce0b950f000ab302fc099400880b,0x25e02760c4a099400880c,0x25b023608151a2b11210004d58032,0x264016d13da0ab21e8c0002420032,0x264021d13da086b0b6e0002478032,0x27802640274021f021d021c112113da0b7f0e8e086b0246089a000c1b,0x16d027b0ab2089a000c1c,0xd027b0000089a000c1d,0x27d016d000d027c0278021f08990ab20000021811210e8e056c008c1b,0x264027e13da056c008c1c]
private def page485 : Pages := .branch page169 page484
private def page486 : Pages := .branch page485 page174
private def page487 : Pages := .page #[0x2bf02ce02ec024102bd02bc13e7156211b712ce15a90b8a0b6c008e23,0x2802f016800b6c008e24,0x23f02f00ab30b6c008e25,0x2f2002802df02c602bf02eb161f168011e9132c13e70a500b14000e33,0x2ce02f315620b14000e34,0x2e402f309390b14000e35,0x2c4003e17c9000017c90002c58042,0x3e02cb02e402f402f602c60000034c09390a4e17c9132c0622009033,0x2df02f711e90622009035,0x2cc02c902e402f402c702c609f30d4009390a4e1c93132c0b4c009233,0x3602f91e000b4c009234,0x2df02f911e90b4c009235,0x2f2002802fb003602f502c9161f16801d351e00144d0d40090c000e4b,0x2ce02fc1562090c000e4c,0x2fb003602f8003a02cc02cb1d351e00180b1e0009f3034c0a6a001243,0x2fd02fe0c560a6a001244]
private def page488 : Pages := .branch page180 page487
private def page489 : Pages := .branch page488 page185
private def page490 : Pages := .branch page486 page489
private def page491 : Pages := .branch page483 page490
private def page492 : Pages := .branch page476 page491
private def page493 : Pages := .branch page460 page492
private def data4 : Reader 11 := page493.read (by decide)
private def assumptions4 : List (Fact 11) := [(.bound 1 (.pos .y) 480),(.bound 3 (.pos .x) 480),(.bound 6 (.pos .x) 1369),(.bound 4 (.neg .y) (-1370))]
private theorem part4_0 : Segment initial assumptions4 data4 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part4_48 : Segment initial assumptions4 data4 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part4_96 : Segment initial assumptions4 data4 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part4_144 : Segment initial assumptions4 data4 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part4_192 : Segment initial assumptions4 data4 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part4_240 : Segment initial assumptions4 data4 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part4_288 : Segment initial assumptions4 data4 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part4_336 : Segment initial assumptions4 data4 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part4_384 : Segment initial assumptions4 data4 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part4_432 : Segment initial assumptions4 data4 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part4_480 : Segment initial assumptions4 data4 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part4_528 : Segment initial assumptions4 data4 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part4_576 : Segment initial assumptions4 data4 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part4_624 : Segment initial assumptions4 data4 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part4_672 : Segment initial assumptions4 data4 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part4_720 : Segment initial assumptions4 data4 720 768 := segment_of_test 720 48 (by decide +kernel)
private theorem part4_768 : Segment initial assumptions4 data4 768 803 := segment_of_test 768 35 (by decide +kernel)
private theorem leaf4 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .y) 480) (hl2 : Upper (p 3) (.pos .x) 480) (hl3 : Upper (p 6) (.pos .x) 1369) (hr4 : Upper (p 4) (.neg .y) (-1370)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions4) (read:=data4) (last:=802) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part4_0 part4_48) (append_segment part4_96 part4_144)) (append_segment (append_segment part4_192 part4_240) (append_segment part4_288 part4_336))) (append_segment (append_segment (append_segment part4_384 part4_432) (append_segment part4_480 part4_528)) (append_segment (append_segment part4_576 part4_624) (append_segment part4_672 (append_segment part4_720 part4_768))))) (by decide +kernel)
  unfold assumptions4
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> assumption
private def page494 : Pages := .page #[0x1e1001b1695000016950002ec8012,0x1e3001405a21e0023a20002420012,0x1b02000000169516950002668012,0x1f101df08291aef118d0004f48022,0x1ed01e60b3c14001f3c0002420022,0x1dc01e6086114000b9e0002630022,0x20301e601d4000701dc01db118d14000b750f00086102e6086c00880b,0x1ed02060b3c086c00880c,0x502060000086c00880d,0x1f1020501ff018101df01de08290b9e088f0f001aef0fd60f8401080b,0x20402091f3c0f8401080c,0x1fe02090b750f8401080d,0x2020201020b020401e10205169523a21af91f3c16950b9e0e94018423,0x1f1020c08290e94018425,0x1e700160200001401e401e31b7d1e0016951e00095d05a2096c008a13,0x1f5020e0ee8096c008a14]
private def page495 : Pages := .branch page0 page494
private def page496 : Pages := .branch page495 page7
private def page497 : Pages := .page #[0x196027f1e0008a600943c,0x277027f13af08a600943d,0x5025d00000eaa0eaa000263000a,0x25f01d4022c0b750949000247800a,0x5025f000301b301d401d30000022c0000038a0b75038a0b76000203,0x25d02840eaa0b76000204,0x265001b173b0000173b0002ec8012,0x267001404981e0022980002420012,0x1b02860000173b173b0002668012,0xd026f0009028501b401b300000278000003340b75038a0b8e008603,0xf02890f000b8e008604,0x3028900000b8e008605,0x275026308711b0b11bf0004f48022,0x271026a0a84135e1de20002420022,0x260026a08b5135e0aa80002630022,0x26002710005025f028c025d08b50a840000022c11bf0eaa05c400080b]
private def page498 : Pages := .branch page13 page497
private def page499 : Pages := .page #[0x17101410c9e141620b40002420022,0x30008,0x1740165007801810164004704530bd407a30f00174112c00d2c01080b,0x7701820b630d2c01080d,0x28010,0x18400400183018000410165167f23a4188f20b410db0bd40cd4018423,0x174018504530cd4018425,0x179017612ce0c9a1f680002420032,0x172016d0fb90ab31a6d0002668032,0x17201760fb90c9a031f0002630032,0x179016d12ce0ab3081a0002478032,0x17201790055000f016d004b0fb912ce0b630f000ab303c0096c000c1b,0x176018b0c9a096c000c1c,0x1570171017201790022017608410c9e0fb912ce0eff0c9a05b4000833,0x16d018d0ab305b4000835,0x16d0176018e0141017201710ab30c9a106714160fb90c9e0778008c23]
private def page500 : Pages := .branch page498 page499
private def page501 : Pages := .branch page496 page500
private def page502 : Pages := .page #[0x21a016d10190ab31acd0002668032,0x21a017901b4000f016d0217101912ce0b750f000ab302f0097c000c1b,0x22302410c40097c000c1c,0x16d0223022e023d021a02190ab30c40119913b410190b2007ec008c23,0x179024312ce07ec008c24,0x2330243088107ec008c25,0x236022f0240023f021d021c1aff1f0a1acd1f0e083904b5106c018833,0x23002460b7e106c018834,0x18a0246081a106c018835,0x2240025022e023d021f024414f31680119913b413590ae20af2008e23,0x233024908810af2008e25,0x2240025023e0016024a022114f316801be51e0013730ea807de008e2b,0x228024b162207de008e2c,0x24a0228024501790224022313731622106d12ce14f30c400a8c000e33,0x25024d16800a8c000e34,0x16d024d0ab30a8c000e35]
private def page503 : Pages := .branch page25 page502
private def page504 : Pages := .branch page503 page30
private def page505 : Pages := .page #[0x502be0000096c00880d,0x1b029c02c002a502b9029f00000382096b0a1017b712ea0686000423,0x2bd02c112030686000425,0x2a0001602c20014029d029c1cd51e0018891e000a1503820aae008a13,0x2ad02c30cb40aae008a14,0x1b02c300000aae008a15,0x2c502ad02c002a502a0029f0aad0cb4096b0a101cd512ea0b8a000a23,0x1602c61e000b8a000a24,0x2bd02c612030b8a000a25,0x2c002a502a6017902bd02af096b0a1011c112ce12030b0e0778000833,0x2c702c912760778000834,0x16d02c90ab30778000835,0x16d02ca02cb02c702a602a50ab30afe122b127611c10a100926008c23,0x17902cc12ce0926008c24,0x2c002cc096b0926008c25,0x2b0002502cb02c702ab02cd16251680122b1276140709a80b30008e23]
private def page506 : Pages := .branch page36 page505
private def page507 : Pages := .page #[0x1b501be115309f6000a25,0x172017901b4000f016d01aa0fb912ce0b750f000ab30324097c000c1b,0x17601c10c9a097c000c1c,0x16d017601b501bf017201900ab30c9a1153140a0fb90b560786008c23,0x17901c312ce0786008c24,0x1b801c308510786008c25,0x177002501b501bf019501c4149916801153140a12950b480ad2008e23,0x1b801c608510ad2008e25,0x1c7002801c5017901770176132316800fd712ce14990c9a09fa000e33,0x2501c8168009fa000e34,0x16d01c80ab309fa000e35,0x19a019601c70028019800251a071e001323168018471680051600143b,0x1ca01cb14ad051600143d,0x1cc017c01ca0025019a002819c31e0014ad16801a071680078c00943b,0x19601cd1e00078c00943c,0x1c701cd1323078c00943d]
private def page508 : Pages := .branch page506 page507
private def page509 : Pages := .branch page504 page508
private def page510 : Pages := .branch page501 page509
private def page511 : Pages := .page #[0x1f8002502130016021f01f514c716801ba31e0013590ee807ac008e2b,0x1fc0220165407ac008e2c,0x21f01fc021a017901f801f713591654101912ce14c70c6c0a40000e33,0x25022216800a40000e34,0x16d02220ab30a40000e35,0x1fd0196021f01fc01fa00251af31e00135916541a271680058400143b,0x224022514f3058400143d,0x226017c0224002501fd01fc1a771e0014f316801af3165407de00943b,0x19602271e0007de00943c,0x21f0227135907de00943d,0x20701d402d00b7508a5000247800a,0x20d001b16bd000016bd0002ec8012,0x20f0014057c1e00237c0002420012,0x1b022b000016bd16bd0002668012,0x21d020b08391af911990004f48022,0x21902120b2013ea1f0a0002420022]
private def page512 : Pages := .branch page49 page511
private def page513 : Pages := .branch page512 page54
private def page514 : Pages := .page #[0x28c029e11bf0b16000a25,0x179027b12ce0b821e500002420032,0x272016d10ff0ab31bb30002668032,0x272027b10ff0b82057d0002630032,0x16d027b028c029f027202710ab30b8211bf12ea10ff0a8408be008c23,0x17902a412ce08be008c24,0x29302a4090308be008c25,0x296028d02a202a1027502a31b3b1de21bb31e500871057d10ac018833,0x28e02a70aa810ac018834,0x18a02a7081a10ac018835,0x27c0025028c029f027702a515b1168011bf12ea13af0a100b04008e23,0x29302aa09030b04008e25,0x27c002502a0001602ab027915b116801cd51e0014070d9808a6008e2b,0x28002ac155a08a6008e2c,0x2ab028002a60179027c027b1407155a11c112ce15b10b820b72000e33,0x2502ae16800b72000e34]
private def page515 : Pages := .branch page60 page514
private def page516 : Pages := .page #[0x18e01410066000701570046106714160b630f00084103c0084200880b,0x19001a00b56084200880c,0x193016500780181019f004707670bd407a30f0018a912c00f2801080b,0x19e01a21f6c0f2801080c,0x7701a20b630f2801080d,0x184004001a4019e01860165167f23a41a8b1f6c11270bd40e4e018423,0x19301a507670e4e018425,0x1c00190157019001420141095b0f0008410b5618e9141609ea000a23,0x18e01a7106709ea000a25,0x1720179019d000f016d018c0fb912ce0b6f0f000ab3032e0976000c1b,0x17601a90c9a0976000c1c,0x1a4019e01880187019301921a8b1f6c1a6d1f68076703ad1034018833,0x16501ab0bd41034018834,0x18a01ab081a1034018835,0x1a1006603140b63084f000247800a,0x501a10003019c0066006500000314000003900b63039c0b74000203]
private def page517 : Pages := .branch page515 page516
private def page518 : Pages := .branch page513 page517
private def page519 : Pages := .page #[0x5025e000008b600880d,0x248025b025501810236023508510b3208d70f001aff0f800f9601080b,0x25a02611e960f9601080c,0x1fe02610b750f9601080d,0x25802570263025a0238025b16e7231c1b0b1e9616e70b320eea018423,0x248026408510eea018425,0x23e001602560014023b023a1be51e0016e71e00098b051c09ac008a13,0x24c02660e4409ac008a14,0x1b0266000009ac008a15,0x268024c02600244023e023d09ab0e4408b50ae21be513b40aa2000a23,0x1602691e000aa2000a24,0x259026911a90aa2000a25,0x179024e12ce0bf41ec20002420032,0x245016d106d0ab31b210002668032,0x245017901b4000f016d0242106d12ce0b750f000ab302c4097c000c1b,0x24e026e0bf4097c000c1c]
private def page520 : Pages := .branch page72 page519
private def page521 : Pages := .page #[0x150002500220141014e0029119d16800eff1416119b0d24095c008e23,0x15701600841095c008e25,0x8d008c015f015e0152008a0780078004e204e42ec52d000b9201143b,0x15d016223390b9201143d,0x157002208410eff17410002668022,0x1570141084114160bd40002630022,0x164015301580143015c015b1741213a1741213a01df01dd0db6018833,0x16501660bd40db6018834,0x15901660bd40db6018835,0x1610150119d119d233b000266803a,0x1610025119d168004e2000263003a,0x8d008c015f016a0163008a0780078004e204e22ecb2d000b9401143b,0x169016b233b0b9401143d,0xab3008031,0x2d016d0eff0ab319b30002668032,0x137016d14160ab309620002478032]
private def page522 : Pages := .branch page520 page521
private def page523 : Pages := .page #[0x1d6004001df01d801bd01d9168323a41aef1f5216830bb80e7c018423,0x1ad01e008190e7c018425,0x1c0001601d50014001c001a1b491e0016831e00095b05a4095e008a13,0x1901e20f00095e008a14,0x1b01e20000095e008a15,0x1e4001901dc01c401c001bf095d0f0008610b481b49140a0a00000a23,0x1601e51e000a00000a24,0x1d701e5117d0a00000a25,0x17901c912ce0c861f540002420032,0x1c5016d0fd70ab31a8b0002668032,0x1c5017901b4000f016d01c20fd712ce0b750f000ab3031e097c000c1b,0x1c901ea0c86097c000c1c,0x16d01c901d701e601c501c40ab30c86117d14000fd70b480792008c23,0x17901ec12ce0792008c24,0x1dc01ec08610792008c25,0x1df01d801e901e801ad01ac1aef1f521a8b1f540819045f1044018833]
private def page524 : Pages := .branch page83 page523
private def page525 : Pages := .branch page522 page524
private def page526 : Pages := .branch page518 page525
private def page527 : Pages := .branch page510 page526
private def page528 : Pages := .page #[0x1b020e0000096c008a15,0x21001f5020801ed01e701e6096b0ee8086b0b3c1b7d14000a16000a23,0x1602111e000a16000a24,0x2030211118d0a16000a25,0x17901f712ce0c6c1f3a0002420032,0x1ee016d0ff30ab31aa70002668032,0x1ee017901b4000f016d01eb0ff312ce0b750f000ab3030a097c000c1b,0x1f702160c6c097c000c1c,0x16d01f70203021201ee01ed0ab30c6c118d13ea0ff30b3c07ae008c23,0x179021812ce07ae008c24,0x2080218086b07ae008c25,0x20b02040215021401f101f01af91f3c1aa71f3a0829048b1054018833,0x205021b0b9e1054018834,0x18a021b081a1054018835,0x1f800250203021201f3021914c71680118d13ea13470b200aee008e23,0x208021e086b0aee008e25]
private def page529 : Pages := .branch page97 page528
private def page530 : Pages := .branch page529 page104
private def page531 : Pages := .page #[0x26a028f135e05c400080c,0x28c026a01d402900260025f11bf135e0b750d9a08b5022c090400880b,0x27102910a84090400880c,0x502910000090400880d,0x275028e028302820263026208710aa809490eaa1b0b0f000fc601080b,0x28d02941de20fc601080c,0x1fe02940b750fc601080d,0x1b0267029302710286026a0000049809030a84173b135e05c4000423,0x28c029711bf05c4000425,0x28802870296028d0265028e173b22981b3b1de2173b0aa80f46018423,0x275029908710f46018425,0x26b001602980014026802671c4b1e0017831e0009ab04980a16008a13,0x279029b0d980a16008a14,0x1b029b00000a16008a15,0x29d027902930271026b026a0a150d9809030a841c4b135e0b16000a23,0x16029e1e000b16000a24]
private def page532 : Pages := .branch page110 page531
private def page533 : Pages := .page #[0x179018f12ce0778008c24,0x18301800188018701740189188f20b41a6d1f680453031f0f82018833,0x16501910bd40f82018834,0x18a0191081a0f82018835,0x1770025018e0141016101901499168010671416119d0b560a54008e23,0x157019408410a54008e25,0x10050,0x17f019601950028017d0025190f1e0012951680167f168003ae00143b,0x1770197149903ae00143d,0x198017c01770025017f002818471e0014991680190f1680077200943b,0x19501991295077200943d,0xd018c00090065005500540000032e0000039c0b63039c0b70008603,0xf019b0f000b70008604,0x3019b00000b70008605,0x19001410b5614161f6c0002420022,0x157018e0841106718a90002668022]
private def page534 : Pages := .branch page532 page533
private def page535 : Pages := .branch page530 page534
private def page536 : Pages := .page #[0x2290196024a0228022600251b371e00137316221a77168005b400143b,0x24f0250153f05b400143d,0x251017c024f0025022902281af31e00153f16801b371622083400943b,0x19602521e00083400943c,0x24a02521373083400943d,0x23201d4029e0b7508d7000247800a,0x238001b16e7000016e70002ec8012,0x23a0014051c1e00231c0002420012,0x1b0256000016e716e70002668012,0x248023608511aff11a90004f48022,0x244023d0ae213b41e960002420022,0x233023d088113b40b320002630022,0x2330244000502320259000708810ae20000029e11a90f00050a00080b,0x23d025c13b4050a00080c,0x259023d01d4025d0233023211a913b40b750eaa0881029e08b600880b,0x244025e0ae208b600880c]
private def page537 : Pages := .branch page122 page536
private def page538 : Pages := .branch page537 page127
private def page539 : Pages := .page #[0x2c002cf096b0b30008e25,0x2d002b402ce017902b002ca149b14f0129112ce16250afe0bc2000e33,0x2502d116800bc2000e34,0x16d02d10ab30bc2000e35,0x2d30025016d02d202d00179167516800ab30abe149b12ce0226008e33,0x2b402d414f00226008e34,0x2ce02d412910226008e35,0x2d602b402b5019602d3017c14b714f01d171e0016751e000798000e53,0x2502d716800798000e54,0x2b202d71ccf0798000e55,0x2d900252467168000003e]
private def page540 : Pages := .branch page133 page539
private def page541 : Pages := .page #[0x501b100000b730b73000266800a,0x1b701b103040b73086f000247800a,0x501b7000301b301b101b0000003040000038a0b73038c0b76000203,0x701d20f000b76000204,0x901d200000b76000205,0x1bd001b1683000016830002ec8012,0x1b01d50000168316830002668012,0x1ad01bb08191adf117d0004f48022,0x1c401bf0b48140a1f520002420022,0x1b801bf0851140a0bb80002630022,0x1d701bf01d4000701b801b7117d140a0b750f0008510304086200880b,0x1c401da0b48086200880c,0x501da0000086200880d,0x1ad01d901d1018101bb01ba08190bb8086f0f001adf0ff00f7c01080b,0x1d801dd1f520f7c01080c,0x1d001dd0b730f7c01080d]
private def page542 : Pages := .branch page540 page541
private def page543 : Pages := .branch page538 page542
private def page544 : Pages := .branch page535 page543
private def page545 : Pages := .page #[0x2080212086b13ea0b7e0002630022,0x22e021201d4000702080207119913ea0b750f00086b02d0088200880b,0x21902310b20088200880c,0x502310000088200880d,0x21d0230022a0181020b020a08390b7e08a50f001af90fb80f8a01080b,0x22f02341f0a0f8a01080c,0x1fe02340b750f8a01080d,0x22d022c0236022f020d023016bd237c1aff1f0a16bd0b7e0eae018423,0x21d023708390eae018425,0x2130016022b00140210020f1ba31e0016bd1e00096b057c098c008a13,0x22102390ea8098c008a14,0x1b02390000098c008a15,0x23b02210233021902130212098b0ea808810b201ba313ea0a4c000a23,0x16023c1e000a4c000a24,0x22e023c11990a4c000a25,0x179022312ce0c401f0e0002420032]
private def page546 : Pages := .branch page146 page545
private def page547 : Pages := .branch page546 page151
private def page548 : Pages := .page #[0x16d02ae0ab30b72000e35,0x281019602ab0280027e00251c551e001407155a1bcf168006aa00143b,0x2b002b1162506aa00143d,0x2b2017c02b00025028102801ccf1e00162516801c55155a091000943b,0x19602b31e00091000943c,0x2ab02b31407091000943d,0x502920003028a01d4028500000180000003720b7503340b7e000203,0x29002b60d9a0b7e000204,0x902b600000b7e000205,0x29a001b17b7000017b70002ec8012,0x2a9029608911b3b11e70004f48022,0x29302a50005029202ba029009030a100000018011e70d9a068600080b,0x29f02bb12ea068600080c,0x2b802bb0b7d068600080d,0x2bd029f02b802bc02930292120312ea0b7d0c6409030180096c00880b,0x2a502be0a10096c00880c]
private def page549 : Pages := .branch page157 page548
private def page550 : Pages := .page #[0x701af0f000b74000204,0x901af00000b74000205,0xd01aa000901b0019d019c000003240000038c0b6f03900b76008603,0xf01b20f000b76008604,0x301b200000b76008605,0x1ad01a408191a8b11530004f48022,0x1b5014101b10007015701a1115314160b730f0008410314085200880b,0x19001b60b56085200880c,0x501b60000085200880d,0x1ad016501ae018101a401a308190bd4084f0f001a8b10440f7c01080b,0x19e01b91f6c0f7c01080c,0x7701b90b630f7c01080d,0x184004001bb019e01a60165167f23a41adf1f6c15b50bd40e6a018423,0x1ad01bc08190e6a018425,0x1c001901b8019001a80141095b0f0008510b561a51141609f6000a23,0x1601be1e0009f6000a24]
private def page551 : Pages := .branch page549 page550
private def page552 : Pages := .branch page547 page551
private def page553 : Pages := .page #[0x16d024e0259026a024502440ab30bf411a9135e106d0ae2084a008c23,0x179027012ce084a008c24,0x260027008b5084a008c25,0x263025a026d026c024802471b0b1e961b211ec2085104ed108c018833,0x25b02730b32108c018834,0x18a0273081a108c018835,0x24f00250259026a024a0271153f168011a9135e13730a840afa008e23,0x260027608b50afa008e25,0x24f0025026b00160277024c153f16801c4b1e0013af0e440834008e2b,0x253027815cc0834008e2c,0x277025302720179024f024e13af15cc10ff12ce153f0bf40afe000e33,0x25027a16800afe000e34,0x16d027a0ab30afe000e35,0x254019602770253025100251ba71e0013af15cc1af31680061e00143b,0x27c027d15b1061e00143d,0x27e017c027c0025025402531bcf1e0015b116801ba715cc08a600943b]
private def page554 : Pages := .branch page169 page553
private def page555 : Pages := .page #[0x16d002f00220141002d00290ab30d240eff14160eff0d240778008c23,0x137017014160778008c24,0x157017008410778008c25,0x1640153016e0143016801671741213a19b3213a01e101e10db6018833,0x16f017309620db6018835,0x1610028017201370150002f119d16800fb91416119d0d2409e6000e33,0x250175168009e6000e34,0x16d01750ab309e6000e35,0x3f0033016d017601380137095b0f000ab30c9a18e914160b32009233,0x3601781e000b32009234,0x17201780fb90b32009235,0x18050,0x50,0x8050,0x17d017c01770025017b0028167f1e0014991680167f1680077200943b,0x161017e119d077200943d]
private def page556 : Pages := .branch page554 page555
private def page557 : Pages := .page #[0x1d901ef0bb81044018834,0x18a01ef081a1044018835,0x1ca002501d701e601c701ed14ad1680117d140013230b3c0ae6008e23,0x1dc01f208610ae6008e25,0x1ca002501e7001601f3001914ad16801b7d1e0013470f00078c008e2b,0x1ce01f41674078c008e2c,0x1f301ce01ee017901ca01c9134716740ff312ce14ad0c860a14000e33,0x2501f616800a14000e34,0x16d01f60ab30a14000e35,0x1cf019601f301ce01cc00251aaf1e001347167419c31680056000143b,0x1f801f914c7056000143d,0x1fa017c01f8002501cf01ce1a271e0014c716801aaf167407ac00943b,0x19601fb1e0007ac00943c,0x1f301fb134707ac00943d,0x501d400000b750b75000266800a,0x1db01d402e60b75088f000247800a]
private def page558 : Pages := .branch page180 page557
private def page559 : Pages := .branch page556 page558
private def page560 : Pages := .branch page552 page559
private def page561 : Pages := .branch page544 page560
private def page562 : Pages := .branch page527 page561
private def data5 : Reader 11 := page562.read (by decide)
private def assumptions5 : List (Fact 11) := [(.bound 1 (.pos .y) 480),(.bound 3 (.pos .x) 480),(.bound 6 (.neg .x) (-1370))]
private theorem part5_0 : Segment initial assumptions5 data5 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part5_48 : Segment initial assumptions5 data5 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part5_96 : Segment initial assumptions5 data5 96 144 := segment_of_test 96 48 (by decide +kernel)
private theorem part5_144 : Segment initial assumptions5 data5 144 192 := segment_of_test 144 48 (by decide +kernel)
private theorem part5_192 : Segment initial assumptions5 data5 192 240 := segment_of_test 192 48 (by decide +kernel)
private theorem part5_240 : Segment initial assumptions5 data5 240 288 := segment_of_test 240 48 (by decide +kernel)
private theorem part5_288 : Segment initial assumptions5 data5 288 336 := segment_of_test 288 48 (by decide +kernel)
private theorem part5_336 : Segment initial assumptions5 data5 336 384 := segment_of_test 336 48 (by decide +kernel)
private theorem part5_384 : Segment initial assumptions5 data5 384 432 := segment_of_test 384 48 (by decide +kernel)
private theorem part5_432 : Segment initial assumptions5 data5 432 480 := segment_of_test 432 48 (by decide +kernel)
private theorem part5_480 : Segment initial assumptions5 data5 480 528 := segment_of_test 480 48 (by decide +kernel)
private theorem part5_528 : Segment initial assumptions5 data5 528 576 := segment_of_test 528 48 (by decide +kernel)
private theorem part5_576 : Segment initial assumptions5 data5 576 624 := segment_of_test 576 48 (by decide +kernel)
private theorem part5_624 : Segment initial assumptions5 data5 624 672 := segment_of_test 624 48 (by decide +kernel)
private theorem part5_672 : Segment initial assumptions5 data5 672 720 := segment_of_test 672 48 (by decide +kernel)
private theorem part5_720 : Segment initial assumptions5 data5 720 731 := segment_of_test 720 11 (by decide +kernel)
private theorem leaf5 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .y) 480) (hl2 : Upper (p 3) (.pos .x) 480) (hr3 : Upper (p 6) (.neg .x) (-1370)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions5) (read:=data5) (last:=730) hs hd ?_ (append_segment (append_segment (append_segment (append_segment part5_0 part5_48) (append_segment part5_96 part5_144)) (append_segment (append_segment part5_192 part5_240) (append_segment part5_288 part5_336))) (append_segment (append_segment (append_segment part5_384 part5_432) (append_segment part5_480 part5_528)) (append_segment (append_segment part5_576 part5_624) (append_segment part5_672 part5_720)))) (by decide +kernel)
  unfold assumptions5
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl <;> assumption
private def page563 : Pages := .page #[0x1a001405a41e0023a40002420012,0x1a001505a4167f10db0002478012,0x2900220d240eff01db0002478022,0x2d002f0eff0d2401db0002630032,0x3a003d1e0005a423a40002420042,0x3b003d167f05a410db0002630042,0x3c0010009,0x46000703c00f0012c0000242000a,0x5004600030010000a0008000003c0000005a4095b05a40a96000203,0x700480f000a96000204,0x9004800000a96000205,0x3c1008019,0x2d00370011000f0030000c0eff14a4095b0f00077f07800410000c1b,0x4b004c03c10410000c1d,0x4d002f004b000c002d000f07d10d2403c107800eff0f000778008c1b,0x37004e14a40778008c1c]
private def page564 : Pages := .branch page0 page563
private def page565 : Pages := .page #[0x25005f16800b2c000e34,0x5b005f086f0b2c000e35,0x3f0033005b006000560055095b0f00086f0b541a6d14660a0a009233,0x3600621e000a0a009234,0x5e006212210a0a009235,0x5004600030058004a0049000003c0000003d00a95046a0b60000203,0x700650f000b60000204,0x9006500000b60000205,0x4b005a000900660011005803c10740000003a0095b03d0098e008603,0x5d00680ba0098e008604,0x300680000098e008605,0x5e0063006a005d005b005a122113f6098d0ba0086f074005f6000c1b,0x60006b0b5405f6000c1c,0x4b006b03c105f6000c1d,0x6d0060004b006c005e005d09b70b5403c1055e12210ba0094c008c1b,0x63006e13f6094c008c1c]
private def page566 : Pages := .branch page49 page565
private def page567 : Pages := .branch page564 page566
private def page568 : Pages := .page #[0x11004e095b0778008c1d,0x2a0028005000370031002f10db168010d314a410db0d240a92000e33,0x25005116800a92000e34,0x4d005107d10a92000e35,0x3f0033004d005200380037095b0f0007d10bee185b14a4099a009233,0x3600541e00099a009234,0x50005410d3099a009235,0x4b000c000900490011001003c107800000046a095b05a4095c008603,0x4f00570d2c095c008604,0x5000550011004f004d000c10d31466095b0d2c07d1078004ae000c1b,0x5200590bee04ae000c1c,0x4b005903c104ae000c1d,0x5b0052004b005a0050004f086f0bee03c1074010d30d2c08c6008c1b,0x55005c146608c6008c1c,0x11005c095b08c6008c1d,0x2a0028005e00550053005210db16801221146612630bee0b2c000e33]
private def page569 : Pages := .branch page97 page568
private def page570 : Pages := .page #[0x6a006e098d094c008c1d,0x500460003006900670066000003c0000002120b5f03a00b64000203,0x700710f000b64000204,0x9007100000b64000205,0x30069006a006f0009006c00000212098d0aaa0000055e057c00001b,0x720074039c057c00001c,0x4b007403c1057c00001d,0x760072093d039c000006]
private def page571 : Pages := .branch page146 page570
private def page572 : Pages := .branch page569 page571
private def page573 : Pages := .branch page567 page572
private def data6 : Reader 11 := page573.read (by decide)
private def assumptions6 : List (Fact 11) := [(.bound 1 (.pos .y) 480),(.bound 3 (.neg .x) (-481))]
private theorem part6_0 : Segment initial assumptions6 data6 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part6_48 : Segment initial assumptions6 data6 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part6_96 : Segment initial assumptions6 data6 96 120 := segment_of_test 96 24 (by decide +kernel)
private theorem leaf6 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hl1 : Upper (p 1) (.pos .y) 480) (hr2 : Upper (p 3) (.neg .x) (-481)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions6) (read:=data6) (last:=119) hs hd ?_ (append_segment part6_0 (append_segment part6_48 part6_96)) (by decide +kernel)
  unfold assumptions6
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl <;> assumption
private def page574 : Pages := .page #[0x1a001405a41e0023a40002420012,0x1a001505a4167f10db0002478012,0x2900220d240eff01db0002478022,0x2d002f0eff0d2401db0002630032,0x3a003d1e0005a423a40002420042,0x3b003d167f05a410db0002630042,0x3c1018009,0x1f00290046000400220007077f0d2403c107800eff0f00077800080b,0x21004714a4077800080c,0xa0047095b077800080d,0x490021000a0048001f000410d314a4095b0d2c077f0780041000880b,0x46004a03c1041000880d,0x1c0019004b002900230021095b0f0007d10d24185b14a4099a000a23,0x16004c1e00099a000a24,0x49004c10d3099a000a25,0x3100250049004d002a002910db168010d3146610db0d240a92008e23]
private def page575 : Pages := .branch page0 page574
private def page576 : Pages := .page #[0x46005800030010000a005303c10740000005a4095b03d0098e000203,0x5500600ba0098e000204,0x900600000098e000205,0x6200550009006100460010098d0ba00000021203c105a402f2008203,0x580063074002f2008204,0x59005e0046005800560055086f0b5403c1074012210ba0094c00080b,0x5b006513f6094c00080c,0x620065098d094c00080d,0x67005b006200660059005812d913f6098d0aaa086f074005f600880b,0x5e00680b5405f600880c,0x46006803c105f600880d,0x3006400460069000900660000044e03c1055e00000aaa0aba00000b,0x61006b02120aba00000c,0x62006b098d0aba00000d,0x6d006114470212000006]
private def page577 : Pages := .branch page49 page576
private def page578 : Pages := .branch page575 page577
private def page579 : Pages := .page #[0x28004f16800a92008e24,0x4b004f07d10a92008e25,0x46000400030010000a000803c10780000005a4095b05a4095c000203,0x4800520d2c095c000204,0x4b0050004600040049004807d10bee03c1078010d30d2c08c600080b,0x4d0054146608c600080c,0xa0054095b08c600080d,0x56004d000a0055004b000412211466095b0ba007d1078004ae00880b,0x5000570bee04ae00880c,0x46005703c104ae00880d,0x1c001900590050004e004d095b0f00086f0bee1a6d14660a0a000a23,0x16005a1e000a0a000a24,0x56005a12210a0a000a25,0x3100250056005b0051005010db1680122113f612630bee0b2c008e23,0x28005d16800b2c008e24,0x59005d086f0b2c008e25]
private def page580 : Pages := .branch page97 page579
private def page581 : Pages := .branch page580 page146
private def page582 : Pages := .branch page578 page581
private def data7 : Reader 11 := page582.read (by decide)
private def assumptions7 : List (Fact 11) := [(.bound 1 (.neg .y) (-481))]
private theorem part7_0 : Segment initial assumptions7 data7 0 48 := segment_of_test 0 48 (by decide +kernel)
private theorem part7_48 : Segment initial assumptions7 data7 48 96 := segment_of_test 48 48 (by decide +kernel)
private theorem part7_96 : Segment initial assumptions7 data7 96 111 := segment_of_test 96 15 (by decide +kernel)
private theorem leaf7 (p : Fin 11 → Point) (hs : fits initial p) (hd : mutuallySeparated 1536 p) (hr1 : Upper (p 1) (.neg .y) (-481)) : False := by
  apply segments_sound (s:=initial) (extra:=assumptions7) (read:=data7) (last:=110) hs hd ?_ (append_segment part7_0 (append_segment part7_48 part7_96)) (by decide +kernel)
  unfold assumptions7
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl <;> assumption
theorem impossible : ¬ ∃ p : Fin 11 → Point, fits initial p ∧ mutuallySeparated 1536 p := by
  rintro ⟨p,hs,hd⟩
  rcases alternatives (p 1) .y 480 with hl1 | hr1
  · rcases alternatives (p 3) .x 480 with hl2 | hr2
    · rcases alternatives (p 6) .x 1369 with hl3 | hr3
      · rcases alternatives (p 4) .y 1369 with hl4 | hr4
        · rcases alternatives (p 7) .x 2711 with hl5 | hr5
          · exact leaf1 p hs hd hl1 hl2 hl3 hl4 hl5
          · rcases alternatives (p 7) .y 2719 with hl6 | hr6
            · exact leaf2 p hs hd hl1 hl2 hl3 hl4 hr5 hl6
            · exact leaf3 p hs hd hl1 hl2 hl3 hl4 hr5 hr6
        · exact leaf4 p hs hd hl1 hl2 hl3 hr4
      · exact leaf5 p hs hd hl1 hl2 hr3
    · exact leaf6 p hs hd hl1 hr2
  · exact leaf7 p hs hd hr1
end CirclePackingQuarter.C000000000B060D0B

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids31933 : Vector (Fin 16) 11 := ⟨#[0,2,3,4,5,7,10,11,12,13,14],rfl⟩
theorem no31933 (b : BitVec 16) (h : Realizes b) : (b &&& 31933) ≠ 31933 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨false,false,false,0,0⟩ ids31933
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids56263 : Vector (Fin 16) 11 := ⟨#[12,14,15,8,9,11,6,7,0,1,2],rfl⟩
theorem no56263 (b : BitVec 16) (h : Realizes b) : (b &&& 56263) ≠ 56263 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨false,false,true,0,3⟩ ids56263
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids58331 : Vector (Fin 16) 11 := ⟨#[3,1,0,7,6,4,9,8,15,14,13],rfl⟩
theorem no58331 (b : BitVec 16) (h : Realizes b) : (b &&& 58331) ≠ 58331 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨false,true,false,3,0⟩ ids58331
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids48446 : Vector (Fin 16) 11 := ⟨#[15,13,12,11,10,8,5,4,3,2,1],rfl⟩
theorem no48446 (b : BitVec 16) (h : Realizes b) : (b &&& 48446) ≠ 48446 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨false,true,true,3,3⟩ ids48446
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids32171 : Vector (Fin 16) 11 := ⟨#[0,8,12,1,5,13,10,14,3,7,11],rfl⟩
theorem no32171 (b : BitVec 16) (h : Realizes b) : (b &&& 32171) ≠ 32171 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨true,false,false,0,0⟩ ids32171
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids47831 : Vector (Fin 16) 11 := ⟨#[12,4,0,13,9,1,6,2,15,11,7],rfl⟩
theorem no47831 (b : BitVec 16) (h : Realizes b) : (b &&& 47831) ≠ 47831 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨true,false,true,0,3⟩ ids47831
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids60253 : Vector (Fin 16) 11 := ⟨#[3,11,15,2,6,14,9,13,0,4,8],rfl⟩
theorem no60253 (b : BitVec 16) (h : Realizes b) : (b &&& 60253) ≠ 60253 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨true,true,false,3,0⟩ ids60253
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
private def ids54718 : Vector (Fin 16) 11 := ⟨#[15,7,3,14,10,2,5,1,12,8,4],rfl⟩
theorem no54718 (b : BitVec 16) (h : Realizes b) : (b &&& 54718) ≠ 54718 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070C0B0D.initial)
    ⟨true,true,true,3,3⟩ ids54718
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070C0B0D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids32173 : Vector (Fin 16) 11 := ⟨#[0,2,3,5,7,8,10,11,12,13,14],rfl⟩
theorem no32173 (b : BitVec 16) (h : Realizes b) : (b &&& 32173) ≠ 32173 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070D0A0D.initial)
    ⟨false,false,false,0,0⟩ ids32173
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070D0A0D.impossible h
private def ids56023 : Vector (Fin 16) 11 := ⟨#[12,14,15,9,11,4,6,7,0,1,2],rfl⟩
theorem no56023 (b : BitVec 16) (h : Realizes b) : (b &&& 56023) ≠ 56023 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070D0A0D.initial)
    ⟨false,false,true,0,3⟩ ids56023
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070D0A0D.impossible h
private def ids60251 : Vector (Fin 16) 11 := ⟨#[3,1,0,6,4,11,9,8,15,14,13],rfl⟩
theorem no60251 (b : BitVec 16) (h : Realizes b) : (b &&& 60251) ≠ 60251 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070D0A0D.initial)
    ⟨false,true,false,3,0⟩ ids60251
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070D0A0D.impossible h
private def ids46526 : Vector (Fin 16) 11 := ⟨#[15,13,12,10,8,7,5,4,3,2,1],rfl⟩
theorem no46526 (b : BitVec 16) (h : Realizes b) : (b &&& 46526) ≠ 46526 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C00000000070D0A0D.initial)
    ⟨false,true,true,3,3⟩ ids46526
    (by decide) (by decide) (by decide) CirclePackingQuarter.C00000000070D0A0D.impossible h
end CirclePackingQuarterSmall

open CirclePackingQuarterTransport
set_option maxHeartbeats 2000000
namespace CirclePackingQuarterSmall
private def ids46811 : Vector (Fin 16) 11 := ⟨#[0,1,3,4,6,7,9,10,12,13,15],rfl⟩
theorem no46811 (b : BitVec 16) (h : Realizes b) : (b &&& 46811) ≠ 46811 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B060D0B.initial)
    ⟨false,false,false,0,0⟩ ids46811
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B060D0B.impossible h
private def ids48491 : Vector (Fin 16) 11 := ⟨#[12,13,15,8,10,11,5,6,0,1,3],rfl⟩
theorem no48491 (b : BitVec 16) (h : Realizes b) : (b &&& 48491) ≠ 48491 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B060D0B.initial)
    ⟨false,false,true,0,3⟩ ids48491
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B060D0B.impossible h
private def ids54973 : Vector (Fin 16) 11 := ⟨#[3,2,0,7,5,4,10,9,15,14,12],rfl⟩
theorem no54973 (b : BitVec 16) (h : Realizes b) : (b &&& 54973) ≠ 54973 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B060D0B.initial)
    ⟨false,true,false,3,0⟩ ids54973
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B060D0B.impossible h
private def ids56173 : Vector (Fin 16) 11 := ⟨#[15,14,12,11,9,8,6,5,3,2,0],rfl⟩
theorem no56173 (b : BitVec 16) (h : Realizes b) : (b &&& 56173) ≠ 56173 := by
  exact forbids_transformed (initial := CirclePackingQuarter.C000000000B060D0B.initial)
    ⟨false,true,true,3,3⟩ ids56173
    (by decide) (by decide) (by decide) CirclePackingQuarter.C000000000B060D0B.impossible h
end CirclePackingQuarterSmall

theorem solution (b : BitVec 16) (h : ∃ q : Fin 16 → ℤ × ℤ,
    (∀ i, b.getLsbD i.val = true →
      let t : ℤ × ℤ := (i.val % 4, i.val / 4)
      960*t.1 ≤ (q i).1 ∧ (q i).1 ≤ 960*(t.1+1) ∧
      960*t.2 ≤ (q i).2 ∧ (q i).2 ≤ 960*(t.2+1)) ∧
    ∀ i j, b.getLsbD i.val = true → b.getLsbD j.val = true → i ≠ j →
      (1536 : ℤ)^2 < (|(q i).1-(q j).1|+1)^2 + (|(q i).2-(q j).2|+1)^2) :
    (((((((b &&& 23515) ≠ 23515) ∧ (((b &&& 31327) ≠ 31327) ∧ ((b &&& 31933) ≠ 31933))) ∧ ((((b &&& 32171) ≠ 32171) ∧ ((b &&& 32173) ≠ 32173)) ∧ (((b &&& 44477) ≠ 44477) ∧ ((b &&& 46526) ≠ 46526)))) ∧ ((((b &&& 46557) ≠ 46557) ∧ (((b &&& 46811) ≠ 46811) ∧ ((b &&& 46991) ≠ 46991))) ∧ ((((b &&& 47549) ≠ 47549) ∧ ((b &&& 47711) ≠ 47711)) ∧ (((b &&& 47831) ≠ 47831) ∧ ((b &&& 47951) ≠ 47951))))) ∧ (((((b &&& 48045) ≠ 48045) ∧ (((b &&& 48075) ≠ 48075) ∧ ((b &&& 48315) ≠ 48315))) ∧ ((((b &&& 48317) ≠ 48317) ∧ ((b &&& 48445) ≠ 48445)) ∧ (((b &&& 48446) ≠ 48446) ∧ ((b &&& 48491) ≠ 48491)))) ∧ ((((b &&& 48541) ≠ 48541) ∧ (((b &&& 48565) ≠ 48565) ∧ ((b &&& 54235) ≠ 54235))) ∧ ((((b &&& 54237) ≠ 54237) ∧ ((b &&& 54703) ≠ 54703)) ∧ (((b &&& 54718) ≠ 54718) ∧ ((b &&& 54973) ≠ 54973)))))) ∧ ((((((b &&& 55771) ≠ 55771) ∧ (((b &&& 55995) ≠ 55995) ∧ ((b &&& 56023) ≠ 56023))) ∧ ((((b &&& 56173) ≠ 56173) ∧ ((b &&& 56219) ≠ 56219)) ∧ (((b &&& 56263) ≠ 56263) ∧ ((b &&& 56267) ≠ 56267)))) ∧ ((((b &&& 56282) ≠ 56282) ∧ (((b &&& 56623) ≠ 56623) ∧ ((b &&& 56637) ≠ 56637))) ∧ ((((b &&& 56667) ≠ 56667) ∧ ((b &&& 56863) ≠ 56863)) ∧ (((b &&& 58331) ≠ 58331) ∧ ((b &&& 58799) ≠ 58799))))) ∧ (((((b &&& 60251) ≠ 60251) ∧ (((b &&& 60253) ≠ 60253) ∧ ((b &&& 61871) ≠ 61871))) ∧ ((((b &&& 61933) ≠ 61933) ∧ ((b &&& 62173) ≠ 62173)) ∧ (((b &&& 62651) ≠ 62651) ∧ ((b &&& 62863) ≠ 62863)))) ∧ ((((b &&& 62887) ≠ 62887) ∧ (((b &&& 62891) ≠ 62891) ∧ ((b &&& 63583) ≠ 63583))) ∧ ((((b &&& 63611) ≠ 63611) ∧ ((b &&& 64031) ≠ 64031)) ∧ (((b &&& 64093) ≠ 64093) ∧ ((b &&& 64094) ≠ 64094))))))) := by
  obtain ⟨⟨⟨⟨⟨h23515,h31327⟩,⟨h44477,⟨h46557,h46991⟩⟩⟩,⟨⟨h47549,h47711⟩,⟨h47951,⟨h48045,h48075⟩⟩⟩⟩,⟨⟨⟨h48315,h48317⟩,⟨h48445,⟨h48541,h48565⟩⟩⟩,⟨⟨h54235,h54237⟩,⟨h54703,⟨h55771,h55995⟩⟩⟩⟩⟩,⟨⟨⟨⟨h56219,h56267⟩,⟨h56282,⟨h56623,h56637⟩⟩⟩,⟨⟨h56667,h56863⟩,⟨h58799,⟨h61871,h61933⟩⟩⟩⟩,⟨⟨⟨h62173,h62651⟩,⟨h62863,⟨h62887,h62891⟩⟩⟩,⟨⟨h63583,h63611⟩,⟨h64031,⟨h64093,h64094⟩⟩⟩⟩⟩⟩ := CirclePackingConstants.quarter_mesh_eleven_cell_full_side_obstructions b h
  exact ⟨⟨⟨⟨⟨h23515,⟨h31327,CirclePackingQuarterSmall.no31933 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no32171 b h,CirclePackingQuarterSmall.no32173 b h⟩,⟨h44477,CirclePackingQuarterSmall.no46526 b h⟩⟩⟩,⟨⟨h46557,⟨CirclePackingQuarterSmall.no46811 b h,h46991⟩⟩,⟨⟨h47549,h47711⟩,⟨CirclePackingQuarterSmall.no47831 b h,h47951⟩⟩⟩⟩,⟨⟨⟨h48045,⟨h48075,h48315⟩⟩,⟨⟨h48317,h48445⟩,⟨CirclePackingQuarterSmall.no48446 b h,CirclePackingQuarterSmall.no48491 b h⟩⟩⟩,⟨⟨h48541,⟨h48565,h54235⟩⟩,⟨⟨h54237,h54703⟩,⟨CirclePackingQuarterSmall.no54718 b h,CirclePackingQuarterSmall.no54973 b h⟩⟩⟩⟩⟩,⟨⟨⟨⟨h55771,⟨h55995,CirclePackingQuarterSmall.no56023 b h⟩⟩,⟨⟨CirclePackingQuarterSmall.no56173 b h,h56219⟩,⟨CirclePackingQuarterSmall.no56263 b h,h56267⟩⟩⟩,⟨⟨h56282,⟨h56623,h56637⟩⟩,⟨⟨h56667,h56863⟩,⟨CirclePackingQuarterSmall.no58331 b h,h58799⟩⟩⟩⟩,⟨⟨⟨CirclePackingQuarterSmall.no60251 b h,⟨CirclePackingQuarterSmall.no60253 b h,h61871⟩⟩,⟨⟨h61933,h62173⟩,⟨h62651,h62863⟩⟩⟩,⟨⟨h62887,⟨h62891,h63583⟩⟩,⟨⟨h63611,h64031⟩,⟨h64093,h64094⟩⟩⟩⟩⟩⟩
