-- Prove2me | solution 1 for Pikhurko.problem7_simpleGraph
-- status  : ACCEPTED   (prove)
-- author  : @NeedMoCompute
-- created : 2026-12-17T19:09:16.21326+00:00
-- url     : https://prove2.me/submissions/d8682094-0439-485c-b11a-a2525f88abad

-- Mounir Sy directed this work with OpenAI Codex.
-- Source: https://github.com/MounirSY4/mathematical-research/blob/325106c7574c879bc8d9bcb8e0bad9064581dd7b/results/010-pikhurko/Pikhurko.lean
import Definitions.hex_c2.hex_95.Def_MounirSy_EdgeMagic
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Sym.Sym2.Order

open Finset Filter
open scoped BigOperators Topology
noncomputable section

/-! ## 1. A common carry from weighted modular coordinates -/

namespace Pikhurko

/-! Modular arithmetic and a simultaneous lift for pairs of integer matrices. -/

theorem modSum {α : Type*} {p : ℤ} (s : Finset α) (f g : α → ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD p]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD p] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.mp (h i hi)

theorem invMod {x m : ℤ} (h : IsCoprime x m) : ∃ z, x * z ≡ 1 [ZMOD m] := by
  obtain ⟨u,v,h⟩ := h
  exact ⟨u, Int.modEq_iff_dvd.mpr ⟨v, by linear_combination -h⟩⟩

theorem cancelMod {a b x m : ℤ} (h : IsCoprime x m)
    (h' : x * a ≡ x * b [ZMOD m]) : a ≡ b [ZMOD m] :=
  Int.modEq_iff_dvd.mpr (h.symm.dvd_of_dvd_mul_left
    (by rw [mul_sub]; exact Int.modEq_iff_dvd.mp h'))

theorem prodOneMod {α : Type*} {m : ℤ} (s : Finset α) (f : α → ℤ)
    (h : ∀ i, f i ≡ 1 [ZMOD m]) : ∏ i ∈ s, f i ≡ 1 [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simpa [prod_insert ha] using (h a).mul ih

theorem coprimeOfOne {x m : ℤ} (h : x ≡ 1 [ZMOD m]) : IsCoprime x m := by
  obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp h
  exact ⟨1,z,by linear_combination -hz⟩

namespace Lift
variable {J : Type} [Fintype J] [DecidableEq J]

def period (m : J → ℤ) := ∏ j, m j
def weight (m : J → ℤ) (i : J) := ∏ j ∈ univ.erase i, m j

theorem weight_mul (m : J → ℤ) (i : J) : weight m i * m i = period m :=
  prod_erase_mul univ m (mem_univ i)

theorem weight_dvd (m : J → ℤ) (i : J) : weight m i ∣ period m :=
  ⟨m i, (weight_mul m i).symm⟩

theorem off_dvd {i j : J} (m : J → ℤ) (h : j ≠ i) : m j ∣ weight m i :=
  dvd_prod_of_mem m (mem_erase.mpr ⟨h, mem_univ _⟩)

theorem selectors {m : J → ℤ} (cop : Pairwise fun i j => IsCoprime (m i) (m j)) :
    ∃ e : J → ℤ, (∀ i, weight m i ∣ e i) ∧ ∑ i, e i ≡ 1 [ZMOD period m] := by
  have hc (i : J) : IsCoprime (weight m i) (m i) :=
    IsCoprime.prod_left fun _ h => cop (mem_erase.mp h).1
  choose u hu using fun i => invMod (hc i)
  let e := fun i => weight m i * u i
  refine ⟨e, fun i => dvd_mul_right _ _, Int.modEq_iff_dvd.mpr ?_⟩
  apply Finset.prod_dvd_of_coprime (fun _ _ _ _ h => cop h)
  intro j _
  rw [← Int.modEq_iff_dvd]
  have aux : ∑ i, e i ≡ ∑ i : J, (if i = j then 1 else 0) [ZMOD m j] := by
    apply modSum
    intro i _
    split
    · subst i; exact hu j
    · rename_i h
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (off_dvd m (Ne.symm h)) _)
  simpa using aux

omit [DecidableEq J] in
theorem mv_congr (W : Matrix J J ℤ) {v u : J → ℤ} {p : ℤ}
    (h : ∀ i, v i ≡ u i [ZMOD p]) (i : J) :
    W.mulVec v i ≡ W.mulVec u i [ZMOD p] :=
  modSum univ _ _ (fun j _ => (h j).mul_left (W i j))

theorem solve_mod (W : Matrix J J ℤ) {p : ℤ} (h : IsCoprime W.det p) (v : J → ℤ) :
    ∃ y : J → ℤ, ∀ i, W.mulVec y i ≡ v i [ZMOD p] := by
  obtain ⟨u, hu⟩ := invMod h
  refine ⟨W.adjugate.mulVec (u • v), fun i => ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using hu.mul_right (v i)

/-- A row common to the two ends reads the left input. Summing all rows
recovers the sum of the two distinguished inputs. -/
structure Reads (W : Matrix J J ℤ) (l r a : J) : Prop where
  ne : l ≠ r
  left : ∀ v, W.mulVec v a = v l
  total : ∀ v, ∑ i, W.mulVec v i = v l + v r

theorem chooseY {W : Matrix J J ℤ} {l r a : J} (hw : Reads W l r a)
    {m e : J → ℤ} (hp : 0 < period m) (hc : IsCoprime W.det (period m))
    (he : ∀ i, weight m i ∣ e i) (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    (t u : ℤ) (hu : u ≡ e a * t [ZMOD period m]) :
    ∃ y : J → ℤ, y l = u ∧ y r = t-u ∧
      (∀ i, i ≠ l → i ≠ r → 0 ≤ y i ∧ y i < period m) ∧
      ∀ i, weight m i ∣ W.mulVec y i := by
  obtain ⟨v,hv⟩ := solve_mod W hc (fun i => e i * t)
  have hl : v l ≡ u [ZMOD period m] := by
    rw [← hw.left v]
    exact (hv a).trans hu.symm
  have ht : v l + v r ≡ t [ZMOD period m] := by
    rw [← hw.total v]
    refine (modSum _ _ _ (fun i _ => hv i)).trans ?_
    rw [← sum_mul]
    simpa using hs.mul_right t
  have hr : v r ≡ t-u [ZMOD period m] := by
    simpa using ht.sub hl
  let y := fun i => if i = l then u else if i = r then t-u else v i % period m
  have hy (i) : v i ≡ y i [ZMOD period m] := by
    dsimp [y]
    split
    · subst i; exact hl
    split
    · subst i; exact hr
    exact (Int.mod_modEq ..).symm
  refine ⟨y, by simp [y], by simp [y, hw.ne.symm], ?_, ?_⟩
  · intro i il ir
    simpa [y, il, ir] using And.intro (Int.emod_nonneg (v i) hp.ne') (Int.emod_lt_of_pos (v i) hp)
  · intro i
    apply Int.modEq_zero_iff_dvd.mp
    exact (((mv_congr W hy i).symm.trans (hv i)).of_dvd (weight_dvd m i)).trans
      (Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (he i) t))

theorem unweight {W : Matrix J J ℤ} {m : J → ℤ}
    (hm : ∀ i, m i ≡ 1 [ZMOD W.det]) {y : J → ℤ}
    (hy : ∀ i, weight m i ∣ W.mulVec y i) :
    ∃ x : J → ℤ, ∀ i, weight m i * W.mulVec x i = W.mulVec y i := by
  choose v hv using hy
  have hv' (i) : W.det ∣ v i - W.mulVec y i := by
    rw [← Int.modEq_iff_dvd, hv i]
    simpa [weight] using (prodOneMod (univ.erase i) m hm).mul_right (v i)
  choose a ha using hv'
  refine ⟨y + W.adjugate.mulVec a, fun i => ?_⟩
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ha]
  simpa using (hv i).symm

def size (W : Matrix J J ℤ) : ℤ := ∑ i, ∑ j, |W i j|

omit [DecidableEq J] in
theorem size_nonneg (W : Matrix J J ℤ) : 0 ≤ size W :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

omit [DecidableEq J] in
theorem mv_bound (W : Matrix J J ℤ) {v : J → ℤ} {b : ℤ} (hb : 0 ≤ b)
    (hv : ∀ i, |v i| ≤ b) (i : J) : |W.mulVec v i| ≤ size W * b := by
  calc
    _ ≤ ∑ j, |W i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |W i j| * b := sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
    _ ≤ size W * b := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        (single_le_sum (f := fun k => ∑ j, |W k j|)
          (fun k _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)) hb

theorem coord_bound {W : Matrix J J ℤ} (hw : W.det ≠ 0) {m : J → ℤ}
    {q A : ℤ} (ha : 0 ≤ A) (hm : ∀ i, |m i - q| ≤ A) (hp : 0 < period m)
    {x y : J → ℤ} (hxy : ∀ i, weight m i * W.mulVec x i = W.mulVec y i)
    (hy : ∀ i, |y i| ≤ 2 * period m) (i : J) :
    |period m * x i - q * y i| ≤ (2 * size W.adjugate * A * size W) * period m := by
  let v := period m • x - q • y
  have hv (j) : |W.mulVec v j| ≤ A * (size W * (2 * period m)) := by
    have eq : W.mulVec v j = (m j - q) * W.mulVec y j := by
      dsimp [v]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        ← weight_mul m j, sub_mul, ← hxy j]
      ring
    rw [eq, abs_mul]
    exact mul_le_mul (hm _) (mv_bound W (by omega) hy j) (abs_nonneg _) ha
  have z := mv_bound W.adjugate (mul_nonneg ha (mul_nonneg (size_nonneg W) (by omega))) hv i
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.smul_apply, smul_eq_mul, abs_mul] at z
  calc
    _ = |v i| := rfl
    _ ≤ |W.det| * |v i| :=
      le_mul_of_one_le_left (abs_nonneg _) (by have := abs_pos.mpr hw; omega)
    _ ≤ _ := z.trans_eq (by ring)

/-- For a fixed private row and target, the distinguished left value and
the output carry are chosen before the edge. -/
theorem carry {m e : J → ℤ} {a g : J} (hag : a ≠ g)
    (hp : 0 < period m) (he : ∀ i, weight m i ∣ e i)
    {Q z : ℤ} (hQ : 0 < Q) (hc : IsCoprime Q (period m))
    (hz : 0 ≤ z ∧ z < Q * period m) :
    ∃ u c : ℤ, (0 ≤ u ∧ u < period m) ∧ (c = 0 ∨ c = 1) ∧
      (0 ≤ z + Q * period m * c - Q * u ∧ z + Q * period m * c - Q * u < Q * period m) ∧
      ∀ t b : ℤ, Q*t + b * weight m g = z + Q * period m * c →
        u ≡ e a * t [ZMOD period m] := by
  obtain ⟨inv, hinv⟩ := invMod hc
  let u := (inv * (e a * z)) % period m
  have hu : 0 ≤ u ∧ u < period m := ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  have hQu : Q * u ≡ e a * z [ZMOD period m] := by
    refine ((Int.mod_modEq _ _).mul_left Q).trans ?_
    simpa [mul_assoc] using hinv.mul_right (e a * z)
  let c : ℤ := if Q * u ≤ z then 0 else 1
  refine ⟨u,c,hu,by dsimp [c]; split <;> simp,?_,?_⟩
  · have := mul_lt_mul_of_pos_left hu.2 hQ
    have := mul_nonneg hQ.le hu.1
    dsimp [c]
    split <;> simp only [mul_zero, mul_one] <;> omega
  · intro t b hb
    have hdiv : period m ∣ e a * weight m g := by
      rw [← weight_mul m a]
      exact mul_dvd_mul (he a) (off_dvd m hag)
    apply cancelMod hc
    refine hQu.trans (Int.modEq_iff_dvd.mpr ?_)
    rw [show Q * (e a * t) - e a * z =
        (e a * Q * c) * period m - b * (e a * weight m g) by linear_combination e a * hb]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_right hdiv b)

theorem right_range {Q P q w z c u t b : ℤ} (hQ : 0 < Q) (hq : 2 ≤ q)
    (hw : 0 < w) (hwp : w * q = P) (hb : 0 ≤ b ∧ b ≤ 2*Q)
    (hc : 0 ≤ z + Q*P*c - Q*u ∧ z + Q*P*c - Q*u < Q*P)
    (ht : Q*t + b*w = z + Q*P*c) :
    -2*P ≤ q*(t-u) ∧ t-u ≤ P ∧ |t-u| ≤ 2*P := by
  have hp : 0 < P := hwp ▸ mul_pos hw (by omega)
  have low : -2*w ≤ t-u := by
    apply le_of_mul_le_mul_left _ hQ
    nlinarith only [ht,hc.1,mul_le_mul_of_nonneg_right hb.2 hw.le]
  have hi : t-u ≤ P := by
    apply le_of_mul_le_mul_left _ hQ
    nlinarith only [ht,hc.2,mul_nonneg hb.1 hw.le]
  have hwP : w ≤ P := hwp ▸ le_mul_of_one_le_right hw.le (by omega)
  exact ⟨by nlinarith only [hwp,mul_le_mul_of_nonneg_left low (show 0 ≤ q by omega)],
    hi, abs_le.mpr (by omega)⟩

theorem realize {W : Matrix J J ℤ} {l r a : J} (hw : Reads W l r a)
    (hd : W.det ≠ 0) {m e : J → ℤ} {q A : ℤ} (ha : 0 ≤ A)
    (hm : ∀ i, |m i - q| ≤ A) (hm1 : ∀ i, m i ≡ 1 [ZMOD W.det])
    (hp : 0 < period m) (hq : 2 ≤ q)
    (he : ∀ i, weight m i ∣ e i) (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    {t u : ℤ} (hu : u ≡ e a * t [ZMOD period m])
    (hul : 0 ≤ u ∧ u < period m)
    (hr : -2*period m ≤ q*(t-u) ∧ t-u ≤ period m ∧ |t-u| ≤ 2*period m) :
    ∃ x : J → ℤ, (∀ i, -(2 * size W.adjugate * A * size W + 2) ≤ x i ∧
      x i ≤ q + (2 * size W.adjugate * A * size W + 2)) ∧
      ∑ i, weight m i * W.mulVec x i = t := by
  have hc : IsCoprime W.det (period m) :=
    (coprimeOfOne (prodOneMod univ m hm1)).symm
  obtain ⟨y,yl,yr,yother,hdiv⟩ := chooseY hw hp hc he hs t u hu
  obtain ⟨x,hx⟩ := unweight hm1 hdiv
  have hy (i : J) : |y i| ≤ 2 * period m ∧ -2 * period m ≤ q * y i ∧ y i ≤ period m := by
    by_cases ir : i = r
    · rw [ir,yr]; exact ⟨hr.2.2,hr.1,hr.2.1⟩
    have hi : 0 ≤ y i ∧ y i < period m := by
      by_cases il : i = l
      · rw [il,yl]; exact hul
      exact yother _ il ir
    rw [abs_of_nonneg hi.1]
    have := mul_nonneg (show 0 ≤ q by omega) hi.1
    omega
  refine ⟨x,fun i => ?_,?_⟩
  · obtain ⟨hl,hh⟩ := abs_le.mp (coord_bound hd ha hm hp hx (fun i => (hy i).1) i)
    constructor
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [hl,(hy i).2.1]
    · apply le_of_mul_le_mul_left _ hp
      nlinarith only [hp,hh,mul_le_mul_of_nonneg_left (hy i).2.2 (show 0 ≤ q by omega)]
  · rw [sum_congr rfl (fun i _ => hx i), hw.total,yl,yr]
    ring

end Lift
end Pikhurko

/-! ## 2. Simultaneous integer matrices for the selected pairs -/

namespace Pikhurko

namespace Lift
abbrev Row (R : Type) := Bool × Option R
abbrev Frame (V R : Type) := V → Row R → Option R → ℤ
variable {V R : Type} [Fintype R] [DecidableEq R]

def combine (U : Frame V R) (v w : V) : Matrix (Row R) (Row R) ℤ :=
  Matrix.of fun i j => U (if j.1 then w else v) i j.2

def alpha (x : Row R → ℤ) (b : Bool) := fun i => x (b,i)

def readRow (U : Frame V R) (v : V) (i : Row R) (x : Option R → ℤ) : ℤ :=
  ∑ j, U v i j * x j

omit [DecidableEq R] in
theorem combine_apply (U : Frame V R) (v w : V) (x : Row R → ℤ) (i : Row R) :
    (combine U v w).mulVec x i =
    readRow U v i (alpha x false) + readRow U w i (alpha x true) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, combine,
    readRow, alpha, add_comm]

structure Fits (tag : V → R → Option Bool) (U : Frame V R) : Prop where
  total : ∀ v k, ∑ i, U v i k = if k = none then 1 else 0
  forced : ∀ v a b, tag v a = some b → ∀ k, U v (false,some a) k =
    if b = false ∧ k = none then 1 else 0

structure Linked (tag : V → R → Option Bool) (v w : V) (a : R) : Prop where
  left : tag v a = some false
  right : tag w a = some true
  sep : ∀ r, r ≠ a → tag v r = none ∨ tag w r = none

theorem Fits.reads {U : Frame V R} {tag : V → R → Option Bool} (h : Fits tag U)
    {v w a} (ha : Linked tag v w a) :
    Reads (combine U v w) (false,none) (true,none) (false,some a) := by
  refine ⟨by simp, fun x => ?_, fun x => ?_⟩
  · rw [combine_apply]
    simp [readRow, h.forced _ _ _ ha.left, h.forced _ _ _ ha.right, alpha]
  · have tot (u : V) (z : Option R → ℤ) : ∑ i, readRow U u i z = z none := by
      unfold readRow
      rw [sum_comm]
      simp_rw [← sum_mul, h.total]
      simp
    simp_rw [combine_apply, sum_add_distrib, tot]
    rfl

def force (tag : V → R → Option Bool) (U : Frame V R) : Frame V R
  | v, (false,some a), k =>
    match tag v a with
    | none => U v (false,some a) k
    | some b => if b = false ∧ k = none then 1 else 0
  | v, (true,a), k => U v (true,a) k
  | _, (false,none), _ => 0

def complete (tag : V → R → Option Bool) (U : Frame V R) : Frame V R :=
  fun v i k => force tag U v i k +
    if i = (false,none) then (if k = none then 1 else 0) - ∑ j, force tag U v j k else 0

theorem fits_complete (tag : V → R → Option Bool) (U : Frame V R) :
    Fits tag (complete tag U) := by
  constructor
  · intro v k
    simp [complete, sum_add_distrib]
  · intro v a b hb k
    simp [complete, force, hb]

theorem onPrivate {tag : V → R → Option Bool} {U : Frame V R} {v : V} {a : R}
    (x : Option R → ℤ) (hx : x none = 0) :
    readRow (complete tag U) v (false,some a) x =
      if tag v a = none then readRow U v (false,some a) x else 0 := by
  cases h : tag v a with
  | none => simp [readRow, complete, force, h]
  | some b => cases b <;> simp [readRow,complete,force,h,hx]

theorem onFree (tag : V → R → Option Bool) (U : Frame V R) (v : V) (a : Option R)
    (x : Option R → ℤ) :
    readRow (complete tag U) v (true,a) x = readRow U v (true,a) x := by
  simp [readRow, complete, force]

def wire (side : V → Bool) (f : Row R → Row R) : Frame V R :=
  fun v i k => if (side v,k) = f i then 1 else 0

theorem wire_read (side : V → Bool) (f : Row R → Row R)
    (u : V) (i : Row R) (x : Option R → ℤ) :
    readRow (wire side f) u i x = if side u = (f i).1 then x (f i).2 else 0 := by
  obtain ⟨b,j,h⟩ : ∃ b j, f i = (b,j) := ⟨_,_, rfl⟩
  by_cases e : side u = b <;> simp [readRow,wire,h,e]

theorem wire_free (tag : V → R → Option Bool) {v w : V} {side : V → Bool}
    (hv : side v = false) (hw : side w = true) (f : Row R → Row R)
    (j : Option R) (x : Row R → ℤ) :
    (combine (complete tag (wire side f)) v w).mulVec x (true,j) = x (f (true,j)) := by
  rw [combine_apply,onFree,onFree,wire_read,wire_read,hv,hw]
  cases h : f (true,j) with
  | mk b k => cases b <;> simp [alpha]

theorem wire_private {tag : V → R → Option Bool} {v w : V} {side : V → Bool}
    (hv : side v = false) (hw : side w = true) (f : Row R → Row R)
    (j : R) (x : Row R → ℤ) (hl : x (false,none) = 0) (hr : x (true,none) = 0)
    (ok : tag (if (f (false,some j)).1 then w else v) j = none) :
    (combine (complete tag (wire side f)) v w).mulVec x (false,some j) =
      x (f (false,some j)) := by
  rw [combine_apply, onPrivate _ hl, onPrivate _ hr, wire_read, wire_read, hv, hw]
  cases h : f (false,some j) with
  | mk b k =>
    rw [h] at ok
    cases b <;> simp at ok <;> simp [ok,alpha]

theorem single_frame {tag : V → R → Option Bool} {v w : V} {a : R}
    (ha : Linked tag v w a) :
    ∃ U, Fits tag U ∧ (combine U v w).det ≠ 0 := by
  classical
  have vw : v ≠ w := by
    intro h
    have := ha.left
    rw [h,ha.right] at this
    contradiction
  let side := fun u => decide (u = w)
  have hv : side v = false := by simp [side,vw]
  have hw : side w = true := by simp [side]
  let b := fun j => decide (tag v j ≠ none)
  let f : Row R → Row R
    | (false,some j) => (b j,some j)
    | (true,some j) => (!(b j),some j)
    | (true,none) => (b a,some a)
    | (false,none) => (false,none)
  let U := complete tag (wire side f)
  have hu : Fits tag U := fits_complete ..
  refine ⟨U,hu,fun hd => ?_⟩
  obtain ⟨x,hx,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have h := hu.reads ha
  have hl : x (false,none) = 0 := by rw [← h.left x,hz]; rfl
  have hr : x (true,none) = 0 := by simpa [hz,hl] using (h.total x).symm
  have free (j) : x (f (true,j)) = 0 := (wire_free tag hv hw f j x).symm.trans (congrFun hz _)
  have priv (j) : x (b j,some j) = 0 := by
    by_cases ja : j = a
    · subst j; exact free none
    have ok : tag (if b j then w else v) j = none := by
      by_cases q : tag v j = none
      · simp [b,q]
      · simpa [b,q] using (ha.sep j ja).resolve_left q
    exact (wire_private hv hw f j x hl hr ok).symm.trans (congrFun hz _)
  apply hx
  funext p
  obtain ⟨d,_|j⟩ := p
  · cases d
    · exact hl
    · exact hr
  · have first := priv j
    have other : x (!(b j),some j) = 0 := free (some j)
    cases he : b j <;> rw [he] at first other <;> cases d <;> first | exact first | exact other

theorem modProd {I : Type} {p : ℤ} (s : Finset I) (f g : I → ℤ)
    (h : ∀ i, f i ≡ g i [ZMOD p]) :
    ∏ i ∈ s, f i ≡ ∏ i ∈ s, g i [ZMOD p] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha]; exact (h a).mul ih

theorem det_congr {A B : Frame V R} {p : ℤ} (h : ∀ v i k, A v i k ≡ B v i k [ZMOD p])
    (v w : V) : (combine A v w).det ≡ (combine B v w).det [ZMOD p] := by
  rw [Matrix.det_apply', Matrix.det_apply']
  apply modSum
  intro σ _
  exact (modProd _ _ _ (fun i => h _ _ _)).mul_left _

def blend (A B : Frame V R) (n : ℤ) : Frame V R :=
  fun v i k => A v i k + n * (B v i k - A v i k)

omit [DecidableEq R] in
theorem fits_blend {tag : V → R → Option Bool} {A B : Frame V R} (h : Fits tag A)
    (k : Fits tag B) (n : ℤ) : Fits tag (blend A B n) := by
  constructor
  · intro v i
    simp [blend, sum_add_distrib, ← mul_sum, sum_sub_distrib, h.total, k.total]
  · intro v a b hv i
    simp [blend,h.forced v a b hv,k.forced v a b hv]

theorem keep {x y m : ℤ} (hx : x ≠ 0) (h : x ≡ y [ZMOD m]) (hm : |x| < m) : y ≠ 0 := by
  rintro rfl
  exact (not_le.mpr hm) (Int.le_of_dvd (abs_pos.mpr hx)
    (by rcases abs_choice x with hx | hx <;> rw [hx] <;> simpa using (Int.modEq_zero_iff_dvd.mp h)))

/-- Integral specialization by two congruences. This avoids an appeal to
genericity over an infinite field. -/
theorem joint_frame (tag : V → R → Option Bool) (s : Finset (V × V)) :
    ∃ U, Fits tag U ∧ ∀ z ∈ s, ∀ a, Linked tag z.1 z.2 a → (combine U z.1 z.2).det ≠ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,fits_complete tag (fun _ _ _ => 0),by simp⟩
  | @insert z s hz ih =>
    obtain ⟨A,ha,hs⟩ := ih
    by_cases e : ∃ a, Linked tag z.1 z.2 a
    · obtain ⟨a,link⟩ := e
      obtain ⟨B,hb,good⟩ := single_frame link
      let cost := fun y : V × V => |(combine A y.1 y.2).det|
      let m := |(combine B z.1 z.2).det| + ∑ y ∈ s, cost y + 2
      have ca (v i k) : A v i k ≡ blend A B m v i k [ZMOD m] :=
        Int.modEq_iff_dvd.mpr ⟨B v i k - A v i k, by unfold blend; ring⟩
      have cb (v i k) : B v i k ≡ blend A B m v i k [ZMOD m-1] :=
        Int.modEq_iff_dvd.mpr ⟨B v i k - A v i k, by unfold blend; ring⟩
      have nn (y) (_ : y ∈ s) : 0 ≤ cost y := abs_nonneg _
      refine ⟨_, fits_blend ha hb m, ?_⟩
      intro y hy b hyb
      rcases mem_insert.mp hy with rfl | h
      · apply keep good (det_congr cb _ _)
        dsimp [m]
        linarith only [sum_nonneg nn]
      · apply keep (hs _ h _ hyb) (det_congr ca _ _)
        change cost y < m
        dsimp only [m]
        linarith only [single_le_sum nn h, abs_nonneg (combine B z.1 z.2).det]
    · refine ⟨A,ha,?_⟩
      intro y hy a h
      rcases mem_insert.mp hy with rfl | hy
      · exact (e ⟨a,h⟩).elim
      exact hs y hy a h

theorem frames [Fintype V] (tag : V → R → Option Bool) :
    ∃ U, Fits tag U ∧ ∀ v w a, Linked tag v w a → (combine U v w).det ≠ 0 := by
  obtain ⟨U,h,H⟩ := joint_frame tag univ
  exact ⟨U,h,fun v w a => H (v,w) (mem_univ _) a⟩

def address (U : Frame V R) (m : Row R → ℤ) (v : V) (x : Option R → ℤ) :=
  ∑ i, weight m i * readRow U v i x

theorem address_pair (U : Frame V R) (m : Row R → ℤ) (v w : V) (x : Row R → ℤ) :
    address U m v (alpha x false) + address U m w (alpha x true) =
      ∑ i, weight m i * (combine U v w).mulVec x i := by
  simp_rw [combine_apply, mul_add, sum_add_distrib]; rfl

def cost (U : Frame V R) (v : V) := ∑ i, ∑ j, |U v i j|

theorem address_error {U : Frame V R} {tag : V → R → Option Bool}
    (fit : Fits tag U) (v : V) {m : Row R → ℤ} {q A : ℤ}
    (hq : 0 < q) (hm : ∀ i, q ≤ m i ∧ m i ≤ q+A)
    {x : Option R → ℤ} (hx : ∀ i, |x i| ≤ 2*q) :
    |period m * x none - q * address U m v x| ≤ 2 * A * cost U v * period m := by
  have hp (i) : 0 < m i := hq.trans_le (hm i).1
  have wp (i) : 0 < weight m i := prod_pos fun j _ => hp j
  have ha : 0 ≤ A := by have := hm (false,none); omega
  have pp : 0 < period m := prod_pos fun j _ => hp j
  have tot : ∑ i, readRow U v i x = x none := by
    unfold readRow
    rw [sum_comm]
    simp_rw [← sum_mul, fit.total]
    simp
  have ident : period m * x none - q * address U m v x =
      ∑ i, (m i-q)*weight m i * readRow U v i x := by
    rw [← tot]
    unfold address
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [← weight_mul m i]
    ring
  rw [ident]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  unfold cost
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i _
  have hread : |readRow U v i x| ≤ (∑ j, |U v i j|) * (2*q) := by
    apply (abs_sum_le_sum_abs _ _).trans
    rw [sum_mul]
    exact sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact hx j
  have hwp : weight m i * q ≤ period m :=
    (mul_le_mul_of_nonneg_left (hm i).1 (wp i).le).trans_eq (weight_mul m i)
  rw [abs_mul, abs_mul, abs_of_pos (wp i), abs_of_nonneg (sub_nonneg.mpr (hm i).1)]
  calc
    _ ≤ A * weight m i * ((∑ j, |U v i j|)*(2*q)) := by
      have := wp i
      have := (hm i).2
      gcongr; omega
    _ = 2 * A * (∑ j, |U v i j|) * (weight m i * q) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hwp (by positivity)

def globalRow (R : Type) : Row R := (false,none)
def digit (U : Frame V R) (m : Row R → ℤ) (Q : ℤ) (res : V → ℤ) (v : V)
    (x : Option R → ℤ) :=
  res v * weight m (globalRow R) + Q * address U m v x

theorem digit_bound {U : Frame V R} {tag : V → R → Option Bool}
    (fit : Fits tag U) {v : V} {m : Row R → ℤ} {q A C Q : ℤ}
    (hq : 0 < q) (hle : C ≤ q)
    (hcost : 2 * A * cost U v + C ≤ q) (hm : ∀ i, q ≤ m i ∧ m i ≤ q+A)
    {res : V → ℤ} (hv : 0 ≤ res v ∧ res v < Q)
    {x : Option R → ℤ} (hx : ∀ i, -C ≤ x i ∧ x i ≤ q+C) :
    -(Q*period m) ≤ digit U m Q res v x ∧ digit U m Q res v x < 3*(Q*period m) := by
  have hQ : 0 < Q := by omega
  have pos (i) := hq.trans_le (hm i).1
  have hp : 0 < period m := prod_pos fun i _ => pos i
  have hw : 0 < weight m (globalRow R) := prod_pos fun i _ => pos i
  have hw' : weight m (globalRow R) ≤ period m :=
    (le_mul_of_one_le_right hw.le (show 1 ≤ m (globalRow R) from pos _)).trans_eq (weight_mul ..)
  obtain ⟨lo,hi⟩ := abs_le.mp (address_error fit v hq hm (x := x)
    (fun i => abs_le.mpr (by have := hx i; omega)))
  have hn : -period m ≤ address U m v x := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [hi,mul_le_mul_of_nonneg_right hcost hp.le,
      mul_le_mul_of_nonneg_right (hx none).1 hp.le]
  have hx' : address U m v x ≤ 2*period m := by
    apply le_of_mul_le_mul_left _ hq
    nlinarith only [lo,mul_le_mul_of_nonneg_right hcost hp.le,
      mul_le_mul_of_nonneg_right (hx none).2 hp.le]
  unfold digit
  constructor
  · nlinarith only [mul_nonneg hv.1 hw.le,mul_le_mul_of_nonneg_left hn hQ.le]
  · nlinarith only [mul_le_mul_of_nonneg_left hx' hQ.le,
      mul_lt_mul_of_pos_right hv.2 hw,mul_le_mul_of_nonneg_left hw' hQ.le]

end Lift
end Pikhurko

/-! ## 3. The block enlargement theorem -/

namespace Pikhurko

/-- One copy of each ordered type pair (i < j) for each usable residue.
Each vertex is an original type equipped with a residue. -/
structure Routing (n Q : ℕ) where
  verts : Finset (Fin n × ℤ)
  bad : Finset ℤ
  tag : (Fin n × ℤ) → Fin Q → Option Bool
  bounds : ∀ v ∈ verts, 0 ≤ v.2 ∧ v.2 < (Q:ℤ)
  routes : ∀ a : Fin Q, ((a.val:ℕ):ℤ) ∉ bad → ∀ i j : Fin n, i < j →
    ∃ x y : ℤ, (i,x) ∈ verts ∧ (j,y) ∈ verts ∧ x ≠ y ∧
      x+y ≡ (a.val:ℤ) [ZMOD (Q:ℤ)] ∧ Lift.Linked tag (i,x) (j,y) a

def DistSum (A : Finset ℤ) (z : ℤ) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ x+y=z

structure Blocks {n : ℕ} (lab : Fin n → ℤ) (h Q F : ℤ) (bad S : Finset ℤ) : Prop where
  bounds : ∀ x ∈ S, 0 ≤ x ∧ x < (h+5)*F
  covers : ∀ z : ℤ, 0 ≤ z → z < F → z%Q ∉ bad →
    ∃ c : ℤ, (c = 0 ∨ c = 1) ∧ ∀ i j : Fin n, i < j →
      DistSum S ((lab i + lab j + 4 + c)*F + z)

namespace Lift
variable {n Q : ℕ}
abbrev Ind (Q : ℕ) := Row (Fin Q)
abbrev Shape (n Q : ℕ) := Frame (Fin n × ℤ) (Fin Q)

def outputs (U : Shape n Q) (m : Ind Q → ℤ) (v : Fin n × ℤ) (x : Option (Fin Q) → ℤ) :=
  digit U m Q Prod.snd v x

def full (m : Ind Q → ℤ) := (Q:ℤ) * period m

def vert (lab : Fin n → ℤ) (U : Shape n Q) (m : Ind Q → ℤ) (v : Fin n × ℤ)
    (x : Option (Fin Q) → ℤ) :=
  (lab v.1 + 2) * full m + outputs U m v x

theorem vert_mod {m : Ind Q → ℤ} (hm : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)])
    (lab : Fin n → ℤ) (U : Shape n Q) (v : Fin n × ℤ) (x : Option (Fin Q) → ℤ) :
    vert lab U m v x ≡ v.2 [ZMOD (Q:ℤ)] := by
  have h : weight m (globalRow (Fin Q)) ≡ 1 [ZMOD (Q:ℤ)] := prodOneMod _ m hm
  have h₀ : (lab v.1+2)*full m ≡ 0 [ZMOD (Q:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  have h₁ : (Q:ℤ)*address U m v x ≡ 0 [ZMOD (Q:ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa [vert, outputs, digit] using h₀.add ((h.mul_left v.2).add h₁)

def box (Q : ℕ) (q C : ℤ) : Finset (Option (Fin Q) → ℤ) :=
  Fintype.piFinset fun _ => Icc (-C) (q+C)

def points (rt : Routing n Q) (lab : Fin n → ℤ) (U : Shape n Q)
    (m : Ind Q → ℤ) (q C : ℤ) :=
  (rt.verts ×ˢ box Q q C).image (fun p => vert lab U m p.1 p.2)

theorem points_card (rt : Routing n Q) (lab : Fin n → ℤ) (U : Shape n Q)
    (m : Ind Q → ℤ) (q C : ℤ) :
    (points rt lab U m q C).card ≤ rt.verts.card * (q+2*C+1).toNat^(Q+1) := by
  apply card_image_le.trans
  rw [card_product]
  simp [box,Fintype.card_piFinset,Int.card_Icc, show q+C+1- -C = q+2*C+1 by ring]

theorem vert_mem {rt : Routing n Q} {v : Fin n × ℤ} (hv : v ∈ rt.verts)
    {x : Option (Fin Q) → ℤ} {q C : ℤ} (hx : ∀ i, -C ≤ x i ∧ x i ≤ q+C)
    (lab : Fin n → ℤ) (U : Shape n Q) (m : Ind Q → ℤ) :
    vert lab U m v x ∈ points rt lab U m q C :=
  mem_image.mpr ⟨(v,x), mem_product.mpr ⟨hv,
    Fintype.mem_piFinset.mpr fun i => mem_Icc.mpr (hx i)⟩, rfl⟩

theorem vert_ne {rt : Routing n Q} {v w : Fin n × ℤ}
    (hv : v ∈ rt.verts) (hw : w ∈ rt.verts) (hvw : v.2 ≠ w.2)
    {m : Ind Q → ℤ} (hm : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)])
    (lab : Fin n → ℤ) (U : Shape n Q) (x y : Option (Fin Q) → ℤ) :
    vert lab U m v x ≠ vert lab U m w y := by
  intro eq
  have h := (vert_mod hm lab U v x).symm
  rw [eq] at h
  have e : v.2 % (Q:ℤ) = w.2 % (Q:ℤ) := h.trans (vert_mod hm lab U w y)
  exact hvw (by simpa [Int.emod_eq_of_lt (rt.bounds _ hv).1 (rt.bounds _ hv).2,
    Int.emod_eq_of_lt (rt.bounds _ hw).1 (rt.bounds _ hw).2] using e)

def allowance {J : Type} [Fintype J] [DecidableEq J] (W : Matrix J J ℤ) (A : ℤ) :=
  2 * size W.adjugate * A * size W + 2

structure Prepared (rt : Routing n Q) (U : Shape n Q) (m : Ind Q → ℤ) (q C A : ℤ) : Prop where
  pos : 0 < (Q:ℤ)
  fit : Fits rt.tag U
  two : 2 ≤ q
  nn : 0 ≤ A
  cq : C ≤ q
  range : ∀ i, q ≤ m i ∧ m i ≤ q + A
  base : m (globalRow (Fin Q)) = q
  mc : ∀ i, m i ≡ 1 [ZMOD (Q:ℤ)]
  cop : Pairwise fun i j => IsCoprime (m i) (m j)
  costs : ∀ v ∈ rt.verts, 2 * A * cost U v + C ≤ q
  mat : ∀ v ∈ rt.verts, ∀ w ∈ rt.verts, ∀ a, Linked rt.tag v w a →
    (combine U v w).det ≠ 0 ∧ allowance (combine U v w) A ≤ C ∧
      ∀ i, m i ≡ 1 [ZMOD (combine U v w).det]

variable {rt : Routing n Q} {U : Shape n Q} {m : Ind Q → ℤ} {q C A : ℤ}

theorem Prepared.pp (p : Prepared rt U m q C A) : 0 < period m :=
  prod_pos fun i _ => lt_of_lt_of_le (by linarith [p.two]) (p.range i).1

theorem Prepared.pf (p : Prepared rt U m q C A) : 0 < full m := mul_pos p.pos p.pp

theorem Prepared.inside (p : Prepared rt U m q C A) {lab : Fin n → ℤ} {h : ℤ}
    (bounds : ∀ i, 0 ≤ lab i ∧ lab i < h) :
    ∀ s ∈ points rt lab U m q C, 0 ≤ s ∧ s < (h+5)*full m := by
  intro s hs
  obtain ⟨⟨v,x⟩,hvx,rfl⟩ := mem_image.mp hs
  obtain ⟨hv,hx⟩ := mem_product.mp hvx
  have bd := digit_bound p.fit (by linarith [p.two]) p.cq (p.costs _ hv) p.range
    (res := Prod.snd) (rt.bounds _ hv)
    (x := x) (fun i => mem_Icc.mp (Fintype.mem_piFinset.mp hx i))
  change -(full m) ≤ outputs U m v x ∧ outputs U m v x < 3*full m at bd
  change 0 ≤ (lab v.1 + 2)*full m + outputs U m v x ∧
    (lab v.1 + 2)*full m + outputs U m v x < (h+5)*full m
  constructor
  · nlinarith only [bd.1, p.pf, mul_nonneg (bounds v.1).1 p.pf.le]
  · nlinarith only [bd.2, mul_lt_mul_of_pos_right (bounds v.1).2 p.pf]

theorem Prepared.choose_inputs (p : Prepared rt U m q C A)
    {v w : Fin n × ℤ} (hv : v ∈ rt.verts) (hw : w ∈ rt.verts)
    {a : Fin Q} (ha : Linked rt.tag v w a)
    {e : Ind Q → ℤ} (he : ∀ i, weight m i ∣ e i)
    (hs : ∑ i, e i ≡ 1 [ZMOD period m])
    {z u c : ℤ} (hul : 0 ≤ u ∧ u < period m)
    (hc : 0 ≤ z + (Q:ℤ) * period m * c - Q * u ∧
      z + (Q:ℤ) * period m * c - Q * u < (Q:ℤ) * period m)
    (hu : ∀ t b : ℤ, (Q:ℤ)*t + b * weight m (globalRow (Fin Q)) = z + Q * period m * c →
        u ≡ e (false, some a) * t [ZMOD period m])
    (hz : v.2+w.2 ≡ z [ZMOD (Q:ℤ)]) :
    ∃ x y : Option (Fin Q) → ℤ, (∀ i, -C ≤ x i ∧ x i ≤ q+C) ∧
      (∀ i, -C ≤ y i ∧ y i ≤ q+C) ∧ outputs U m v x + outputs U m w y = z + full m*c := by
  let g := globalRow (Fin Q)
  have wg : weight m g ≡ 1 [ZMOD (Q:ℤ)] := prodOneMod _ _ p.mc
  have e₀ : (v.2+w.2)*weight m g ≡ z + Q * period m * c [ZMOD (Q:ℤ)] := by
    have h₀ : (Q:ℤ) * period m * c ≡ 0 [ZMOD (Q:ℤ)] :=
      Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
    simpa using (hz.mul wg).trans (by simpa using ((Int.ModEq.refl z).add h₀).symm :
      z*1 ≡ z + (Q:ℤ)*period m*c [ZMOD (Q:ℤ)])
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp e₀
  have ht' : (Q:ℤ)*t + (v.2+w.2)*weight m g = z + Q*period m*c := by omega
  have wp : 0 < weight m g :=
    prod_pos fun j _ => lt_of_lt_of_le (by linarith [p.two]) (p.range j).1
  have wq : weight m g * q = period m := by
    simpa only [g,p.base] using weight_mul m g
  have b : 0 ≤ v.2+w.2 ∧ v.2+w.2 ≤ 2*(Q:ℤ) := by
    have := rt.bounds _ hv
    have := rt.bounds _ hw
    omega
  have hri := right_range p.pos p.two wp wq b hc ht'
  obtain ⟨hd,lim,hm⟩ := p.mat _ hv _ hw _ ha
  obtain ⟨X,hX,h⟩ := realize (p.fit.reads ha) hd p.nn
    (m := m) (fun i => abs_le.mpr (by have := p.range i; have := p.nn; omega))
    hm p.pp p.two he hs (hu t _ ht') hul hri
  have lim' (i) : -C ≤ X i ∧ X i ≤ q+C := by
    unfold allowance at lim
    have := hX i
    omega
  refine ⟨alpha X false,alpha X true,fun i => lim' _,fun i => lim' _,?_⟩
  rw [← address_pair] at h
  unfold outputs digit full
  change v.2 * weight m g + _ + (w.2 * weight m g + _) = _
  linear_combination (Q:ℤ) * h + ht'

theorem Prepared.blocks (p : Prepared rt U m q C A) {lab : Fin n → ℤ} {h : ℤ}
    (bounds : ∀ i, 0 ≤ lab i ∧ lab i < h) :
    Blocks lab h Q (full m) rt.bad (points rt lab U m q C) := by
  refine ⟨p.inside bounds,?_⟩
  intro z hz₀ hz₁ hgood
  have lo := Int.emod_nonneg z p.pos.ne'
  have hi := Int.emod_lt_of_pos z p.pos
  let a : Fin Q := ⟨(z%Q).toNat, by omega⟩
  have ae : (a.val:ℤ) = z%Q := Int.toNat_of_nonneg lo
  have hab : (a.val:ℤ) ∉ rt.bad := ae ▸ hgood
  obtain ⟨e,he,hs⟩ := selectors p.cop
  have hQ : IsCoprime (Q:ℤ) (period m) :=
    (coprimeOfOne (prodOneMod _ _ p.mc)).symm
  obtain ⟨u,c,hu,hc,hc',hu'⟩ := carry (a := (false,some a)) (g := globalRow (Fin Q))
    (by simp [globalRow]) p.pp he p.pos hQ (z := z) ⟨hz₀,hz₁⟩
  refine ⟨c,hc,?_⟩
  intro i j ij
  obtain ⟨s,t,hv,hw,st,cong,link⟩ := rt.routes a hab i j ij
  have hst : s+t ≡ z [ZMOD (Q:ℤ)] := by
    rw [ae] at cong
    exact cong.trans (Int.mod_modEq _ _)
  obtain ⟨x,y,hx,hy,hxy⟩ := p.choose_inputs hv hw link he hs hu hc' hu' hst
  refine ⟨_,vert_mem hv hx lab U m,_,vert_mem hw hy lab U m,vert_ne hv hw st p.mc lab U x y,?_⟩
  simp only [vert]
  linear_combination hxy

theorem offset_coprime {q D i j : ℤ} (h : q ≡ 1 [ZMOD D]) (hd : j-i ∣ D) :
    IsCoprime (q+D*i) (q+D*j) := by
  have s : q+D*i ≡ 1 [ZMOD D] := by
    simpa using h.add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right D i))
  have t := coprimeOfOne s
  have r := t.mul_right (t.of_isCoprime_of_dvd_right hd)
  rw [show q+D*j = D*(j-i)+(q+D*i)*1 by ring]
  exact r.add_mul_left_right 1

def rankOf (i : Ind Q) : ℕ :=
  if i = globalRow (Fin Q) then 0 else (Fintype.equivFin (Ind Q) i).val + 1

theorem rank_inj : Function.Injective (@rankOf Q) := by
  intro i j
  by_cases h : i = globalRow (Fin Q) <;> by_cases k : j = globalRow (Fin Q) <;>
    simp [rankOf,h,k,Fin.val_inj]

theorem rank_bd (i : Ind Q) : rankOf i ≤ Fintype.card (Ind Q) := by
  unfold rankOf
  split
  · exact Nat.zero_le _
  · exact (Fintype.equivFin (Ind Q) i).isLt

theorem rank_dvd {i j : Ind Q} (ne : i ≠ j) {N : ℕ}
    (hN : Fintype.card (Ind Q) ≤ N) :
    (rankOf j : ℤ) - rankOf i ∣ (N.factorial:ℤ) := by
  have n : rankOf i ≠ rankOf j := fun h => ne (rank_inj h)
  have := (rank_bd i).trans hN
  have := (rank_bd j).trans hN
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact Nat.dvd_factorial (by omega) (by omega)

theorem boundFinite {I : Type} (s : Finset I) (f : I → ℤ) :
    ∃ B : ℕ, ∀ i ∈ s, |f i| ≤ (B:ℤ) :=
  ⟨s.sup (fun i => (f i).natAbs), fun i hi => by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (le_sup (f := fun i => (f i).natAbs) hi)⟩

theorem get_prepared (rt : Routing n Q) (hQ : 0 < Q) :
    ∃ D B : ℕ, 0 < D ∧ ∀ q : ℕ, B ≤ q → (q:ℤ) ≡ 1 [ZMOD (D:ℤ)] →
      ∃ U m C A, Prepared rt U m q C A ∧ 0 ≤ C ∧ 2*C+1 ≤ B ∧ A ≤ B := by
  obtain ⟨U,fit,det⟩ := joint_frame rt.tag (rt.verts ×ˢ rt.verts)
  obtain ⟨N,hN⟩ := boundFinite (rt.verts ×ˢ rt.verts)
    (fun z => (combine U z.1 z.2).det)
  let E := Fintype.card (Ind Q)
  let D := (N+E+Q).factorial
  have dpos : 0 < D := Nat.factorial_pos _
  let A : ℤ := (D:ℤ)*E
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨C,hC⟩ := boundFinite (rt.verts ×ˢ rt.verts)
    (fun z => allowance (combine U z.1 z.2) A)
  obtain ⟨K,hK⟩ := boundFinite rt.verts (fun v => 2*A*cost U v + C)
  refine ⟨D,K+2*C+2+A.toNat,dpos,?_⟩
  intro q hq qd
  let m := fun i : Ind Q => (q:ℤ) + D * rankOf i
  have hmd (i) : m i ≡ 1 [ZMOD (D:ℤ)] := by
    simpa [m] using qd.add (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (D:ℤ) (rankOf i:ℤ)))
  refine ⟨U,m,C,A,?_,by omega,by omega,by omega⟩
  refine ⟨by omega,fit,by omega,ha,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro i
    refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_right ?_ _⟩
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast rank_bd i) (by positivity)
  · simp [m,rankOf]
  · intro i
    exact (hmd i).of_dvd (by exact_mod_cast Nat.dvd_factorial hQ (show Q ≤ N+E+Q by omega))
  · intro i j ne
    exact offset_coprime qd (rank_dvd ne (by dsimp [E]; omega))
  · intro v hv
    exact (le_abs_self _).trans ((hK v hv).trans (by omega))
  · intro v hv w hw a link
    have hne : (combine U v w).det ≠ 0 := det (v,w) (mem_product.mpr ⟨hv,hw⟩) a link
    have le : |(combine U v w).det| ≤ (N:ℤ) := hN (v,w) (mem_product.mpr ⟨hv,hw⟩)
    refine ⟨hne,(le_abs_self _).trans (hC (v,w) (mem_product.mpr ⟨hv,hw⟩)),fun i => ?_⟩
    apply (hmd i).of_dvd
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
    rw [← Int.natCast_natAbs] at le
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hne) (by omega)

theorem boundsP (p : Prepared rt U m q C A) :
    q ^ (2*(Q+1)) ≤ period m ∧ period m ≤ (q+A) ^ (2*(Q+1)) := by
  have non : 0 ≤ q := by linarith [p.two]
  have eq (x : ℤ) : (∏ _ : Ind Q, x) = x ^ (2*(Q+1)) := by
    simp [Ind,Row,Fintype.card_prod,Fintype.card_option]
  rw [← eq, ← eq]
  exact ⟨Finset.prod_le_prod (fun _ _ => non) (fun i _ => (p.range i).1),
    Finset.prod_le_prod (fun i _ => non.trans (p.range i).1) (fun i _ => (p.range i).2)⟩

/-- The graph of residue choices is fixed. One arithmetic progression
of parameters now works for every seed labelling on the same types. -/
theorem enlarge (rt : Routing n Q) (hQ : 0 < Q) :
    ∃ D B : ℕ, 0 < D ∧ ∀ q : ℕ, B ≤ q → (q:ℤ) ≡ 1 [ZMOD (D:ℤ)] →
      ∃ P : ℕ, 0 < P ∧ (q^(Q+1))^2 ≤ P ∧ P ≤ ((q+B)^(Q+1))^2 ∧
        ∀ (lab : Fin n → ℤ) (h : ℤ), (∀ i, 0 ≤ lab i ∧ lab i < h) →
        ∃ S, Blocks lab h Q ((Q:ℤ)*P) rt.bad S ∧ S.card ≤ rt.verts.card * (q+B)^(Q+1) := by
  obtain ⟨D,B,hD,h⟩ := get_prepared rt hQ
  refine ⟨D,B,hD,?_⟩
  intro q bq qd
  obtain ⟨U,m,C,A,p,hC,hCB,hA⟩ := h q bq qd
  have pos := p.pp
  obtain ⟨lo,hi⟩ := boundsP p
  have hu : period m ≤ ((q:ℤ)+B) ^ (2*(Q+1)) :=
    hi.trans (pow_le_pow_left₀ (by have := p.nn; omega) (by omega) _)
  refine ⟨(period m).toNat,by omega,?_,?_,?_⟩
  · rw [← pow_mul, Nat.mul_comm (Q+1)]
    rw [← Int.toNat_of_nonneg pos.le] at lo
    exact_mod_cast lo
  · rw [← pow_mul, Nat.mul_comm (Q+1)]
    rw [← Int.toNat_of_nonneg pos.le] at hu
    exact_mod_cast hu
  · intro lab H hl
    refine ⟨_,?_,(points_card rt lab U m q C).trans ?_⟩
    · rw [Int.toNat_of_nonneg pos.le]
      exact p.blocks hl
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
end Lift
end Pikhurko

/-! ## 4. A primitive-root graph with both axes repaired -/

namespace Pikhurko

namespace Sparse
abbrev Plane := ℤ × ℤ

structure Core (p H : ℤ) (U : Finset Plane) : Prop where
  complete : ∀ a b : ℤ, ∃ u ∈ U, ∃ v ∈ U,
    u.1-v.1 ≡ a [ZMOD (p-1)] ∧ u.2-v.2 ≡ b [ZMOD p]
  fst : ∀ x : ℤ, -H ≤ x → x ≤ p+H → ∃ u ∈ U, u.1 = x
  snd : ∀ y : ℤ, -H ≤ y → y ≤ p+H → ∃ u ∈ U, u.2 = y

variable {p : ℕ} [Fact p.Prime]

def point (g : (ZMod p)ˣ) (i : ℤ) : Plane := (i, ((g ^ i : (ZMod p)ˣ).val.val:ℤ))
def graph (g : (ZMod p)ˣ) := (Ico (0:ℤ) (orderOf g : ℤ)).image (point g)

theorem point_entry (g : (ZMod p)ˣ) (x : ℤ) :
    ∃ u ∈ graph g, u.1 = x % (orderOf g:ℤ) ∧ u.2 = ((g^x : (ZMod p)ˣ).val.val:ℤ) := by
  have h : 0 < (orderOf g:ℤ) := by exact_mod_cast orderOf_pos g
  refine ⟨_,mem_image_of_mem _ (mem_Ico.mpr
    ⟨Int.emod_nonneg x h.ne', Int.emod_lt_of_pos x h⟩),rfl,?_⟩
  simp only [point,zpow_mod_orderOf]

theorem graph_diff (g : (ZMod p)ˣ) (gen : ∀ x, x ∈ Subgroup.zpowers g)
    {a b : ℤ} (ha : ¬(orderOf g : ℤ) ∣ a) (hb : ¬(p:ℤ) ∣ b) :
    ∃ u ∈ graph g, ∃ v ∈ graph g,
      u.1-v.1 ≡ a [ZMOD (orderOf g:ℤ)] ∧ u.2-v.2 ≡ b [ZMOD (p:ℤ)] := by
  have hn : (g^a).val - (1 : ZMod p) ≠ 0 := by
    intro h
    exact ha (orderOf_dvd_iff_zpow_eq_one.mpr (Units.ext (sub_eq_zero.mp h)))
  have bn : (b:ZMod p) ≠ 0 := by
    intro h
    exact hb (Int.modEq_zero_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff b 0 p).mp (by simpa)))
  let y := (b:ZMod p) / ((g^a).val - 1)
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (gen (Units.mk0 y (div_ne_zero bn hn)))
  obtain ⟨u,hu,u₁,u₂⟩ := point_entry g (j+a)
  obtain ⟨v,hv,v₁,v₂⟩ := point_entry g j
  refine ⟨u,hu,v,hv,?_,?_⟩
  · rw [u₁,v₁]
    simpa using (Int.mod_modEq (j+a) (orderOf g:ℤ)).sub (Int.mod_modEq j _)
  · rw [u₂,v₂,← ZMod.intCast_eq_intCast_iff]
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, zpow_add, Units.val_mul, hj]
    change y * (g ^ a).val - y = (b:ZMod p)
    simpa only [mul_sub,mul_one] using div_mul_cancel₀ (b:ZMod p) hn

theorem graph_proj (g : (ZMod p)ˣ) (gen : ∀ x, x ∈ Subgroup.zpowers g)
    (x : ℤ) (h₀ : 0 < x) (h₁ : x < (p:ℤ)) :
    ∃ u ∈ graph g, u.2 = x := by
  have nz : (x:ZMod p) ≠ 0 := by
    intro h
    have hh := ZMod.val_intCast (n := p) x
    rw [h,Int.emod_eq_of_lt h₀.le h₁] at hh
    simp at hh
    omega
  obtain ⟨j,hj⟩ := Subgroup.mem_zpowers_iff.mp (gen (Units.mk0 _ nz))
  obtain ⟨u,hu,_,he⟩ := point_entry g j
  refine ⟨u,hu,?_⟩
  rw [he,hj]
  exact (ZMod.val_intCast x).trans (Int.emod_eq_of_lt h₀.le h₁)

def rulers (p T : ℕ) : Finset ℤ :=
  Icc (-(T:ℤ)) 0 ∪ (Icc 0 (p/T:ℕ)).image (fun i : ℕ => (T:ℤ)*i)

theorem rulers_card (p T : ℕ) : (rulers p T).card ≤ T + 1 + (p/T+1) := by
  apply (card_union_le ..).trans
  apply Nat.add_le_add _ (card_image_le.trans _)
  · rw [Int.card_Icc]; omega
  · simp

theorem rulers_diff (p T : ℕ) (ht : 0 < T) (m : ℤ) (hm : 0 < m) (hb : m ≤ p)
    (a : ℤ) : ∃ x ∈ rulers p T, ∃ y ∈ rulers p T, x-y ≡ a [ZMOD m] := by
  let b := (a%m).toNat
  have b₀ := Int.emod_nonneg a hm.ne'
  have b₁ := Int.emod_lt_of_pos a hm
  have bp : b ≤ p := by dsimp [b]; omega
  have rn := Nat.mod_lt b ht
  refine ⟨_,mem_union_right _ (mem_image_of_mem (fun i : ℕ => (T:ℤ)*i)
    (mem_Icc.mpr ⟨Nat.zero_le _,Nat.div_le_div_right bp⟩)),
    -((b%T:ℕ):ℤ),mem_union_left _ (mem_Icc.mpr ⟨by omega,by omega⟩),?_⟩
  have eq : (T:ℤ)*((b/T:ℕ):ℤ) - -((b%T:ℕ):ℤ) = a%m := by
    rw [sub_neg_eq_add,add_comm,← Int.natCast_mul,← Int.natCast_add,Nat.mod_add_div]
    exact Int.toNat_of_nonneg b₀
  rw [eq]
  exact Int.mod_modEq _ _

theorem core_exists (p T H : ℕ) [Fact p.Prime] (ht : 0 < T) :
    ∃ U, Core p H U ∧ U.card ≤ p + 2*(T+p/T+H+5) := by
  obtain ⟨g,gen⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have op : orderOf g = p-1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers gen,Nat.card_eq_fintype_card,
        Fintype.card_units,ZMod.card]
  have two := (Fact.out : p.Prime).two_le
  have op' : (orderOf g:ℤ) = (p:ℤ)-1 := by omega
  let pad := Icc (-(H:ℤ)) 0 ∪ Icc ((p:ℤ)-1) ((p:ℤ)+H)
  let U := graph g ∪ (rulers p T).image (fun x => (x,0)) ∪
    (rulers p T).image (fun y => (0,y)) ∪ pad.image (fun x => (x,x))
  have sub : graph g ⊆ U :=
    fun _ h => mem_union_left _ (mem_union_left _ (mem_union_left _ h))
  have axis₁ (x) (h : x ∈ rulers p T) : (x,0) ∈ U :=
    mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h)))
  have axis₂ (y) (h : y ∈ rulers p T) : (0,y) ∈ U :=
    mem_union_left _ (mem_union_right _ (mem_image_of_mem _ h))
  have endpt (x : ℤ) (h₀ : -(H:ℤ) ≤ x) (h₁ : x ≤ (p:ℤ)+H)
      (h : ¬(0 < x ∧ x < (p:ℤ)-1)) : (x,x) ∈ U := by
    have hx : x ∈ pad := by simp only [pad,mem_union,mem_Icc]; omega
    exact mem_union_right _ (mem_image_of_mem (fun i => (i,i)) hx)
  refine ⟨U,⟨?_,?_,?_⟩,?_⟩
  · intro a b
    by_cases ha : (p:ℤ)-1 ∣ a
    · obtain ⟨x,hx,y,hy,h⟩ := rulers_diff p T ht p (by omega) le_rfl b
      exact ⟨_,axis₂ x hx,_,axis₂ y hy,by simpa using (Int.modEq_zero_iff_dvd.mpr ha).symm,h⟩
    by_cases hb : (p:ℤ) ∣ b
    · obtain ⟨x,hx,y,hy,h⟩ := rulers_diff p T ht ((p:ℤ)-1) (by omega) (by omega) a
      exact ⟨_,axis₁ x hx,_,axis₁ y hy,h,by simpa using (Int.modEq_zero_iff_dvd.mpr hb).symm⟩
    obtain ⟨u,hu,v,hv,h₁,h₂⟩ := graph_diff g gen (a := a) (by rwa [op']) hb
    exact ⟨u,sub hu,v,sub hv,op' ▸ h₁,h₂⟩
  · intro x h₀ h₁
    by_cases h : 0 < x ∧ x < (p:ℤ)-1
    · obtain ⟨u,hu,hx,_⟩ := point_entry g x
      exact ⟨u,sub hu,hx.trans (Int.emod_eq_of_lt h.1.le (by omega))⟩
    exact ⟨_,endpt x h₀ h₁ h,rfl⟩
  · intro y h₀ h₁
    by_cases h : 0 < y ∧ y < (p:ℤ)-1
    · obtain ⟨u,hu,hx⟩ := graph_proj g gen y h.1 (by omega)
      exact ⟨u,sub hu,hx⟩
    exact ⟨_,endpt y h₀ h₁ h,rfl⟩
  · have gp : (graph g).card ≤ p := by
      apply card_image_le.trans
      rw [Int.card_Ico]; omega
    have pd : pad.card ≤ 2*H+3 := by
      apply (card_union_le ..).trans
      rw [Int.card_Icc,Int.card_Icc]; omega
    have r := rulers_card p T
    unfold U
    apply (card_union_le ..).trans
    apply (Nat.add_le_add (card_union_le ..) (card_image_le.trans pd)).trans
    apply (Nat.add_le_add (Nat.add_le_add (card_union_le ..) (card_image_le.trans r)) le_rfl).trans
    apply (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add gp (card_image_le.trans r)) le_rfl) le_rfl).trans
    omega
end Sparse
end Pikhurko

/-! ## 5. Integer progressions with bounded carry corrections -/

namespace Pikhurko

namespace Sparse
variable {I : Type}

theorem slopesOn (s : Finset I) :
    ∃ b : I → ℤ, (∀ i ∈ s, 0 < b i) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → b i ≠ b j ∧ (b i - b j) ∣ b j := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1,by simp,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨b,pos,sep⟩ := ih
    let t := ∏ i ∈ s, b i
    have ht : 0 < t := prod_pos pos
    let f := fun i => if i = a then t else b i + t
    have old (i) (hi : i ∈ s) : f i = b i + t :=
      if_neg (fun e : i = a => ha (e ▸ hi))
    have new : f a = t := if_pos rfl
    refine ⟨f,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with h|h
      · rwa [h,new]
      rw [old i h]
      exact add_pos (pos i h) ht
    · intro i hi j hj ne
      rcases mem_insert.mp hi with hi|hi <;> rcases mem_insert.mp hj with hj|hj
      · exact (ne (hi.trans hj.symm)).elim
      · rw [hi,new,old j hj]
        have := pos _ hj
        rw [show t-(b j+t) = -b j by ring,neg_dvd]
        exact ⟨by omega,dvd_add (dvd_refl _) (dvd_prod_of_mem b hj)⟩
      · rw [hj,new,old i hi,add_sub_cancel_right]
        have := pos _ hi
        exact ⟨by omega,dvd_prod_of_mem b hi⟩
      · rw [old i hi,old j hj,add_sub_add_right_eq_sub]
        obtain ⟨h,d⟩ := sep _ hi _ hj ne
        exact ⟨by omega,dvd_add d (d.trans (dvd_prod_of_mem b hj))⟩

structure Palette (I : Type) where
  F : ℤ
  pos : 0 < F
  b : Option I → ℤ
  zero : b none = 0
  step : ∀ i j, i ≠ j → ∃ d e : ℤ, |d| ≤ F ∧ |e| ≤ F ∧
    (b i-b j)*d = F ∧ (b i-b j)*e = b j

theorem factor_bound {x y z F : ℤ} (hx : x ≠ 0) (h : x*y=z) (hz : |z| ≤ F) : |y| ≤ F := by
  rw [← h,abs_mul] at hz
  have h₁ : 1 ≤ |x| := abs_pos.mpr hx
  exact (le_mul_of_one_le_left (abs_nonneg y) h₁).trans hz

theorem palette (I : Type) [Fintype I] : Nonempty (Palette I) := by
  obtain ⟨b,hp,hs⟩ := slopesOn (univ : Finset I)
  let F := ∏ i, b i
  have pos : 0 < F := prod_pos hp
  have bd (i : I) : b i ∣ F := dvd_prod_of_mem b (mem_univ _)
  let a : Option I → ℤ := fun i => i.elim 0 b
  have le (j) : |a j| ≤ F := by
    cases j with
    | none => simpa [a] using pos.le
    | some j => simpa [a,abs_of_pos (hp j (mem_univ _))] using Int.le_of_dvd pos (bd j)
  have dif (i j) (ne : i ≠ j) : a i - a j ≠ 0 ∧ (a i - a j) ∣ F ∧ (a i - a j) ∣ a j := by
    cases i with
    | none =>
      cases j with
      | none => contradiction
      | some j => simp [a,(hp j (mem_univ _)).ne',bd j]
    | some i =>
      cases j with
      | none => simp [a,(hp i (mem_univ _)).ne',bd i]
      | some j =>
        obtain ⟨n,h⟩ := hs _ (mem_univ i) _ (mem_univ j) (fun e => ne (congrArg some e))
        exact ⟨sub_ne_zero.mpr n,h.trans (bd _),h⟩
  refine ⟨⟨F,pos,a,rfl,?_⟩⟩
  intro i j ne
  obtain ⟨n,⟨d,hd⟩,⟨e,he⟩⟩ := dif i j ne
  exact ⟨d,e,factor_bound n hd.symm (abs_of_pos pos).le,factor_bound n he.symm (le j),
    hd.symm,he.symm⟩

def pad (P : Palette I) := P.F + P.F*P.F

theorem pad_pos (P : Palette I) : 0 < pad P := add_pos P.pos (mul_pos P.pos P.pos)

structure Channel (P : Palette I) where
  R : ℤ
  T : ℤ
  inv : ℤ
  pos : 0 < T
  le : T ≤ R
  close : R-T ≤ P.F
  good : P.F * inv ≡ 1 [ZMOD T]

namespace Channel
variable {P : Palette I} (c : Channel P)

def slope (i : Option I) := P.b i * c.inv
def values := Icc (-pad P) (c.R + pad P)
def line (i : Option I) (x : ℤ) := x + c.R*(c.slope i * x)

theorem rp : 0 < c.R := c.pos.trans_le c.le

theorem line_none (x) : c.line none x = x := by simp [line,slope,P.zero]

theorem solve_step (i j : Option I) (h : i ≠ j) :
    ∃ d k : ℤ, |k| ≤ pad P ∧ (c.slope i - c.slope j)*d ≡ 1 [ZMOD c.T] ∧
      (c.slope i - c.slope j)*k ≡ 1 + c.R * c.slope j [ZMOD c.T] := by
  obtain ⟨d,e,hd,he,h₁,h₂⟩ := P.step i j h
  have h₀ : (c.slope i - c.slope j)*d ≡ 1 [ZMOD c.T] := by
    rw [slope,slope,← sub_mul, mul_right_comm, h₁]
    exact c.good
  have h₃ : (c.slope i - c.slope j)*e = c.slope j := by
    rw [slope,slope,← sub_mul,mul_right_comm,h₂]
  refine ⟨d,d+(c.R-c.T)*e,?_,h₀,?_⟩
  · apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr c.le)]
    exact add_le_add hd (mul_le_mul c.close he (abs_nonneg _) P.pos.le)
  · have hm : c.R-c.T ≡ c.R [ZMOD c.T] := Int.modEq_iff_dvd.mpr ⟨1,by ring⟩
    rw [mul_add, mul_left_comm _ (c.R-c.T), h₃]
    exact h₀.add (hm.mul_right _)

theorem line_pair (i j : Option I) (ij : i ≠ j) (z : ℤ) :
    ∃ x ∈ c.values, ∃ y ∈ c.values, c.line i x + c.line j y ≡ z [ZMOD c.R*c.T] := by
  let s := z%c.R
  have s₀ : 0 ≤ s := Int.emod_nonneg _ c.rp.ne'
  have s₁ : s < c.R := Int.emod_lt_of_pos _ c.rp
  obtain ⟨t,ht⟩ : c.R ∣ z-s := Int.modEq_iff_dvd.mp (Int.mod_modEq ..)
  obtain ⟨d,k,hk,inv,cor⟩ := c.solve_step i j ij
  let x₀ := (d*(t-c.slope j*s)) % c.T
  have x₁ : 0 ≤ x₀ := Int.emod_nonneg _ c.pos.ne'
  have x₂ : x₀ < c.R := (Int.emod_lt_of_pos _ c.pos).trans_le c.le
  have eq : (c.slope i - c.slope j)*x₀ ≡ t-c.slope j*s [ZMOD c.T] := by
    refine ((Int.mod_modEq _ _).mul_left _).trans ?_
    rw [← mul_assoc]
    simpa using inv.mul_right (t-c.slope j*s)
  let b : ℤ := if x₀ ≤ s then 0 else 1
  let x := x₀ - k*b
  let y := s+c.R*b-x
  have hxy : x ∈ c.values ∧ y ∈ c.values := by
    obtain ⟨h₀,h₁⟩ := abs_le.mp hk
    have := pad_pos P
    simp only [values,mem_Icc,x,y,b]
    split <;> simp only [mul_zero,mul_one] <;> omega
  have hi : c.slope i*x + c.slope j*y + b ≡ t [ZMOD c.T] := by
    have e := (eq.sub (cor.mul_right b)).add_right (c.slope j*(s+c.R*b)+b)
    convert e using 1 <;> (try unfold y x) <;> ring
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp hi
  refine ⟨x,hxy.1,y,hxy.2,Int.modEq_iff_dvd.mpr ⟨a,?_⟩⟩
  have lo : x+y = s+c.R*b := by unfold y; ring
  unfold line
  linear_combination ht + c.R*ha - lo

theorem line_mod (i : Option I) (x : ℤ) : c.line i x ≡ x [ZMOD c.R] :=
  Int.modEq_iff_dvd.mpr ⟨-(c.slope i*x),by unfold line; ring⟩

theorem high_digit {s z : ℤ} (h : s ≡ z [ZMOD c.R]) :
    ∃ k ∈ Ico (0:ℤ) c.T, s+c.R*k ≡ z [ZMOD c.R*c.T] := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp h
  refine ⟨a%c.T,mem_Ico.mpr ⟨Int.emod_nonneg _ c.pos.ne', Int.emod_lt_of_pos _ c.pos⟩,?_⟩
  have eq : z = s+c.R*a := by omega
  rw [eq]
  exact (Int.mod_modEq a c.T).mul_left'.add_left s

theorem mixed (i : I) (u z : ℤ) :
    ∃ x ∈ c.values, ∃ k ∈ Ico (0:ℤ) c.T,
      u+c.R*k+c.line (some i) x ≡ z [ZMOD c.R*c.T] := by
  let x := (z-u)%c.R
  have hx : x ∈ c.values := by
    have := pad_pos P
    have l : 0 ≤ x := Int.emod_nonneg _ c.rp.ne'
    have r : x < c.R := Int.emod_lt_of_pos _ c.rp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have e : u + c.line (some i) x ≡ z [ZMOD c.R] := by
    simpa using ((c.line_mod (some i) x).trans (Int.mod_modEq _ _)).add_left u
  obtain ⟨k,hk,e'⟩ := c.high_digit e
  exact ⟨x,hx,k,hk,by rwa [add_right_comm]⟩

end Channel
end Sparse
end Pikhurko

/-! ## 6. A single sparse-difference block -/

namespace Pikhurko

namespace Sparse
def diff (A B : Finset ℤ) := (A ×ˢ B).image (fun z => z.1-z.2)

theorem diff_card (A B : Finset ℤ) : (diff A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product ..)

theorem diff_mem {A B : Finset ℤ} {x y} (hx : x ∈ A) (hy : y ∈ B) :
    x-y ∈ diff A B := mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

def covers (D : ℤ) (A B : Finset ℤ) : Prop :=
  ∀ z : ℤ, ∃ x ∈ A, ∃ y ∈ B, x+y ≡ z [ZMOD D]

theorem covers.flip {D : ℤ} {A B} (h : covers D A B) : covers D B A := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h z
  exact ⟨y,hy,x,hx,by rwa [add_comm]⟩

def symSums {α : Type} (f : α → ℤ) (s : Finset α) :=
  (s ×ˢ s).image (fun z => f z.1 + f z.2)

theorem sym_card {α : Type} (f : α → ℤ) (s : Finset α) :
    2*(symSums f s).card ≤ s.card*(s.card+1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symSums]
  | @insert a s ha ih =>
    have sub : symSums f (insert a s) ⊆
        symSums f s ∪ (insert a s).image (fun b => f a + f b) := by
      intro z hz
      obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_image.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hxy
      dsimp only at hx hy ⊢
      rcases mem_insert.mp hx with e|h
      · subst x; exact mem_union_right _ (mem_image_of_mem _ hy)
      rcases mem_insert.mp hy with e|k
      · subst y; exact mem_union_right _ (mem_image.mpr ⟨x,hx,add_comm ..⟩)
      exact mem_union_left _ (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨h,k⟩,rfl⟩)
    have le := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
    rw [card_insert_of_notMem ha] at le ⊢
    nlinarith only [ih,le]

variable {I : Type} {P : Palette I}

structure Gadget (P : Palette I) where
  c : Channel P
  d : Channel P
  rel : c.R = d.R - 1
  U : Finset Plane
  core : Core d.R (pad P) U
  A : ℤ
  B : ℤ
  left : c.R*c.T ∣ B
  right : d.R*d.T ∣ A
  sum : A + B = 1
  cop : IsCoprime (c.R*c.T) (d.R*d.T)

namespace Gadget
variable (G : Gadget P)

def modn := G.c.R * G.c.T * (G.d.R * G.d.T)
def pack (x y : ℤ) := G.A*x + G.B*y
def base (u : Plane) := G.pack u.1 u.2

def L := (G.U ×ˢ Ico (0:ℤ) G.c.T).image
  (fun z => G.pack (z.1.1+G.c.R*z.2) z.1.2)
def R := (G.U ×ˢ Ico (0:ℤ) G.d.T).image
  (fun z => G.pack (G.d.R-z.1.1) (G.d.R-z.1.2+G.d.R*z.2))
def O (i : I) := (G.c.values ×ˢ G.d.values).image
  (fun z => G.pack (G.c.line (some i) z.1) (G.d.line (some i) z.2))

theorem memL {u : Plane} (hu : u ∈ G.U) {k : ℤ} (hk : k ∈ Ico (0:ℤ) G.c.T) :
    G.pack (u.1+G.c.R*k) u.2 ∈ G.L :=
  mem_image.mpr ⟨(u,k),mem_product.mpr ⟨hu,hk⟩,rfl⟩

theorem memR {u : Plane} (hu : u ∈ G.U) {k : ℤ} (hk : k ∈ Ico (0:ℤ) G.d.T) :
    G.pack (G.d.R-u.1) (G.d.R-u.2+G.d.R*k) ∈ G.R :=
  mem_image.mpr ⟨(u,k),mem_product.mpr ⟨hu,hk⟩,rfl⟩

theorem memO (i : I) {x y : ℤ} (hx : x ∈ G.c.values) (hy : y ∈ G.d.values) :
    G.pack (G.c.line (some i) x) (G.d.line (some i) y) ∈ G.O i :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem packed {x y x' y' z : ℤ}
    (h₁ : x+x' ≡ z [ZMOD G.c.R*G.c.T]) (h₂ : y+y' ≡ z [ZMOD G.d.R*G.d.T]) :
    G.pack x y + G.pack x' y' ≡ z [ZMOD G.modn] := by
  rw [Int.modEq_iff_dvd]
  have eq : z-(G.pack x y+G.pack x' y') = G.A*(z-(x+x')) + G.B*(z-(y+y')) := by
    unfold pack
    linear_combination -z * G.sum
  rw [eq]
  exact G.cop.mul_dvd
    (dvd_add (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h₁) _) (dvd_mul_of_dvd_left G.left _))
    (dvd_add (dvd_mul_of_dvd_left G.right _) (dvd_mul_of_dvd_right (Int.modEq_iff_dvd.mp h₂) _))

theorem LR : covers G.modn G.L G.R := by
  intro z
  obtain ⟨u,hu,v,hv,huv,hvu⟩ := G.core.complete (z-G.d.R) (z-G.d.R)
  rw [← G.rel] at huv
  obtain ⟨k,hk,ek⟩ := G.c.high_digit (huv.add_right G.d.R)
  obtain ⟨l,hl,el⟩ := G.d.high_digit (hvu.add_right G.d.R)
  refine ⟨_,G.memL hu hk,_,G.memR hv hl,G.packed ?_ ?_⟩
  · convert ek using 1 <;> ring
  · convert el using 1 <;> ring

theorem LO (i : I) : covers G.modn G.L (G.O i) := by
  intro z
  obtain ⟨a,ha,y,hy,eq⟩ := G.d.line_pair none (some i) (by simp) z
  rw [G.d.line_none] at eq
  obtain ⟨u,hu,e⟩ := G.core.snd a (mem_Icc.mp ha).1 (mem_Icc.mp ha).2
  obtain ⟨x,hx,k,hk,h⟩ := G.c.mixed i u.1 z
  exact ⟨_,G.memL hu hk,_,G.memO i hx hy,G.packed h (by rwa [e])⟩

theorem RO (i : I) : covers G.modn G.R (G.O i) := by
  intro z
  obtain ⟨a,ha,x,hx,eq⟩ := G.c.line_pair none (some i) (by simp) z
  rw [G.c.line_none] at eq
  obtain ⟨lo,hi⟩ := mem_Icc.mp ha
  have := G.rel
  obtain ⟨u,hu,e⟩ := G.core.fst (G.d.R-a) (by omega) (by omega)
  obtain ⟨y,hy,k,hk,h⟩ := G.d.mixed i (G.d.R-u.2) z
  exact ⟨_,G.memR hu hk,_,G.memO i hx hy,G.packed (by rwa [e,sub_sub_cancel]) h⟩

theorem OO (i j : I) (h : i ≠ j) : covers G.modn (G.O i) (G.O j) := by
  intro z
  have ne : some i ≠ some j := mt Option.some.inj h
  obtain ⟨x,hx,x',hx',hx₀⟩ := G.c.line_pair _ _ ne z
  obtain ⟨y,hy,y',hy',hy₀⟩ := G.d.line_pair _ _ ne z
  exact ⟨_,G.memO i hx hy,_,G.memO j hx' hy',G.packed hx₀ hy₀⟩

variable [DecidableEq I]

def labels (a b i : I) := if i = a then G.L else if i = b then G.R else G.O i

theorem cross (a b i j : I) (h : i ≠ j) :
    covers G.modn (G.labels a b i) (G.labels a b j) := by
  unfold labels

  by_cases ia : i = a
  · have ja : j ≠ a := fun e => h (ia.trans e.symm)
    rw [if_pos ia, if_neg ja]
    split
    · exact G.LR
    · exact G.LO _
  rw [if_neg ia]
  by_cases ib : i = b
  · have jb : j ≠ b := fun e => h (ib.trans e.symm)
    rw [if_pos ib,if_neg jb]
    split
    · exact G.LR.flip
    · exact G.RO _
  rw [if_neg ib]
  split
  · exact (G.LO _).flip
  split
  · exact (G.RO _).flip
  exact G.OO _ _ h

omit [DecidableEq I] in
theorem minusLR : (diff G.L G.R).card ≤
    (symSums G.base G.U).card * (G.c.T.toNat * G.d.T.toNat) := by
  let T := Ico (0:ℤ) G.c.T ×ˢ Ico (0:ℤ) G.d.T
  let f := fun w : ℤ × (ℤ × ℤ) => w.1 + G.A * (G.c.R*w.2.1-G.d.R) -
    G.B*(G.d.R+G.d.R*w.2.2)
  have sub : diff G.L G.R ⊆ (symSums G.base G.U ×ˢ T).image f := by
    intro z hz
    obtain ⟨⟨b,d⟩,hbd,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    dsimp only at hb hd ⊢
    obtain ⟨⟨u,k⟩,h₁,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨v,l⟩,h₂,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hk⟩ := mem_product.mp h₁
    obtain ⟨hv,hl⟩ := mem_product.mp h₂
    have hm : G.base u + G.base v ∈ symSums G.base G.U :=
      mem_image.mpr ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,rfl⟩
    refine mem_image.mpr ⟨(G.base u + G.base v,k,l),mem_product.mpr
      ⟨hm,mem_product.mpr ⟨hk,hl⟩⟩,?_⟩
    dsimp only [f,base,pack]
    ring
  exact (card_le_card sub).trans (card_image_le.trans (by simp [T,card_product,Int.card_Ico]))

omit [DecidableEq I] in
theorem minusLL : (diff G.L G.L).card ≤
    (G.U.card * G.U.card) * (2*G.c.T.toNat+1) := by
  let T := Icc (-G.c.T) G.c.T
  let f := fun w : (Plane × Plane) × ℤ => G.base w.1.1 - G.base w.1.2 + G.A * G.c.R * w.2
  have sub : diff G.L G.L ⊆ ((G.U ×ˢ G.U) ×ˢ T).image f := by
    intro z hz
    obtain ⟨⟨b,d⟩,hbd,rfl⟩ := mem_image.mp hz
    obtain ⟨hb,hd⟩ := mem_product.mp hbd
    dsimp only at hb hd ⊢
    obtain ⟨⟨u,k⟩,h₁,rfl⟩ := mem_image.mp hb
    obtain ⟨⟨v,l⟩,h₂,rfl⟩ := mem_image.mp hd
    obtain ⟨hu,hk⟩ := mem_product.mp h₁
    obtain ⟨hv,hl⟩ := mem_product.mp h₂
    have hm : k-l ∈ T := by
      have kl : 0 ≤ k ∧ k < G.c.T := mem_Ico.mp hk
      have ll : 0 ≤ l ∧ l < G.c.T := mem_Ico.mp hl
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    refine mem_image.mpr ⟨((u,v),k-l),mem_product.mpr
      ⟨mem_product.mpr ⟨hu,hv⟩,hm⟩,?_⟩
    dsimp only [f,base,pack]
    ring
  apply (card_le_card sub).trans
  apply card_image_le.trans
  rw [card_product,card_product]
  apply Nat.mul_le_mul_left
  unfold T; rw [Int.card_Icc]; omega

structure Budget (M : ℕ) : Prop where
  large : 4 ≤ M
  u : G.U.card ≤ M
  t : G.c.T.toNat ≤ M
  s : G.d.T.toNat ≤ M
  v : G.c.values.card ≤ M
  w : G.d.values.card ≤ M

theorem card_labels {M : ℕ} (h : G.Budget M) (a b i : I) :
    (G.labels a b i).card ≤ M*M := by
  unfold labels
  split
  · apply card_image_le.trans
    rw [card_product,Int.card_Ico,sub_zero]
    exact Nat.mul_le_mul h.u h.t
  split
  · apply card_image_le.trans
    rw [card_product,Int.card_Ico,sub_zero]
    exact Nat.mul_le_mul h.u h.s
  apply card_image_le.trans
  rw [card_product]
  exact Nat.mul_le_mul h.v h.w

theorem special {M : ℕ} (h : G.Budget M) (a b : I) :
    4 * (diff (G.labels a b a) (G.labels a b b)).card ≤ 3 * ((M*M)*(M*M)) := by
  have hm := h.large
  by_cases ab : b = a
  · subst b
    simp only [labels, if_true]
    have bd := G.minusLL.trans (Nat.mul_le_mul (Nat.mul_le_mul h.u h.u)
      (show 2*G.c.T.toNat+1 ≤ 2*M+1 by have := h.t; omega))
    have le : 4*(2*M+1) ≤ 3*(M*M) := by nlinarith
    apply (Nat.mul_le_mul_left 4 bd).trans
    nlinarith only [Nat.mul_le_mul_left (M*M) le]
  simp only [labels, if_true, if_neg ab]
  have bd := G.minusLR.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul h.t h.s))
  have u := h.u
  have le : 4*(symSums G.base G.U).card ≤ 3*(M*M) := by
    nlinarith [sym_card G.base G.U,Nat.mul_le_mul u (Nat.add_le_add_right u 1)]
  apply (Nat.mul_le_mul_left 4 bd).trans
  nlinarith only [Nat.mul_le_mul_right (M*M) le]
end Gadget
end Sparse
end Pikhurko

/-! ## 7. Products and the simultaneous sparse family -/

namespace Pikhurko

namespace Sparse
variable {I : Type} (P : Palette I)

theorem coprime_prime {p : ℕ} (hp : p.Prime) {x : ℤ} (h : 0 < x) (hx : x < p) :
    IsCoprime x (p:ℤ) := by
  have hc := Nat.coprime_of_lt_prime (show x.toNat ≠ 0 by omega)
    (show x.toNat < p by omega) hp
  simpa [Int.toNat_of_nonneg h.le] using Nat.isCoprime_iff_coprime.mpr hc.symm

theorem build_gadget {p T : ℕ} (hp : p.Prime) (h : P.F+2 < (p:ℤ)) (ht : 0 < T) :
    ∃ G : Gadget P, G.Budget (p + 2*(T+p/T+(pad P).toNat+5)) ∧
      ((p:ℤ)-P.F-2)^4 ≤ G.modn := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := (p:ℤ)-1 - ((p:ℤ)-2)%P.F
  have fp := P.pos
  have lo := Int.emod_nonneg ((p:ℤ)-2) fp.ne'
  have hi := Int.emod_lt_of_pos ((p:ℤ)-2) fp
  have hb : (p:ℤ)-P.F-2 ≤ s ∧ s ≤ (p:ℤ)-1 ∧ (p:ℤ)-1-s ≤ P.F := by
    dsimp [s]; omega
  have sp : 0 < s := by omega
  have sc : IsCoprime P.F s := by
    apply IsCoprime.symm
    apply coprimeOfOne
    rw [Int.modEq_iff_dvd]
    have d := Int.modEq_iff_dvd.mp (Int.mod_modEq ((p:ℤ)-2) P.F)
    rw [show 1-s = -(((p:ℤ)-2) - ((p:ℤ)-2)%P.F) by unfold s; ring]
    exact dvd_neg.mpr d
  obtain ⟨k,hk⟩ := invMod sc
  obtain ⟨l,hl⟩ := invMod (coprime_prime hp fp (by omega))
  let c : Channel P := ⟨(p:ℤ)-1,s,k,sp,hb.2.1,hb.2.2,hk⟩
  let d : Channel P := ⟨p,p,l,by omega,le_rfl,by omega,hl⟩
  have cp : IsCoprime ((p:ℤ)-1) (p:ℤ) := coprime_prime hp (by omega) (by omega)
  have sq := coprime_prime hp sp (by omega)
  have cop : IsCoprime (c.R*c.T) (d.R*d.T) := (cp.mul_left sq).mul_right (cp.mul_left sq)
  obtain ⟨a,b,ab⟩ := cop
  obtain ⟨U,hu,hcard⟩ := core_exists p T (pad P).toNat ht
  have np := pad_pos P
  have div_nonneg : (0:ℤ) ≤ (p:ℤ) / T := Int.ediv_nonneg (by positivity) (by positivity)
  rw [Int.toNat_of_nonneg np.le] at hu
  let G : Gadget P := ⟨c,d,rfl,U,hu,b*(d.R*d.T),a*(c.R*c.T),
    dvd_mul_left _ _,dvd_mul_left _ _,by rwa [add_comm],(cp.mul_left sq).mul_right (cp.mul_left sq)⟩
  refine ⟨G,⟨by omega, hcard, ?_, ?_, ?_, ?_⟩,?_⟩
  · change s.toNat ≤ _; omega
  · change (p:ℤ).toNat ≤ _; omega
  · change (Icc (-pad P) ((p:ℤ)-1+pad P)).card ≤ _
    rw [Int.card_Icc]; omega
  · change (Icc (-pad P) ((p:ℤ)+pad P)).card ≤ _
    rw [Int.card_Icc]; omega
  · change ((p:ℤ)-P.F-2)^4 ≤ ((p:ℤ)-1)*s*((p:ℤ)*p)
    let v := (p:ℤ)-P.F-2
    have hv : 0 ≤ v := by unfold v; omega
    have vl : v ≤ (p:ℤ)-1 := by unfold v; omega
    have vp : v ≤ (p:ℤ) := by omega
    rw [show ((p:ℤ)-P.F-2)^4 = v*v*(v*v) by unfold v; ring]
    exact mul_le_mul (mul_le_mul vl hb.1 hv (by omega))
      (mul_le_mul vp vp hv (by omega)) (mul_nonneg hv hv) (mul_nonneg (by omega) sp.le)

/-- Every ordered pair, including a diagonal pair, can be singled out
for a difference discount, while every two different labels add onto
the entire cyclic group. The modulus and bounds work for all choices. -/
theorem big_block (I : Type) [Fintype I] (K N : ℕ) :
    ∃ M L D : ℕ, 0 < M ∧ 0 < L ∧ N ≤ L ∧ L^4 ≤ D ∧ K*M ≤ (K+1)*L ∧
      ∀ a b : I, ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M*M) ∧
        (∀ i j, i ≠ j → covers D (A i) (A j)) ∧
        4 * (diff (A a) (A b)).card ≤ 3 * ((M*M)*(M*M)) := by
  classical
  obtain ⟨P⟩ := palette I
  let T := 4*(K+1)
  let B := P.F.toNat + 2
  let C := T + (pad P).toNat + 5
  obtain ⟨p,large,hp⟩ := Nat.exists_infinite_primes (N+B+1+4*K*C+2*(K+1)*B)
  have fp := P.pos
  have bound : P.F+2 < (p:ℤ) := by unfold B at large; omega
  obtain ⟨G,hM,hD⟩ := build_gadget P hp bound (show 0 < T by dsimp [T]; omega)
  let M := p + 2*(T+p/T+(pad P).toNat+5)
  let L := p-B
  have ll : 0 < L := by unfold L; omega
  have ll' : (L:ℤ) = (p:ℤ)-P.F-2 := by unfold L; unfold B at *; omega
  refine ⟨M,L,G.modn.toNat,by unfold M; omega,ll,by unfold L; omega,?_,?_,?_⟩
  · rw [← ll'] at hD
    have hn : 0 ≤ G.modn := (by positivity : (0:ℤ) ≤ (L:ℤ)^4).trans hD
    rw [← Int.toNat_of_nonneg hn] at hD
    exact_mod_cast hD
  · have t : T * (p/T) ≤ p := Nat.mul_div_le _ _
    have pd : 4*K*(p/T) ≤ p := (Nat.mul_le_mul_right _ (by dsimp [T]; omega : 4*K ≤ T)).trans t
    have pe : L+B=p := Nat.sub_add_cancel (by omega)
    have me : M = p + 2*(C + p/T) := by dsimp [M,C]; omega
    rw [me]
    nlinarith only [pd, large, Nat.zero_le N, pe, congrArg (fun x => K*x) pe]
  · intro a b
    have hn : 0 ≤ G.modn := (by positivity : (0:ℤ) ≤ ((p:ℤ)-P.F-2)^4).trans hD
    exact ⟨G.labels a b,G.card_labels hM a b,by rw [Int.toNat_of_nonneg hn]; exact G.cross a b,
      G.special hM a b⟩

def mix (D : ℕ) (A B : Finset ℤ) :=
  (A ×ˢ B).image fun z => z.1 + (D:ℤ)*z.2

theorem mem_mix {D : ℕ} {A B : Finset ℤ} {x y : ℤ} (hx : x ∈ A) (hy : y ∈ B) :
    x+(D:ℤ)*y ∈ mix D A B :=
  mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩

theorem mix_card (D : ℕ) (A B : Finset ℤ) : (mix D A B).card ≤ A.card * B.card :=
  card_image_le.trans_eq (card_product ..)

theorem mix_cover {D E : ℕ} {A B A' B' : Finset ℤ}
    (h : covers D A A') (k : covers E B B') :
    covers ((D*E : ℕ):ℤ) (mix D A B) (mix D A' B') := by
  intro z
  obtain ⟨x,hx,x',hx',e⟩ := h z
  obtain ⟨t,ht⟩ := Int.modEq_iff_dvd.mp e
  obtain ⟨y,hy,y',hy',f⟩ := k t
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp f
  refine ⟨_,mem_mix hx hy,_,mem_mix hx' hy',Int.modEq_iff_dvd.mpr ⟨b,?_⟩⟩
  push_cast
  linear_combination ht + (D:ℤ) * hb

theorem mix_diff (D : ℕ) (A B A' B' : Finset ℤ) :
    (diff (mix D A B) (mix D A' B')).card ≤ (diff A A').card * (diff B B').card := by
  apply le_trans _ (mix_card D (diff A A') (diff B B'))
  apply card_le_card
  intro z hz
  obtain ⟨⟨s,t⟩,hst,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,ht⟩ := mem_product.mp hst
  dsimp only at hs ht ⊢
  obtain ⟨⟨x,y⟩,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨⟨u,v⟩,hu,rfl⟩ := mem_image.mp ht
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp hu
  dsimp only at hx hy hu hv ⊢
  rw [show x+D*y-(u+D*v) = x-u+(D:ℤ)*(y-v) by ring]
  exact mem_mix (diff_mem hx hu) (diff_mem hy hv)

def BlockBound (I : Type) (D M : ℕ) (s : Finset (I × I)) : Prop :=
  ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M) ∧
    (∀ i j, i ≠ j → covers D (A i) (A j)) ∧
    ∀ z ∈ s, 4 * (diff (A z.1) (A z.2)).card ≤ 3 * (M*M)

theorem stock_one {D M : ℕ}
    (h : ∀ a b : I, ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M) ∧
      (∀ i j, i ≠ j → covers D (A i) (A j)) ∧
        4 * (diff (A a) (A b)).card ≤ 3 * (M*M)) (s : Finset (I × I)) :
    BlockBound I (D^s.card) (M^s.card) s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [card_empty,pow_zero]
    refine ⟨fun _ => {0},by simp,?_,by simp⟩
    intro i j _ z
    exact ⟨0,by simp,0,by simp,by simp [Int.ModEq]⟩
  | @insert z s hz ih =>
    obtain ⟨A,hA,cA,dA⟩ := h z.1 z.2
    obtain ⟨B,hB,cB,dB⟩ := ih
    rw [card_insert_of_notMem hz,pow_succ',pow_succ']
    refine ⟨fun i => mix D (A i) (B i), fun i =>
      (mix_card ..).trans (Nat.mul_le_mul (hA _) (hB _)),
      fun i j he => mix_cover (D := D) (E := D^s.card) (cA _ _ he) (cB _ _ he), ?_⟩
    intro w hw
    apply (Nat.mul_le_mul_left 4 (mix_diff D (A w.1) (B w.1) (A w.2) (B w.2))).trans
    rcases mem_insert.mp hw with eq | hs
    · subst w
      have db := (diff_card (B z.1) (B z.2)).trans (Nat.mul_le_mul (hB _) (hB _))
      nlinarith only [Nat.mul_le_mul dA db]
    · have da := (diff_card (A w.1) (A w.2)).trans (Nat.mul_le_mul (hA _) (hA _))
      nlinarith only [Nat.mul_le_mul da (dB w hs)]

theorem repeat_stock [Fintype I] {D M : ℕ}
    (h : BlockBound I D M univ) (k : ℕ) :
    ∃ A : I → Finset ℤ, (∀ i, (A i).card ≤ M^k) ∧
      (∀ i j, i ≠ j → covers ((D^k:ℕ):ℤ) (A i) (A j)) ∧
      ∀ i j, 4^k * (diff (A i) (A j)).card ≤ 3^k * (M^k*M^k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine ⟨fun _ => {0},by simp,?_,?_⟩
    · intro i j _ z
      exact ⟨0,by simp,0,by simp,by simp [Int.ModEq]⟩
    · simp [diff]
  | succ k ih =>
    obtain ⟨A,hA,cA,dA⟩ := h
    obtain ⟨B,hB,cB,dB⟩ := ih
    simp only [pow_succ']
    refine ⟨fun i => mix D (A i) (B i), fun i =>
      (mix_card ..).trans (Nat.mul_le_mul (hA _) (hB _)),
      fun i j he => mix_cover (D := D) (E := D^k) (cA _ _ he) (cB _ _ he), ?_⟩
    intro i j
    apply (Nat.mul_le_mul_left _ (mix_diff D (A i) (B i) (A j) (B j))).trans
    nlinarith only [Nat.mul_le_mul (dA (i,j) (mem_univ _)) (dB i j)]

theorem growth {M L H : ℕ} (bound : H*M ≤ (H+1)*L)
    (e : ℕ) (he : e ≤ H) :
    (H-e)*M^e ≤ H*L^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have ih' := ih (by omega)
    have h : (H-(e+1))*M ≤ (H-e)*L := by
      have t : L*(H-(e+1)) ≤ L*H := Nat.mul_le_mul_left _ (by omega)
      have r : (H-(e+1))+1 = H-e := by omega
      have h₁ := Nat.mul_le_mul_left (H-(e+1)) bound
      apply le_of_mul_le_mul_left _ (show 0 < H by omega)
      nlinarith only [h₁,t,congrArg (fun x => H*x*L) r]
    rw [pow_succ,pow_succ]
    nlinarith only [Nat.mul_le_mul_right (M^e) h, Nat.mul_le_mul_right L ih']

theorem growth_ratio {M L K e : ℕ} (ep : 0 < e)
    (bound : ((K+1)*e)*M ≤ ((K+1)*e+1)*L) :
    K*M^e ≤ (K+1)*L^e := by
  have z := growth bound e (by nlinarith)
  rw [show (K+1)*e-e = K*e by rw [add_mul,one_mul,Nat.add_sub_cancel]] at z
  apply le_of_mul_le_mul_left _ ep
  nlinarith only [z]

theorem discount (k : ℕ) : (k+3)*3^k ≤ 3*4^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ,pow_succ]
    nlinarith only [ih,Nat.zero_le (k*3^k)]

theorem save {k K M L x : ℕ} (h : 4^k * x ≤ 3^k * (M*M))
    (hm : M ≤ 2*L) (hk : 12*K ≤ k) : K*x ≤ L^2 := by
  have d : (4*K)*3^k ≤ 4^k := by
    have b : 12*K*3^k ≤ (k+3)*3^k := Nat.mul_le_mul_right _ (by omega)
    linarith [discount k]
  have b := h.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul hm hm))
  apply le_of_mul_le_mul_left _ (show 0 < 4^k by positivity)
  nlinarith only [Nat.mul_le_mul_left K b, Nat.mul_le_mul_right (L^2) d]

theorem family (I : Type) [Fintype I] [Nonempty I] (K N : ℕ) (hk : 0 < K) :
    ∃ L : ℕ, 0 < L ∧ N ≤ L ∧ ∃ A : I → Finset ℤ,
      (∀ i, K*(A i).card ≤ (K+1)*L) ∧
      (∀ i j, i ≠ j → covers ((L^2:ℕ):ℤ) (A i) (A j)) ∧
      ∀ i j, K*(diff (A i) (A j)).card ≤ L^2 := by
  let s := (univ : Finset (I×I)).card
  have sp : 0 < s := card_pos.mpr univ_nonempty
  let k := 6*K
  have kp : 0 < k := by unfold k; omega
  let e := 4*(s*k)
  have ep : 0 < e := by unfold e; positivity
  obtain ⟨M,L,D,mp,lp,bL,ld,km,h⟩ := big_block I ((K+1)*e) N
  have one : BlockBound I (D^s) ((M*M)^s) univ := stock_one h _
  obtain ⟨A,hA,cover,diff₀⟩ := repeat_stock one (k*2)
  let Z := D^(s*k)
  have dp : 0 < D := (show 0 < L^4 by positivity).trans_le ld
  have zp : 0 < Z := by unfold Z; positivity
  have le : L^e ≤ Z := by
    unfold e Z
    rw [pow_mul]
    exact Nat.pow_le_pow_left ld _
  have nle : N ≤ Z :=
    bL.trans ((le_self_pow₀ (by omega : 1 ≤ L) ep.ne').trans le)
  have me : ((M*M)^s)^(k*2) = M^e := by
    rw [← pow_two,← pow_mul,← pow_mul]
    congr 1
    unfold e
    ring
  have de : (D^s)^(k*2) = Z^2 := by
    unfold Z
    rw [← pow_mul,← pow_mul,← mul_assoc s k 2]
  have ratio := (growth_ratio ep km).trans (Nat.mul_le_mul_left (K+1) le)
  have cheap : M^e ≤ 2*Z := by
    apply le_of_mul_le_mul_left _ hk
    nlinarith only [ratio,Nat.mul_le_mul_right Z (show K+1 ≤ 2*K by omega)]
  refine ⟨Z,zp,nle,A,fun i => ?_,?_,?_⟩
  · apply le_trans (Nat.mul_le_mul_left _ (hA i))
    rwa [me]
  · rw [de] at cover
    exact cover
  · intro i j
    have d := diff₀ i j
    rw [me] at d
    exact save d cheap (by unfold k; omega)
end Sparse
end Pikhurko

/-! ## 8. Translations and compatible representatives -/

namespace Pikhurko

namespace Routes
open Sparse

theorem balance {B G : Type} [AddCommGroup B] [Fintype B] [AddCommGroup G]
    [Fintype G] [DecidableEq G] (f : B → G) (S : Finset G)
    (shift : ∀ t, ∃ d, ∀ b, f (b+d) = f b + t) :
    Fintype.card G * (∑ b, if f b ∈ S then 1 else 0 : ℕ) = Fintype.card B * S.card := by
  let count := fun a : G => if a ∈ S then (1:ℕ) else 0
  have const (t : G) : ∑ b, count (f b+t) = ∑ b, count (f b) := by
    obtain ⟨d,hd⟩ := shift t
    simpa only [Equiv.coe_addRight,hd] using Equiv.sum_comp (Equiv.addRight d) (fun b => count (f b))
  have each (b : B) : ∑ t : G, count (f b + t) = S.card := by
    have eq : ∑ t, count t = S.card := by simp [count]
    exact (Equiv.sum_comp (Equiv.addLeft (f b)) count).trans eq
  calc
    _ = ∑ _ : G, ∑ b, count (f b) := by simp [count]
    _ = ∑ t : G, ∑ b, count (f b+t) := sum_congr rfl fun t _ => (const t).symm
    _ = _ := by rw [sum_comm]; simp [each]

variable {I : Type} [DecidableEq I] {Q : ℕ} [NeZero Q]
abbrev Quad (I : Type) := (I × I) × (I × I)
def clash (p : Quad I) : Prop := p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.1.2 ∧
  p.2.2 ≠ p.1.1 ∧ p.2 ≠ p.1

def phase (p : Quad I) (z : ℤ × ℤ) (b : I → ZMod Q) :=
  (z.1 : ZMod Q) + b p.1.1 - (z.2 + b p.1.2) - (b p.2.1 - b p.2.2)

omit [NeZero Q] in
theorem shift_phase {p : Quad I} (h : clash p) (z : ℤ × ℤ) (t : ZMod Q) :
    ∃ d : I → ZMod Q, ∀ b, phase p z (b+d) = phase p z b + t := by
  obtain ⟨ij,kj,li,ne⟩ := h
  by_cases ki : p.2.1 = p.1.1
  · have lj : p.2.2 ≠ p.1.2 := fun e => ne (Prod.ext ki e)
    refine ⟨Pi.single p.1.2 (-t),fun b => ?_⟩
    simp only [phase,Pi.add_apply,Pi.single_apply,if_neg ij,if_neg lj,if_neg kj,if_true]
    ring
  refine ⟨Pi.single p.1.1 t,fun b => ?_⟩
  simp only [phase,Pi.add_apply,Pi.single_apply,if_neg ij.symm,if_neg li,if_neg ki,if_true]
  ring

variable [Fintype I]
def casesOf (I : Type) [Fintype I] : Finset (Quad I) := by
  classical
  exact univ.filter clash

def targets (Q : ℕ) (A : I → Finset ℤ) (p : Quad I) :=
  (diff (A p.2.1) (A p.2.2)).image (fun z : ℤ => (z:ZMod Q))

def hit (A : I → Finset ℤ) (p : Quad I) (b : I → ZMod Q) :=
  (A p.1.1 ×ˢ A p.1.2).filter fun z => phase p z b ∈ targets Q A p

def residue (p : Quad I) (b : I → ZMod Q) (z : ℤ × ℤ) :=
  (((z.1:ZMod Q) + b p.1.1 + ((z.2:ZMod Q)+b p.1.2)).val:ℤ)

def rejected (A : I → Finset ℤ) (b : I → ZMod Q) :=
  (casesOf I).biUnion fun p => (hit A p b).image (residue p b)

omit [DecidableEq I] [NeZero Q] in
theorem reject_card (A : I → Finset ℤ) (b : I → ZMod Q) :
    (rejected A b).card ≤ ∑ p ∈ casesOf I, (hit A p b).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem hit_count (A : I → Finset ℤ) {p : Quad I} (h : clash p) :
    Q * ∑ b : I → ZMod Q, (hit A p b).card =
      ((A p.1.1).card*(A p.1.2).card) *
        (Fintype.card (I → ZMod Q) * (targets Q A p).card) := by
  simp only [hit,card_filter]
  rw [sum_comm, mul_sum]
  have eq (z : ℤ × ℤ) := balance (phase p z) (targets Q A p) (shift_phase h z)
  simp only [ZMod.card] at eq
  simp only [eq,sum_const,smul_eq_mul,card_product]

theorem average (A : I → Finset ℤ) (K H : ℕ) (qpos : 0 < Q) (kpos : 0 < K)
    (hk : 4 * H * (casesOf I).card ≤ K)
    (hc : ∀ i j, (A i).card*(A j).card ≤ 4*Q)
    (hd : ∀ i j, K * (diff (A i) (A j)).card ≤ Q) :
    ∃ b : I → ZMod Q, H * (rejected A b).card ≤ Q := by
  let N := Fintype.card (I → ZMod Q)
  have per (p : Quad I) (hp : p ∈ casesOf I) :
      K * (∑ b : I → ZMod Q, (hit A p b).card) ≤ 4*N*Q := by
    have cp : clash p := by simpa [casesOf] using hp
    have bd : K*(targets Q A p).card ≤ Q :=
      (Nat.mul_le_mul_left K card_image_le).trans (hd _ _)
    apply le_of_mul_le_mul_left _ qpos
    rw [mul_left_comm, hit_count A cp]
    have b := Nat.mul_le_mul (hc p.1.1 p.1.2) bd
    dsimp only [N]
    nlinarith only [Nat.mul_le_mul_left (Fintype.card (I → ZMod Q)) b]
  have total : K * (∑ b : I → ZMod Q, (rejected A b).card) ≤ (casesOf I).card*(4*N*Q) := by
    apply (Nat.mul_le_mul_left _ (sum_le_sum fun b _ => reject_card A b)).trans
    rw [sum_comm,mul_sum]
    simpa only [sum_const,smul_eq_mul] using sum_le_sum per
  have goal : ∑ b : I → ZMod Q, H * (rejected A b).card ≤ ∑ _ : I → ZMod Q, Q := by
    rw [← mul_sum,sum_const,card_univ,smul_eq_mul]
    apply le_of_mul_le_mul_left _ kpos
    change _ ≤ K*(N*Q)
    nlinarith only [Nat.mul_le_mul_left H total,Nat.mul_le_mul_right (N*Q) hk]
  obtain ⟨b,_,hb⟩ := exists_le_of_sum_le univ_nonempty goal
  exact ⟨b,hb⟩

def shift (b : I → ZMod Q) (i : I) (x : ℤ) := (((x:ZMod Q) + b i).val:ℤ)
def moved (A : I → Finset ℤ) (b : I → ZMod Q) (i : I) := (A i).image (shift b i)

omit [Fintype I] [DecidableEq I] in
theorem shift_cast (b : I → ZMod Q) (i : I) (x : ℤ) :
    (shift b i x : ZMod Q) = (x:ZMod Q)+b i := by simp [shift]

omit [Fintype I] [DecidableEq I] in
theorem moved_bounds {A : I → Finset ℤ} {b : I → ZMod Q} {i x}
    (h : x ∈ moved A b i) : 0 ≤ x ∧ x < (Q:ℤ) := by
  obtain ⟨y,_,rfl⟩ := mem_image.mp h
  exact ⟨Int.natCast_nonneg _,by unfold shift; exact_mod_cast ZMod.val_lt _⟩

omit [Fintype I] [DecidableEq I] in
theorem moved_covers {A : I → Finset ℤ} {i j : I} (b : I → ZMod Q)
    (h : covers Q (A i) (A j)) : covers Q (moved A b i) (moved A b j) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h (z - ((b i).val:ℤ) - (b j).val)
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_add,Int.cast_sub,Int.cast_sub,
    Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val] at he
  refine ⟨_,mem_image_of_mem (shift b i) hx,_,mem_image_of_mem (shift b j) hy,?_⟩
  rw [← ZMod.intCast_eq_intCast_iff,Int.cast_add,shift_cast,shift_cast]
  linear_combination he

omit [DecidableEq I] in
theorem forbid {A : I → Finset ℤ} {b : I → ZMod Q} {i j k l : I} {x y u v : ℤ}
    (h : clash ((i,j),(k,l))) (hx : x ∈ moved A b i) (hy : y ∈ moved A b j)
    (hu : u ∈ moved A b k) (hv : v ∈ moved A b l)
    (eq : x-y ≡ u-v [ZMOD (Q:ℤ)]) :
    (x+y)%(Q:ℤ) ∈ rejected A b := by
  obtain ⟨x',hx',rfl⟩ := mem_image.mp hx
  obtain ⟨y',hy',rfl⟩ := mem_image.mp hy
  obtain ⟨u',hu',rfl⟩ := mem_image.mp hu
  obtain ⟨v',hv',rfl⟩ := mem_image.mp hv
  let p : Quad I := ((i,j),(k,l))
  have hp : p ∈ casesOf I := by simpa [casesOf,p] using h
  have e : phase p (x',y') b = ((u'-v':ℤ):ZMod Q) := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_sub, Int.cast_sub,
      shift_cast,shift_cast,shift_cast,shift_cast] at eq
    dsimp only [phase,p]
    rw [Int.cast_sub]
    linear_combination eq
  have hh : (x',y') ∈ hit A p b :=
    mem_filter.mpr ⟨mem_product.mpr ⟨hx',hy'⟩,by
      rw [e]
      exact mem_image_of_mem (fun x : ℤ => (x:ZMod Q)) (diff_mem hu' hv')⟩
  refine mem_biUnion.mpr ⟨p,hp,mem_image.mpr ⟨(x',y'),hh,?_⟩⟩
  rw [← ZMod.val_intCast,Int.cast_add,shift_cast,shift_cast]
  rfl

structure Safe (n Q : ℕ) where
  S : Fin n → Finset ℤ
  bad : Finset ℤ
  bounds : ∀ i, ∀ x ∈ S i, 0 ≤ x ∧ x < (Q:ℤ)
  sums : ∀ i j, i ≠ j → covers Q (S i) (S j)
  unique : ∀ i j k l, i ≠ j → k ≠ j → l ≠ i →
    ∀ x ∈ S i, ∀ y ∈ S j, ∀ u ∈ S k, ∀ v ∈ S l,
    (x+y)%(Q:ℤ) ∉ bad → x-y ≡ u-v [ZMOD (Q:ℤ)] → (k,l) = (i,j)

theorem safe {n : ℕ} (hn : 0 < n) (H : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ d : Safe n (L^2),
      H*d.bad.card ≤ L^2 ∧ ∑ i, (d.S i).card ≤ (n+1)*L := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  let K := 4*H*(casesOf (Fin n)).card+n
  have k : 0 < K := by unfold K; omega
  obtain ⟨L,hl,_,A,size,cover,diff₀⟩ := family (Fin n) K 1 k
  have hp : 0 < L^2 := pow_pos hl _
  let _ : NeZero (L^2) := ⟨hp.ne'⟩
  have bound (i) : (A i).card ≤ 2*L := by
    apply le_of_mul_le_mul_left _ k
    nlinarith only [size i,Nat.mul_le_mul_right L (show K+1 ≤ 2*K by omega)]
  have hc (i j) : (A i).card * (A j).card ≤ 4*L^2 :=
    (Nat.mul_le_mul (bound i) (bound j)).trans_eq (by ring)
  obtain ⟨b,hb⟩ := average A K H hp k (by unfold K; omega) hc diff₀
  refine ⟨L,hl,⟨moved A b,rejected A b,fun _ _ h => moved_bounds h,
    fun i j ne => moved_covers b (cover i j ne),?_⟩,hb,?_⟩
  · intro i j k l ij kj li x hx y hy u hu v hv good e
    by_contra ne
    exact good (forbid (i := i) (j := j) (k := k) (l := l) ⟨ij,kj,li,ne⟩ hx hy hu hv e)
  · change ∑ i, (moved A b i).card ≤ (n+1)*L
    apply le_of_mul_le_mul_left _ k
    rw [mul_sum]
    have le (i : Fin n) (_ : i ∈ univ) : K*(moved A b i).card ≤ (K+1)*L :=
      (Nat.mul_le_mul_left _ card_image_le).trans (size i)
    apply (sum_le_sum le).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
    nlinarith only [Nat.mul_le_mul_right L (show n ≤ K by unfold K; omega)]

namespace Safe
variable {n M : ℕ} (d : Safe n M)

theorem different (hn : 3 ≤ n) {i j : Fin n} (ij : i < j) {x y : ℤ}
    (hx : x ∈ d.S i) (hy : y ∈ d.S j) (good : (x+y)%(M:ℤ) ∉ d.bad) : x ≠ y := by
  have h : ({i,j} : Finset (Fin n)).card < (univ : Finset (Fin n)).card := by
    apply lt_of_le_of_lt (card_insert_le _ _)
    simp; omega
  obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_insert,mem_singleton,not_or] at hk
  obtain ⟨u,hu,_⟩ := d.sums k i hk.1 0
  intro he
  have eq := d.unique i j k k ij.ne hk.2 hk.1 x hx y hy u hu u hu good
    (by simp [he])
  exact hk.1 (congrArg Prod.fst eq)

def verts := univ.biUnion (fun i => (d.S i).image (fun x => (i,x)))

theorem mem_verts (v : Fin n × ℤ) : v ∈ d.verts ↔ v.2 ∈ d.S v.1 := by
  rcases v with ⟨i,x⟩
  simp [verts]

theorem card_verts : d.verts.card ≤ ∑ i, (d.S i).card :=
  card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)

theorem picks :
    ∃ f : Fin M → Fin n → Fin n → Plane,
      ∀ a i j, i < j → (f a i j).1 ∈ d.S i ∧ (f a i j).2 ∈ d.S j ∧
        (f a i j).1 + (f a i j).2 ≡ (a.val:ℤ) [ZMOD (M:ℤ)] := by
  have pick (a : Fin M) (i j : Fin n) : ∃ p : Plane,
      i < j → p.1 ∈ d.S i ∧ p.2 ∈ d.S j ∧ p.1+p.2 ≡ (a.val:ℤ) [ZMOD (M:ℤ)] := by
    by_cases h : i < j
    · obtain ⟨x,hx,y,hy,e⟩ := d.sums i j h.ne a.val
      exact ⟨(x,y),fun _ => ⟨hx,hy,e⟩⟩
    exact ⟨(0,0),fun e => (h e).elim⟩
  choose f hf using pick
  exact ⟨f,hf⟩

abbrev Vtx (n : ℕ) := Fin n × ℤ
abbrev Edges (n M : ℕ) := Fin M → Vtx n → Vtx n → Prop

def tag (E : Edges n M) (v : Vtx n) (a : Fin M) : Option Bool := by
  classical
  exact if ∃ w, E a v w then some false else if ∃ w, E a w v then some true else none

structure Selection (E : Edges n M) : Prop where
  total : ∀ a i j, i < j → ∃ x y, E a (i,x) (j,y)
  correct : ∀ a v w, E a v w → v.1 < w.1 ∧ v.2 ∈ d.S v.1 ∧ w.2 ∈ d.S w.1 ∧
    (v.2+w.2)%(M:ℤ) = (a.val:ℤ)
  unique : ∀ a v w s t, E a v w → E a s t → v.1 = s.1 → w.1 = t.1 → v = s ∧ w = t

theorem selection : ∃ E, d.Selection E := by
  obtain ⟨f,hf⟩ := d.picks
  let E : Edges n M := fun a v w =>
    v.1 < w.1 ∧ (v.2,w.2) = f a v.1 w.1
  refine ⟨E,⟨?_,?_,?_⟩⟩
  · intro a i j ij
    exact ⟨(f a i j).1,(f a i j).2,ij,rfl⟩
  · intro a v w h
    obtain ⟨ij,eq⟩ := h
    obtain ⟨l,r,h⟩ := hf a v.1 w.1 ij
    rw [← eq] at l r h
    change (v.2+w.2)%(M:ℤ) = (a.val:ℤ)%(M:ℤ) at h
    exact ⟨ij,l,r,h.trans (Int.emod_eq_of_lt (by omega) (by omega))⟩
  · intro a v w s t h k e₁ e₂
    have eq : (v.2,w.2) = (s.2,t.2) := h.2.trans (by rw [e₁,e₂]; exact k.2.symm)
    have e3 := congrArg Prod.fst eq
    have e4 := congrArg Prod.snd eq
    exact ⟨Prod.ext e₁ e3, Prod.ext e₂ e4⟩

variable {d} {E : Edges n M}

theorem neighbor (sel : d.Selection E) {b : Fin M} {v : Vtx n} (hv : tag E v b ≠ none) :
    ∃ u : Vtx n, (E b v u ∨ E b u v) ∧ u.1 ≠ v.1 ∧ u.2 ∈ d.S u.1 ∧
        (v.2+u.2)%(M:ℤ) = (b.val:ℤ) := by
  classical
  by_cases h : ∃ u, E b v u
  · obtain ⟨u,hu⟩ := h
    obtain ⟨lt,_,su,eq⟩ := sel.correct _ _ _ hu
    exact ⟨u,Or.inl hu,lt.ne',su,eq⟩
  by_cases k : ∃ u, E b u v
  · obtain ⟨u,hu⟩ := k
    obtain ⟨lt,su,_,eq⟩ := sel.correct _ _ _ hu
    exact ⟨u,Or.inr hu,lt.ne,su,by rwa [add_comm]⟩
  simp [tag,h,k] at hv

theorem linked (sel : d.Selection E) {a : Fin M} {v w : Vtx n}
    (av : (a.val:ℤ) ∉ d.bad) (vw : E a v w) : Lift.Linked (tag E) v w a := by
  classical
  obtain ⟨ij,x,y,sm⟩ := sel.correct a v w vw
  have good : (v.2+w.2)%(M:ℤ) ∉ d.bad := sm ▸ av
  have notLeft : ¬∃ u, E a w u := by
    rintro ⟨u,h⟩
    obtain ⟨jk,_,z,sm'⟩ := sel.correct a w u h
    have eq : v.2+w.2 ≡ w.2+u.2 [ZMOD (M:ℤ)] := sm.trans sm'.symm
    rw [add_comm w.2 u.2] at eq
    have e := d.unique _ _ _ _ ij.ne jk.ne' ij.ne' _ x _ y _ z _ y good
      ((Int.ModEq.add_right_cancel (Int.ModEq.refl w.2) eq).sub_right w.2)
    have ki : u.1 = v.1 := (Prod.mk.inj e).1
    exact (ij.trans jk).ne ki.symm
  refine ⟨by simp [tag,show ∃ w, E a v w from ⟨w,vw⟩],
    by simp [tag,notLeft,show ∃ v, E a v w from ⟨v,vw⟩],?_⟩
  intro b ba
  by_contra! both
  obtain ⟨s,sv,li,hs,es⟩ := neighbor sel both.1
  obtain ⟨t,tw,kj,ht,et⟩ := neighbor sel both.2
  have eq : v.2+s.2 ≡ w.2+t.2 [ZMOD (M:ℤ)] := es.trans et.symm
  have diff : v.2-w.2 ≡ t.2-s.2 [ZMOD (M:ℤ)] := by
    rw [Int.modEq_iff_dvd] at eq ⊢
    rwa [show t.2-s.2-(v.2-w.2) = w.2+t.2-(v.2+s.2) by ring]
  have ej := d.unique _ _ _ _ ij.ne kj li _ x _ y _ ht _ hs good diff
  have e₁ : t.1 = v.1 := (Prod.mk.inj ej).1
  have e₂ : s.1 = w.1 := (Prod.mk.inj ej).2
  have u : E b v s := sv.resolve_right fun h =>
    (sel.correct _ _ _ h).1.not_ge (by rw [e₂]; exact ij.le)
  have k : E b t w := tw.resolve_left fun h =>
    (sel.correct _ _ _ h).1.not_ge (by rw [e₁]; exact ij.le)
  have e := (sel.unique _ _ _ _ _ u k e₁.symm e₂).2
  rw [e,sm] at es
  exact ba (Fin.ext (by omega))

theorem to_routing (d : Safe n M) (hn : 3 ≤ n) :
    ∃ rt : Routing n M, rt.verts = d.verts ∧ rt.bad = d.bad := by
  obtain ⟨E,sel⟩ := d.selection
  refine ⟨⟨d.verts,d.bad,tag E,fun v hv => d.bounds _ _ ((d.mem_verts v).mp hv),?_⟩,rfl,rfl⟩
  intro a good i j ij
  obtain ⟨x,y,h⟩ := sel.total a i j ij
  obtain ⟨_,hx,hy,sm⟩ := sel.correct _ _ _ h
  refine ⟨x,y,(d.mem_verts _).mpr hx,(d.mem_verts _).mpr hy,
    d.different hn ij hx hy (by rw [sm]; exact good),?_,linked sel good h⟩
  change (x+y)%(M:ℤ) = (a.val:ℤ)%(M:ℤ)
  rw [Int.emod_eq_of_lt (show 0 ≤ (a.val:ℤ) by omega) (show (a.val:ℤ) < M by omega)]
  exact sm
end Safe

theorem routing {n : ℕ} (hn : 3 ≤ n) (H : ℕ) :
    ∃ L : ℕ, 0 < L ∧ ∃ rt : Routing n (L^2),
      H*rt.bad.card ≤ L^2 ∧ rt.verts.card ≤ (n+1)*L := by
  obtain ⟨L,hl,d,bd,sz⟩ := safe (n := n) (by omega) H
  obtain ⟨rt,hv,hb⟩ := d.to_routing hn
  exact ⟨L,hl,rt,by rwa [hb],by rw [hv]; exact d.card_verts.trans sz⟩
end Routes
end Pikhurko

/-! ## 9. Simple edge-magic graphs and their extremal function -/

namespace Pikhurko

/-- A simple graph with vertices Fin n and edges indexed by Fin m.
Each edge is stored in increasing order. Distinct indices cannot encode
the same edge. Vertices and edges share one bijective labelling. -/
structure EdgeMagic (n m : ℕ) where
  ends : Fin m → Fin n × Fin n
  ordered : ∀ e, (ends e).1 < (ends e).2
  simple : Function.Injective ends
  label : Fin n ⊕ Fin m → ℤ
  injective : Function.Injective label
  range : ∀ y : ℤ, (∃ z, label z = y) ↔ 1 ≤ y ∧ y ≤ (n:ℤ)+m
  magic : ℤ
  law : ∀ e, label (.inl (ends e).1) + label (.inl (ends e).2) + label (.inr e) = magic

/-- Pikhurko's maximum number of edges. The search bound is justified
by injectivity of the endpoint map. -/
def M (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (fun m => Nonempty (EdgeMagic n m)) (n*n)

def H (n : ℕ) := n + M n

variable {n m : ℕ}

theorem count_edges (g : EdgeMagic n m) : m ≤ n*n := by
  simpa using Fintype.card_le_of_injective g.ends g.simple

theorem M_le (n) : M n ≤ n*n := by
  classical
  exact Nat.findGreatest_le _

theorem edges_le (g : EdgeMagic n m) : m ≤ M n := by
  classical
  exact Nat.le_findGreatest (P := fun j => Nonempty (EdgeMagic n j)) (count_edges g) ⟨g⟩

theorem DistSum.grow {s t : Finset ℤ} {x : ℤ} (h : DistSum s x) (st : s ⊆ t) :
    DistSum t x := by
  obtain ⟨a,ha,b,hb,n,e⟩ := h
  exact ⟨a,st ha,b,st hb,n,e⟩

theorem index_pair {s : Finset ℤ} {z : ℤ} (hs : DistSum s z) (f : Fin n ≃ ↥s) :
    ∃ p : Fin n × Fin n, p.1 < p.2 ∧ (f p.1).val + (f p.2).val = z := by
  obtain ⟨x,hx,y,hy,ne,h⟩ := hs
  obtain ⟨i,hi⟩ := f.surjective ⟨x,hx⟩
  obtain ⟨j,hj⟩ := f.surjective ⟨y,hy⟩
  have neq : i ≠ j := by
    rintro rfl
    exact ne (congrArg Subtype.val (hi.symm.trans hj))
  rcases lt_or_gt_of_ne neq with e|e
  · exact ⟨(i,j), e, by simpa [hi,hj]⟩
  · exact ⟨(j,i),e, by simpa [hi,hj,add_comm] using h⟩

/-- Construct the actual edge set and total labelling from a set of
zero-based vertex labels. Only the complementary labels need witnesses. -/
theorem graph_of_set {s : Finset ℤ} {L b : ℤ}
    (hs : s ⊆ Ico 0 L) (hn : s.card = n) (hl : L = (n:ℤ)+m)
    (sums : ∀ y ∈ Ico 0 L, y ∉ s → DistSum s (b-y)) :
    Nonempty (EdgeMagic n m) := by
  let t := Ico 0 L \ s
  have ht : t.card = m := by
    unfold t
    rw [card_sdiff_of_subset hs,Int.card_Ico,hn]
    omega
  let f : Fin n ≃ ↥s := (equivFinOfCardEq hn).symm
  let e : Fin m ≃ ↥t := (equivFinOfCardEq ht).symm
  have mem (j) : (e j).val ∈ Ico 0 L ∧ (e j).val ∉ s := mem_sdiff.mp (e j).property
  have pick (j) := index_pair (sums _ (mem j).1 (mem j).2) f
  choose p hp using pick
  let lab : Fin n ⊕ Fin m → ℤ := Sum.elim (fun i => (f i).val + 1) (fun j => (e j).val + 1)
  have dis (i j) : (f i).val ≠ (e j).val := fun eq =>
    (mem j).2 (eq ▸ (f i).property)
  refine ⟨⟨p,fun j => (hp j).1,?_,lab,?_,?_,b+3,?_⟩⟩
  · intro i j h
    have eq := (hp i).2
    rw [h] at eq
    apply e.injective
    apply Subtype.ext
    linarith only [eq,(hp j).2]
  · rintro (i|i) (j|j) he <;> simp only [lab,Sum.elim_inl,Sum.elim_inr,add_left_inj] at he
    · exact congrArg Sum.inl (f.injective (Subtype.ext he))
    · exact (dis i j he).elim
    · exact (dis j i he.symm).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext he))
  · intro y
    constructor
    · rintro ⟨i|j,rfl⟩
      · have h := mem_Ico.mp (hs (f i).property)
        change 1 ≤ (f i).val + 1 ∧ (f i).val + 1 ≤ _
        omega
      · have h := mem_Ico.mp (mem j).1
        change 1 ≤ (e j).val + 1 ∧ (e j).val + 1 ≤ _
        omega
    · intro h
      by_cases hy : y-1 ∈ s
      · obtain ⟨i,hi⟩ := f.surjective ⟨_,hy⟩
        exact ⟨.inl i,by simp [lab,hi]⟩
      · have memy : y-1 ∈ t := mem_sdiff.mpr ⟨mem_Ico.mpr (by omega),hy⟩
        obtain ⟨j,hj⟩ := e.surjective ⟨_,memy⟩
        exact ⟨.inr j,by simp [lab,hj]⟩
  · intro j
    dsimp only [lab,Sum.elim_inl,Sum.elim_inr]
    linarith only [(hp j).2]

theorem maximum_exists (n : ℕ) : Nonempty (EdgeMagic n (M n)) := by
  classical
  have he : Nonempty (EdgeMagic n 0) :=
    graph_of_set (s := Ico 0 (n:ℤ)) (b := 0) (Subset.refl _) (by simp [Int.card_Ico])
      (by simp) (fun _ h h' => (h' h).elim)
  exact Nat.findGreatest_spec (P := fun m => Nonempty (EdgeMagic n m)) (Nat.zero_le _) he

theorem H_from_cover {s : Finset ℤ} {L b : ℤ}
    (hs : s ⊆ Ico 0 L) (hn : s.card ≤ n)
    (sums : ∀ y ∈ Ico 0 L, y ∉ s → DistSum s (b-y)) :
    L ≤ (H n:ℤ) := by
  by_cases h : (n:ℤ) ≤ L
  · have cn : n ≤ (Ico 0 L).card := by rw [Int.card_Ico]; omega
    obtain ⟨u,su,hu,cc⟩ := exists_subsuperset_card_eq hs hn cn
    obtain ⟨g⟩ := graph_of_set (m := (L-n).toNat) (b := b) hu cc (by omega)
      (fun y hy hn => (sums y hy (fun hh => hn (su hh))).grow su)
    have := edges_le g
    unfold H
    omega
  unfold H
  omega

/-- Pikhurko's interval criterion, allowing extra vertices. -/
theorem H_from_interval {s : Finset ℤ} {L a : ℤ} (hs : s ⊆ Ico 0 L)
    (hn : s.card ≤ n) (sums : ∀ z ∈ Ico a (a+L), DistSum s z) :
    L ≤ (H n:ℤ) :=
  H_from_cover (b := a+L-1) hs hn fun y hy _ =>
    sums _ (mem_Ico.mpr (by have := mem_Ico.mp hy; omega))

namespace EdgeMagic
def lab (g : EdgeMagic n m) (i : Fin n) := g.label (.inl i) - 1

theorem lab_mem (g : EdgeMagic n m) (i : Fin n) :
    0 ≤ g.lab i ∧ g.lab i < (n:ℤ)+m := by
  have := (g.range _).mp ⟨.inl i,rfl⟩
  unfold lab
  omega

theorem lab_inj (g : EdgeMagic n m) : Function.Injective g.lab := by
  intro i j eq
  exact Sum.inl.inj (g.injective (by unfold lab at eq; omega))

theorem reversed (g : EdgeMagic n m) {e : ℤ} (he : 0 ≤ e ∧ e < (n:ℤ)+m)
    (ne : e ∉ univ.image g.lab) :
    ∃ i j : Fin n, i < j ∧ g.lab i + g.lab j = g.magic - 3 - e := by
  obtain ⟨i|k,h⟩ := (g.range (e+1)).mpr (by omega)
  · exact (ne (mem_image.mpr ⟨i,mem_univ _,by simp [lab,h]⟩)).elim
  exact ⟨_,_,g.ordered k, by unfold lab; linarith only [g.law k,h]⟩

end EdgeMagic

theorem H_monotone : Monotone H := by
  intro i j ij
  obtain ⟨g⟩ := maximum_exists i
  have hs : univ.image g.lab ⊆ Ico 0 (H i:ℤ) := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr (by simpa [H] using g.lab_mem v)
  have hcard : (univ.image g.lab).card ≤ j :=
    card_image_le.trans (by simpa)
  suffices (H i:ℤ) ≤ (H j:ℤ) by exact_mod_cast this
  apply H_from_cover (b := g.magic-3) hs hcard
  intro e he ne
  obtain ⟨v,w,hvw,h⟩ := g.reversed (e := e) (by simpa [H] using mem_Ico.mp he) ne
  exact ⟨_,mem_image_of_mem _ (mem_univ v),_,mem_image_of_mem _ (mem_univ w),
    g.lab_inj.ne hvw.ne,h⟩

/-- Intersecting the reflected label interval with [0,2h) loses no
actual edge sum. Clamping its start therefore costs no extra exceptions. -/
theorem EdgeMagic.window (g : EdgeMagic n m) :
    ∃ k : ℤ, 0 ≤ k ∧ k ≤ (n:ℤ)+m ∧ ∃ E : Finset ℤ, E.card = m ∧
      E ⊆ Ico k (k+((n:ℤ)+m)) ∧
      ∀ z ∈ E, ∃ i j, i < j ∧ g.lab i + g.lab j = z := by
  let h := (n:ℤ)+m
  let a := g.magic-2-h
  let k := max 0 (min h a)
  let f := fun e => g.magic-2-g.label (.inr e)
  have inj : Function.Injective f := by
    intro i j he
    unfold f at he
    exact Sum.inr.inj (g.injective (by omega))
  have eq (e : Fin m) : g.lab (g.ends e).1 + g.lab (g.ends e).2 = f e := by
    unfold f EdgeMagic.lab
    linarith only [g.law e]
  refine ⟨k,by unfold k; omega,by unfold k a h; omega,univ.image f,
    by rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin],?_,?_⟩
  · intro z hz
    obtain ⟨e,_,rfl⟩ := mem_image.mp hz
    have hl := g.lab_mem (g.ends e).1
    have hr := g.lab_mem (g.ends e).2
    have he := (g.range _).mp ⟨.inr e,rfl⟩
    have hh := eq e
    unfold f at hh ⊢
    rw [mem_Ico]
    unfold k a h
    omega
  · intro z hz
    obtain ⟨e,_,rfl⟩ := mem_image.mp hz
    exact ⟨_,_,g.ordered e,eq e⟩

def hole (k h : ℤ) (E : Finset ℤ) (c : ℤ) :=
  Ico (k+4) (k+4+(h+12)) \ E.image (fun t => t+4+c)

theorem hole_card {E : Finset ℤ} {k c : ℤ} (he : E.card = m)
    (hs : E ⊆ Ico k (k+((n:ℤ)+m))) (hc : c = 0 ∨ c = 1) :
    (hole k ((n:ℤ)+m) E c).card = n+12 := by
  have sub : E.image (fun t => t+4+c) ⊆ Ico (k+4) (k+4+((n:ℤ)+m+12)) := by
    intro z hz
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    have := mem_Ico.mp (hs ht)
    exact mem_Ico.mpr (by omega)
  unfold hole
  rw [card_sdiff_of_subset sub,Int.card_Ico,card_image_of_injective _ (by
    intro x y eq; dsimp at eq; omega),he]
  omega

/-- The failure can be assigned either to one of at most 2(n+12)
whole blocks or to one of the discarded residue classes. -/
theorem almost (g : EdgeMagic n m) {Q P : ℤ} (hq : 0 < Q) (hp : 0 < P)
    {bad S : Finset ℤ} (bl : Blocks g.lab ((n:ℤ)+m) Q (Q*P) bad S) :
    ∃ K : ℤ, 4 ≤ K ∧ K ≤ (n:ℤ)+m+4 ∧ ∃ B : Finset ℤ, B.card ≤ 2*(n+12) ∧
    ∀ z ∈ Ico (K*(Q*P)) ((K+((n:ℤ)+m+12))*(Q*P)),
      DistSum S z ∨ (∃ b ∈ B, ∃ t ∈ Ico 0 (Q*P), z = b*(Q*P) + t) ∨ z%Q ∈ bad := by
  obtain ⟨k,hk,kh,E,he,hs,es⟩ := g.window
  let h := (n:ℤ)+m
  let B := hole k h E 0 ∪ hole k h E 1
  have bd : B.card ≤ 2*(n+12) := by
    apply (card_union_le ..).trans
    rw [hole_card he hs (Or.inl rfl),hole_card he hs (Or.inr rfl)]
    omega
  refine ⟨k+4,by omega,by omega,B,bd,?_⟩
  intro z hz
  let F := Q*P
  have hf : 0 < F := mul_pos hq hp
  let t := z % F
  have ht : t ∈ Ico 0 F := mem_Ico.mpr ⟨Int.emod_nonneg _ hf.ne',Int.emod_lt_of_pos _ hf⟩
  obtain ⟨b,hb⟩ : F ∣ z-t := Int.modEq_iff_dvd.mp (Int.mod_modEq ..)
  have zt : z = b*F + t := by rw [mul_comm] at hb; omega
  by_cases hB : b ∈ B
  · exact Or.inr (Or.inl ⟨b,hB,t,ht,zt⟩)
  have h₀ : b ∈ Ico (k+4) (k+4+(h+12)) := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp hz
    change (k+4)*F ≤ z at lo
    change z < (k+4+(h+12))*F at hi
    obtain ⟨tl,th⟩ := mem_Ico.mp ht
    apply mem_Ico.mpr
    constructor
    · by_contra! lt
      have := mul_le_mul_of_nonneg_right (show b+1 ≤ k+4 by omega) hf.le
      nlinarith only [this,zt,lo,th]
    · by_contra! le
      have := mul_le_mul_of_nonneg_right le hf.le
      nlinarith only [this,zt,hi,tl]
  by_cases r : z%Q ∈ bad
  · exact Or.inr (Or.inr r)
  have rg : t%Q ∉ bad := by
    unfold t F
    rwa [Int.emod_emod_of_dvd z (dvd_mul_right Q P)]
  obtain ⟨c,hc,rep⟩ := bl.covers t (mem_Ico.mp ht).1 (mem_Ico.mp ht).2 rg
  have good : b ∈ E.image (fun e => e+4+c) := by
    by_contra miss
    have exc : b ∈ hole k h E c := mem_sdiff.mpr ⟨h₀,miss⟩
    rcases hc with rfl|rfl
    · exact hB (mem_union_left _ exc)
    · exact hB (mem_union_right _ exc)
  obtain ⟨s,hit,eq⟩ := mem_image.mp good
  obtain ⟨i,j,ij,e⟩ := es s hit
  left
  rw [zt,← eq,← e]
  exact rep i j ij
end Pikhurko

/-! ## 10. Repair of missing sums and the finite amplification inequality -/

namespace Pikhurko

namespace Repair

/-- Translate all the common remainders together and translate
the group heads back. Elements outside the label range are unused. -/
def half (s : Finset ℤ) (d L u : ℤ) (G J : ℕ) :=
  ((Ico 0 (G:ℤ)).image (fun i : ℤ => u + d*i) ∪
   (s ×ˢ Ico 0 (J:ℤ)).image (fun x => x.1 + d*((G:ℤ)*x.2)-u)) ∩ Ico 0 L

theorem half_card (s : Finset ℤ) (d L u : ℤ) (G J : ℕ) :
    (half s d L u G J).card ≤ G + s.card*J := by
  apply (card_le_card inter_subset_left).trans
  apply (card_union_le ..).trans
  apply Nat.add_le_add
  · exact card_image_le.trans (by simp [Int.card_Ico])
  · exact card_image_le.trans (by simp [Int.card_Ico,card_product])

def fill (s : Finset ℤ) (d L F : ℤ) (G J : ℕ) :=
  half s d L 0 G J ∪ half s d L (L-F) G J

theorem fill_card (s : Finset ℤ) (d L F : ℤ) (G J : ℕ) :
    (fill s d L F G J).card ≤ 2*(G+s.card*J) := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add (half_card ..) (half_card ..))

theorem fill_sub (s : Finset ℤ) (d L F : ℤ) (G J : ℕ) :
    fill s d L F G J ⊆ Ico 0 L :=
  union_subset inter_subset_right inter_subset_right

theorem repair {s : Finset ℤ} {d L F : ℤ} {G J : ℕ}
    (hd : 0 < d) (hG : 0 < (G:ℤ)) (span : d*G ≤ F)
    {z a t : ℤ} (ha : a ∈ s) (ht : 0 ≤ t ∧ t < (J:ℤ)*G)
    (eq : z = a+d*t) (margin : 4*F ≤ z ∧ z ≤ 2*L - 4*F) :
    DistSum (fill s d L F G J) z := by
  let r := t%(G:ℤ)
  let j := t/(G:ℤ)
  have hr : r ∈ Ico 0 (G:ℤ) := mem_Ico.mpr
    ⟨Int.emod_nonneg _ hG.ne', Int.emod_lt_of_pos _ hG⟩
  have hj : j ∈ Ico 0 (J:ℤ) := mem_Ico.mpr
    ⟨Int.ediv_nonneg ht.1 hG.le, (Int.ediv_lt_iff_lt_mul hG).mpr ht.2⟩
  have dr : 0 ≤ d*r ∧ d*r < F := ⟨mul_nonneg hd.le (mem_Ico.mp hr).1,
    (mul_lt_mul_of_pos_left (mem_Ico.mp hr).2 hd).trans_le span⟩
  have e : z = d*r + (a+d*((G:ℤ)*j)) := by
    have e' : r+(G:ℤ)*j=t := Int.emod_add_mul_ediv _ _
    linear_combination eq - d*e'
  let u := if z < L then (0:ℤ) else L-F
  let x := u + d*r
  let y := a+d*((G:ℤ)*j)-u
  have fit : x ∈ Ico 0 L ∧ y ∈ Ico 0 L ∧ x ≠ y := by
    simp only [x,y,mem_Ico,u]
    split <;> omega
  have sub : half s d L u G J ⊆ fill s d L F G J := by
    unfold fill u
    split
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨x,sub (mem_inter.mpr ⟨mem_union_left _ (mem_image_of_mem _ hr),fit.1⟩),
    y,sub (mem_inter.mpr ⟨mem_union_right _
      (mem_image.mpr ⟨(a,j),mem_product.mpr ⟨ha,hj⟩,rfl⟩),fit.2.1⟩),fit.2.2,?_⟩
  unfold x y
  omega

/-- One pass for missing blocks and one for missing residues. -/
theorem patch {Q P h K : ℤ} {G J U V : ℕ} {B bad S : Finset ℤ}
    (hq : 0 < Q) (hp : 0 < P) (lo : 4 ≤ K) (hi : K ≤ h+4)
    (slot : 0 < (G:ℤ)) (band : (G:ℤ) ≤ Q*P) (room : Q*P ≤ (J:ℤ)*G)
    (slot' : 0 < (U:ℤ)) (band' : (U:ℤ) ≤ P) (room' : 2*(h+12)*P ≤ (V:ℤ)*U)
    (sizeS : ∀ x ∈ S, 0 ≤ x ∧ x < (h+5)*(Q*P))
    (all : ∀ z ∈ Ico (K*(Q*P)) ((K+(h+12))*(Q*P)),
      DistSum S z ∨ (∃ b ∈ B, ∃ t ∈ Ico 0 (Q*P), z = b*(Q*P) + t) ∨ z%Q ∈ bad) :
    (h+12)*(Q*P) ≤ (H (S.card + 2*(G+B.card*J) + 2*(U+bad.card*V)):ℤ) := by
  let F := Q*P
  let L := (h+12)*F
  let T := fill (B.image fun b => b*F) 1 L F G J
  let T' := fill bad Q L F U V
  have f : 0 < F := mul_pos hq hp
  have sub : S ⊆ Ico 0 L := by
    intro x hx
    obtain ⟨l,r⟩ := sizeS x hx
    exact mem_Ico.mpr ⟨l,r.trans (mul_lt_mul_of_pos_right (by omega) f)⟩
  have card : (S ∪ T ∪ T').card ≤ S.card + 2*(G+B.card*J) + 2*(U+bad.card*V) := by
    apply (card_union_le ..).trans
    apply Nat.add_le_add _ (fill_card ..)
    apply (card_union_le ..).trans
    apply Nat.add_le_add_left
    apply (fill_card ..).trans
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ card_image_le) _)
  apply H_from_interval (a := K*F) (union_subset (union_subset sub (fill_sub ..)) (fill_sub ..)) card
  intro z hz
  rw [← add_mul] at hz
  have margin : 4*F ≤ z ∧ z ≤ 2*L - 4*F := by
    obtain ⟨l,r⟩ := mem_Ico.mp hz
    unfold L
    exact ⟨(mul_le_mul_of_nonneg_right lo f.le).trans l,
      by nlinarith only [r,f,mul_le_mul_of_nonneg_right hi f.le]⟩
  rcases all z hz with s | ⟨b,hb,t,ht,eq⟩ | badz
  · exact s.grow (Subset.trans subset_union_left subset_union_left)
  · have ht' := mem_Ico.mp ht
    have d : DistSum T z := repair zero_lt_one slot (by simpa using band)
      (mem_image_of_mem (fun b => b*F) hb) (t := t) ⟨ht'.1,ht'.2.trans_le room⟩
      (by simpa [F] using eq) margin
    exact d.grow (Subset.trans subset_union_right subset_union_left)
  · have zz : 0 ≤ z := by linarith only [margin.1,f]
    have sm : z < (2*(h+12)*P)*Q := by
      have h := margin.2
      unfold L F at h
      nlinarith only [h,mul_pos hq hp]

    have t : 0 ≤ z/Q ∧ z/Q < (V:ℤ)*U :=
      ⟨Int.ediv_nonneg zz hq.le, ((Int.ediv_lt_iff_lt_mul hq).mpr sm).trans_le room'⟩
    have d : DistSum T' z :=
      repair hq slot' (mul_le_mul_of_nonneg_left band' hq.le) badz t
        (Int.emod_add_mul_ediv z Q).symm margin
    exact d.grow subset_union_right

theorem block_cost {k W b : ℕ} (hk : 4 ≤ k) (kw : k ≤ W)
    (hb : b ≤ 2*(k^2+12)) :
    2*(k*W+b*(W/k+1)) ≤ 18*(k*W) := by
  have bound : b ≤ 4*(k*k) := by nlinarith
  have d : k*(W/k+1) ≤ 2*W := by
    rw [mul_add,mul_one]
    have := Nat.mul_div_le W k
    omega
  have bd := Nat.mul_le_mul_right (W/k+1) bound
  nlinarith only [bd,Nat.mul_le_mul_left k d]

theorem residue_cost {L R H b : ℕ} (hl : 0 < L) (lr : L ≤ R)
    (hp : 1 ≤ H) (hb : H*b ≤ L^2) :
    2*(L*R+b*(H*R/L+1)) ≤ 6*(L*R) := by
  have bb : b ≤ L^2 := (Nat.le_mul_of_pos_left b hp).trans hb
  have d := Nat.mul_div_le (H*R) L
  have head : b*(H*R/L) ≤ L*R := by
    apply le_of_mul_le_mul_left _ hl
    nlinarith only [Nat.mul_le_mul_left b d, Nat.mul_le_mul_right R hb]
  rw [mul_add b, mul_one]
  nlinarith only [head,bb,Nat.mul_le_mul_left L lr]

theorem block_space {P L R k : ℕ} (hk : 0 < k) (hp : P ≤ R^2) :
    L^2*P ≤ (L*R/k+1)*(k*(L*R)) := by
  have d := (Nat.lt_mul_div_succ (L*R) hk).le
  nlinarith only [Nat.mul_le_mul_left (L^2) hp, Nat.mul_le_mul_right (L*R) d]

theorem residue_space {P L R : ℕ} (h : ℕ) (hl : 0 < L) (hp : P ≤ R^2) :
    h*P ≤ (h*R/L+1)*(L*R) := by
  have d := (Nat.lt_mul_div_succ (h*R) hl).le
  nlinarith only [Nat.mul_le_mul_left h hp, Nat.mul_le_mul_right R d]

theorem repaired {k m L P R : ℕ} (hk : 4 ≤ k) (g : EdgeMagic (k^2) m)
    (hl : 0 < L) (hp : 0 < P) (lr : L ≤ R) (kr : k ≤ R)
    (small : k*R ≤ P) (small' : L*R ≤ P) (big : P ≤ R^2)
    {bad S : Finset ℤ} (hb : 2*(k^2+m+12)*bad.card ≤ L^2)
    (hs : S.card ≤ (k^2+1)*(L*R))
    (cover : Blocks g.lab ((k^2:ℕ)+ (m:ℤ)) ((L^2:ℕ):ℤ) (((L^2:ℕ):ℤ)*P) bad S) :
    (k^2+m)*(L^2*P) ≤ H ((k^2+25*k)*(L*R)) := by
  have kl : k ≤ L*R := kr.trans (Nat.le_mul_of_pos_left _ hl)
  let h := k^2+m
  let Q := L^2
  let W := L*R
  have kp : 0 < k := by omega
  have rp : 0 < R := by omega
  have q : 0 < (Q:ℤ) := by unfold Q; positivity
  have p : 0 < (P:ℤ) := by exact_mod_cast hp
  obtain ⟨K,lo,hi,B,b,all⟩ := almost g q p cover
  have band : k*W ≤ Q*P := by
    have l2 : L ≤ L^2 := by nlinarith
    unfold W Q
    nlinarith only [Nat.mul_le_mul l2 small]
  let J := W/k+1
  let V := 2*(h+12)*R/L+1
  have complete : ((k^2:ℕ)+(m:ℤ)+12)*((Q:ℤ)*P) ≤
      (H (S.card + 2*(k*W+B.card*J) + 2*(W+bad.card*V)):ℤ) := by
    apply patch (G := k*W) (J := J) (U := W) (V := V) q p lo hi
      (by unfold W; positivity) (by exact_mod_cast band) _
      (by unfold W; positivity) (by exact_mod_cast small') _ cover.bounds all
    · exact_mod_cast block_space (L := L) kp big
    · exact_mod_cast residue_space (2*(h+12)) hl big
  have cost : S.card + 2*(k*W+B.card*J) + 2*(W+bad.card*V) ≤ (k^2+25*k)*(L*R) := by
    have c₁ : 2*(k*W+B.card*J) ≤ 18*(k*W) := block_cost hk kl b
    have c₂ : 2*(W+bad.card*V) ≤ 6*W := residue_cost hl lr (by omega) hb
    change S.card ≤ (k^2+1)*W at hs
    change _ ≤ (k^2+25*k)*W
    nlinarith only [hs,c₁,c₂,Nat.mul_le_mul_right W hk,Nat.zero_le W]
  apply le_trans _ (H_monotone cost)
  have le : (k^2+m+12)*(Q*P) ≤ H (S.card + 2*(k*W+B.card*J) + 2*(W+bad.card*V)) := by
    exact_mod_cast complete
  exact (Nat.mul_le_mul_right _ (show k^2+m ≤ k^2+m+12 by omega)).trans le

end Repair

/-- Every large square order seed produces a sequence of actual graphs
with asymptotically dense orders, losing only a linear term in k in the
coefficient of the order. -/
theorem amplification {k : ℕ} (hk : 4 ≤ k) :
    ∃ L b D B : ℕ, 0 < L ∧ 0 < b ∧ 0 < D ∧
    ∀ᶠ t : ℕ in atTop,
      H (k^2)*(L*(1+D*t)^b)^2 ≤ H ((k^2+25*k)*(L*(1+D*t+B)^b)) := by
  obtain ⟨g⟩ := maximum_exists (k^2)
  obtain ⟨L,hl,rt,hb,hv⟩ := Routes.routing (n := k^2) (by nlinarith) (2*(H (k^2)+12))
  obtain ⟨D,B,hd,amp⟩ := Lift.enlarge rt (by positivity)
  let b := L^2+1
  have bp : 0 < b := by unfold b; omega
  refine ⟨L,b,D,B,hl,bp,hd,?_⟩
  filter_upwards [eventually_ge_atTop (2*b*B+2*k+2*L+B+1)] with t ht
  let q := 1+D*t
  have qt : t ≤ q := by have := Nat.le_mul_of_pos_left t hd; unfold q; omega
  have qd : (q:ℤ) ≡ 1 [ZMOD (D:ℤ)] := by
    rw [Int.modEq_iff_dvd]
    exact ⟨-(t:ℤ),by unfold q; push_cast; ring⟩
  obtain ⟨P,hp,lower,upper,amps⟩ := amp q (by omega) qd
  obtain ⟨S,cover,cs⟩ := amps g.lab _ g.lab_mem
  let R := (q+B)^b
  let r := q^b
  have near : R ≤ 2*r := by
    have u : (1+1)*b*(q+B) ≤ ((1+1)*b+1)*q := by
      nlinarith only [show 2*b*B ≤ q by omega]
    simpa [R,r] using Sparse.growth_ratio (K := 1) bp u
  have qr : q ≤ r := le_self_pow₀ (by omega : 1 ≤ q) bp.ne'
  have rr : r ≤ R := Nat.pow_le_pow_left (by omega) _
  have kR : k*R ≤ P := by
    have a : 2*k ≤ r := by omega
    apply le_trans _ lower
    change k*R ≤ r^2
    nlinarith only [Nat.mul_le_mul_left k near,Nat.mul_le_mul_right r a]
  have LR : L*R ≤ P := by
    have a : 2*L ≤ r := by omega
    apply le_trans _ lower
    change L*R ≤ r^2
    nlinarith only [Nat.mul_le_mul_left L near,Nat.mul_le_mul_right r a]
  have size : S.card ≤ (k^2+1)*(L*R) := cs.trans
    ((Nat.mul_le_mul_right R hv).trans_eq (mul_assoc ..))
  have done₁ := Repair.repaired (R := R) hk g hl hp (by omega) (by omega)
    kR LR upper hb size cover
  refine le_trans ?_ done₁
  change H (k^2)*(L*r)^2 ≤ H (k^2)*(L^2*P)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ lower)
end Pikhurko

/-! ## 11. Convergence for all orders -/

namespace Pikhurko

/-! Passage from regularly spaced amplifications to the full limit. -/
def density (n : ℕ) : ℝ := (H n:ℝ)/(n:ℝ)^2
def coeff (k : ℕ) : ℕ := k^2+25*k
def score (k : ℕ) : ℝ := (H (k^2):ℝ)/(coeff k:ℝ)^2
def scores : Set ℝ := {x | ∃ k : ℕ, 4 ≤ k ∧ score k = x}
def value : ℝ := sSup scores

theorem scores_bounded : BddAbove scores := by
  refine ⟨2,?_⟩
  rintro _ ⟨k,hk,rfl⟩
  have pos : 0 < coeff k := by unfold coeff; positivity
  apply (div_le_iff₀ (show 0 < (coeff k:ℝ)^2 by positivity)).mpr
  have h : H (k^2) ≤ 2*(coeff k)^2 := by
    have b : k^2 ≤ coeff k := Nat.le_add_right _ _
    have c : k^2 ≤ (k^2)*(k^2) := Nat.le_mul_of_pos_left _ (by positivity)
    unfold H
    nlinarith only [c,M_le (k^2),Nat.mul_le_mul b b]
  exact_mod_cast h

theorem score_le {k : ℕ} (hk : 4 ≤ k) : score k ≤ value :=
  le_csSup scores_bounded ⟨k,hk,rfl⟩

theorem value_nonneg : 0 ≤ value := by
  have e := score_le (le_refl 4)
  exact le_trans (by unfold score; positivity) e

/-- A sequence that dominates its index eventually brackets every
large integer. No ratio or monotonicity assumption is needed here. -/
theorem bracket (f : ℕ → ℕ) (h : ∀ t, t ≤ f t) (T n : ℕ) (hn : f T ≤ n) :
    ∃ t, T ≤ t ∧ f t ≤ n ∧ n < f (t+1) := by
  have ex : ∃ i : ℕ, T ≤ i ∧ n < f i :=
    ⟨n+1,by have := h T; omega,by have := h (n+1); omega⟩
  have s := Nat.find_spec ex
  have lt : T < Nat.find ex := by
    apply lt_of_le_of_ne s.1
    intro e
    have a := s.2
    rw [← e] at a
    omega
  let t := Nat.find ex - 1
  have tt : T ≤ t := by unfold t; omega
  have eq : t+1 = Nat.find ex := by unfold t; omega
  refine ⟨t,tt,?_,by rw [eq];exact s.2⟩
  exact le_of_not_gt fun a => Nat.find_min ex (show t < Nat.find ex by omega) ⟨tt,a⟩

def orderAt (k L b D B t : ℕ) := coeff k * (L*(1+D*t+B)^b)
def lowerAt (k L b D t : ℕ) := H (k^2) * (L*(1+D*t)^b)^2

theorem order_large {k L b D : ℕ} (hk : 4 ≤ k) (hl : 0 < L) (hb : 0 < b)
    (hd : 0 < D) (B t : ℕ) : t ≤ orderAt k L b D B t := by
  have ck : 0 < coeff k := by unfold coeff; positivity
  have td := Nat.le_mul_of_pos_left t hd
  calc
    t ≤ 1+D*t+B := by omega
    _ ≤ (1+D*t+B)^b := le_self_pow₀ (by omega) hb.ne'
    _ ≤ L*(1+D*t+B)^b := Nat.le_mul_of_pos_left _ hl
    _ ≤ _ := Nat.le_mul_of_pos_left _ ck

theorem ratio_at (D B : ℕ) (hd : 0 < D) :
    Tendsto (fun t : ℕ => (1+(D:ℝ)*t)/(1+D*((t:ℝ)+1)+B)) atTop (𝓝 1) := by
  have tend : Tendsto (fun t : ℕ => (1+(D:ℝ)*((t:ℝ)+1)+B)) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro t
    have : (1:ℝ) ≤ D := by exact_mod_cast hd
    nlinarith [Nat.cast_nonneg (α := ℝ) B,Nat.cast_nonneg (α := ℝ) t]
  have lim := tend.const_div_atTop ((D:ℝ)+B)
  have h : Tendsto (fun t : ℕ => 1 - ((D:ℝ)+B)/(1+D*((t:ℝ)+1)+B)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub lim
  apply h.congr'
  filter_upwards with t
  have nz : 0 < (1+(D:ℝ)*((t:ℝ)+1)+B) := by positivity
  field_simp
  ring

theorem amplification_limit {k L b D : ℕ} (hk : 4 ≤ k) (hl : 0 < L) (hd : 0 < D) (B : ℕ) :
    Tendsto (fun t => (lowerAt k L b D t:ℝ)/(orderAt k L b D B (t+1):ℝ)^2)
      atTop (𝓝 (score k)) := by
  have lim := (tendsto_const_nhds (x := score k)).mul (((ratio_at D B hd).pow b).pow 2)
  simp only [one_pow,mul_one] at lim
  apply lim.congr'
  filter_upwards with t
  have ck : 0 < coeff k := by unfold coeff; positivity
  unfold lowerAt orderAt score
  push_cast
  have main : 0 < (1+(D:ℝ)*((t:ℝ)+1)+B) := by positivity
  have l : 0 < (L:ℝ) := by positivity
  have c : 0 < (coeff k:ℝ) := by positivity
  simp only [div_pow,mul_pow]
  field_simp

theorem eventual_lower (x : ℝ) (hx : x < value) :
    ∀ᶠ n : ℕ in atTop, x < density n := by
  have nz : scores.Nonempty := ⟨score 4,4,le_rfl,rfl⟩
  obtain ⟨_,⟨k,hk,rfl⟩,lt⟩ := exists_lt_of_lt_csSup nz hx
  obtain ⟨L,b,D,B,hl,hb,hd,amp⟩ := amplification hk
  have lim := amplification_limit (b := b) hk hl hd B
  let f := orderAt k L b D B
  let g := lowerAt k L b D
  have ev : ∀ᶠ t in atTop, g t ≤ H (f t) ∧ x < (g t:ℝ)/(f (t+1):ℝ)^2 :=
    amp.and (lim.eventually_const_lt lt)
  obtain ⟨T,hT⟩ := eventually_atTop.1 ev
  filter_upwards [eventually_ge_atTop (f T),eventually_ge_atTop 1] with n hn pos
  obtain ⟨t,tt,ft,fn⟩ := bracket f (order_large hk hl hb hd B) T n hn
  obtain ⟨le,gt⟩ := hT t tt
  have bd : (g t:ℝ) ≤ H n := by exact_mod_cast le.trans (H_monotone ft)
  have den : (n:ℝ)^2 ≤ (f (t+1):ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left fn.le 2
  exact gt.trans_le (div_le_div₀ (by positivity) bd (by positivity) den)

theorem square_ratio :
    Tendsto (fun j : ℕ => (coeff (j+1):ℝ)/(j:ℝ)^2) atTop (𝓝 1) := by
  have t : Tendsto (fun j : ℕ => (1:ℝ)/j) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have e : Tendsto (fun j : ℕ => (1:ℝ) + 27*(1/(j:ℝ)) + 26*(1/(j:ℝ))^2)
      atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1:ℝ))).add
      ((tendsto_const_nhds (x := (27:ℝ))).mul t)).add
        ((tendsto_const_nhds (x := (26:ℝ))).mul (t.pow 2))
  apply e.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have jp : 0 < (j:ℝ) := by positivity
  unfold coeff
  push_cast
  field_simp
  ring

theorem eventual_upper (x : ℝ) (hx : value < x) :
    ∀ᶠ n : ℕ in atTop, density n < x := by
  have lim := (tendsto_const_nhds (x := value)).mul (square_ratio.pow 2)
  simp only [one_pow,mul_one] at lim
  obtain ⟨T,hT⟩ := eventually_atTop.1 (lim.eventually_lt_const hx)
  filter_upwards [eventually_ge_atTop ((T+4)^2)] with n hn
  obtain ⟨j,j₀,jn,nj⟩ := bracket (fun j => j^2) (fun t => by nlinarith) (T+4) n hn
  have h₀ : 0 < j := by omega
  have hn₀ : 0 < n := lt_of_lt_of_le (pow_pos h₀ _) jn
  have cp : 0 < coeff (j+1) := by unfold coeff; positivity
  have lb : (H n:ℝ) ≤ H ((j+1)^2) := by exact_mod_cast H_monotone nj.le
  have le := (div_le_iff₀ (show 0 < (coeff (j+1):ℝ)^2 by positivity)).mp
    (score_le (show 4 ≤ j+1 by omega))
  have d : ((j:ℝ)^2)^2 ≤ (n:ℝ)^2 := by exact_mod_cast Nat.pow_le_pow_left jn 2
  calc
    density n ≤ value * (coeff (j+1):ℝ)^2 / ((j:ℝ)^2)^2 :=
      div_le_div₀ ((by positivity : 0 ≤ (H n:ℝ)).trans (lb.trans le))
        (lb.trans le) (by positivity) d
    _ = value * ((coeff (j+1):ℝ)/(j:ℝ)^2)^2 := by rw [div_pow, mul_div_assoc]
    _ < x := hT j (by omega)

theorem tendsto_H : Tendsto density atTop (𝓝 value) :=
  tendsto_order.mpr ⟨eventual_lower,eventual_upper⟩

theorem tendsto_M : Tendsto (fun n : ℕ => (M n:ℝ)/(n:ℝ)^2) atTop (𝓝 value) := by
  have zero : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have lim := tendsto_H.sub zero
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n:ℝ) := by positivity
  unfold density H
  push_cast
  field_simp
  ring

/-- Pikhurko, Dense Edge-Magic Graphs and Thin Additive Bases, Problem 7. -/
theorem problem7 :
    ∃ c : ℝ, Tendsto (fun n : ℕ => (M n:ℝ)/(n:ℝ)^2) atTop (𝓝 c) :=
  ⟨value,tendsto_M⟩

/-- No truncation in the maximum. The defining extremal property holds for all edge counts. -/
theorem isGreatest_M (n : ℕ) :
    IsGreatest {m : ℕ | Nonempty (EdgeMagic n m)} (M n) := by
  refine ⟨maximum_exists n, ?_⟩
  rintro m ⟨g⟩
  exact edges_le g

/-- An equivalent formulation independent of the implementation of the maximum. -/
theorem problem7_intrinsic :
    ∃ f : ℕ → ℕ, (∀ n, IsGreatest {m : ℕ | Nonempty (EdgeMagic n m)} (f n)) ∧
      ∃ c : ℝ, Tendsto (fun n : ℕ => (f n:ℝ)/(n:ℝ)^2) atTop (𝓝 c) :=
  ⟨M, isGreatest_M, problem7⟩

end Pikhurko

/-! ## 12. Equivalence with Mathlib simple graphs and their unordered edge sets -/

namespace Pikhurko



theorem Attainable.index {n m : ℕ} (h : Attainable n m) :
    Nonempty (EdgeMagic n m) := by
  classical
  obtain ⟨G,card,L,s,law⟩ := h
  let E : Fin m ≃ ↥G.edgeSet := (Finite.equivFinOfCardEq card).symm
  let T := (Equiv.sumCongr (Equiv.refl (Fin n)) E).trans L
  have order (x : Sym2 (Fin n)) (hx : x ∈ G.edgeSet) : x.inf < x.sup := by
    induction x using Sym2.ind with
    | _ a b => exact inf_lt_sup.mpr (G.mem_edgeSet.mp hx).ne
  refine ⟨⟨fun i => ((E i).val.inf,(E i).val.sup), fun i => order _ (E i).property, ?_,
    fun z => (T z).val, Subtype.val_injective.comp T.injective, ?_, s, fun i => law (E i)⟩⟩
  · intro i j eq
    apply E.injective
    exact Subtype.ext (Sym2.inf_eq_inf_and_sup_eq_sup.mp (Prod.mk.inj eq))
  · intro y
    constructor
    · rintro ⟨z,rfl⟩
      exact (T z).property
    · intro hy
      obtain ⟨z,he⟩ := T.surjective ⟨y,hy⟩
      exact ⟨z,congrArg Subtype.val he⟩

theorem EdgeMagic.attainable {n m : ℕ} (g : EdgeMagic n m) : Attainable n m := by
  classical
  let edge := fun e => s((g.ends e).1,(g.ends e).2)
  let G := SimpleGraph.fromEdgeSet (Set.range edge)
  have mem (e) : edge e ∈ G.edgeSet :=
    G.mem_edgeSet.mpr ⟨⟨e,rfl⟩,(g.ordered e).ne⟩
  let f : Fin m → ↥G.edgeSet := fun e => ⟨edge e,mem e⟩
  have lo (e) : (f e).val.inf = (g.ends e).1 := inf_eq_left.mpr (g.ordered e).le
  have hi (e) : (f e).val.sup = (g.ends e).2 := sup_eq_right.mpr (g.ordered e).le
  have inj : Function.Injective f := by
    intro a b eq
    apply g.simple
    exact Prod.ext (by rw [← lo,← lo,eq]) (by rw [← hi,← hi,eq])
  have sur : Function.Surjective f := by
    intro e
    have sub : G.edgeSet ⊆ Set.range edge := by
      unfold G
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      exact fun _ h => h.1
    obtain ⟨j,hj⟩ := sub e.property
    exact ⟨j,Subtype.ext hj⟩
  let E : Fin m ≃ ↥G.edgeSet := Equiv.ofBijective f ⟨inj,sur⟩
  let lab : Fin n ⊕ Fin m → ↥(Set.Icc (1:ℤ) ((n:ℤ)+m)) :=
    fun z => ⟨g.label z,(g.range _).mp ⟨z,rfl⟩⟩
  have bij : Function.Bijective lab := by
    refine ⟨fun _ _ eq => g.injective (congrArg Subtype.val eq),?_⟩
    intro y
    obtain ⟨z,hz⟩ := (g.range y.val).mpr y.property
    exact ⟨z,Subtype.ext hz⟩
  let L := (Equiv.sumCongr (Equiv.refl (Fin n)) E.symm).trans (Equiv.ofBijective lab bij)
  refine ⟨G,(Nat.card_congr E.symm).trans (Nat.card_fin _),L,g.magic,?_⟩
  intro e
  obtain ⟨i,rfl⟩ := E.surjective e
  change g.label (.inl (f i).val.inf) + g.label (.inl (f i).val.sup) +
      g.label (.inr (E.symm (E i))) = g.magic
  rw [lo,hi,E.symm_apply_apply]
  exact g.law i

theorem attainable_iff (n m : ℕ) :
    Attainable n m ↔ Nonempty (EdgeMagic n m) :=
  ⟨Attainable.index,fun ⟨g⟩ => g.attainable⟩

theorem graph_maximum (n : ℕ) : IsGreatest {m : ℕ | Attainable n m} (M n) := by
  simp only [attainable_iff]
  exact isGreatest_M n

end Pikhurko
end

open Pikhurko

theorem solution :
    ∃ c : ℝ, Tendsto (fun n : ℕ => ((sSup {m : ℕ | Attainable n m}:ℕ):ℝ)/(n:ℝ)^2)
      atTop (𝓝 c) := by
  have eq (n : ℕ) : sSup {m : ℕ | Attainable n m} = M n := (graph_maximum n).csSup_eq
  simp only [eq]
  exact problem7
