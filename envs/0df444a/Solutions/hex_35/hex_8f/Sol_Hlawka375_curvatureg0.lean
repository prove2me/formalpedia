-- Prove2me | solution 1 for Hlawka375.curvatureg0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T18:15:10.358893+00:00
-- url     : https://prove2.me/submissions/c8a1009e-27ad-4756-9cff-1e04326ed7fa

import Definitions.hex_67.hex_a4.Def_HlawkaSchatten_DiagonalConstruction_BoxHessian
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_a5.hex_4e.Def_HlawkaSchatten_DiagonalConstruction_Coordinates
import Definitions.hex_db.hex_77.Def_HlawkaSchatten_DiagonalConstruction_Normalization
import Definitions.hex_ce.hex_15.Def_HlawkaSchatten_DiagonalCutoff4_Localization
import Definitions.hex_45.hex_33.Def_HlawkaSchatten_DiagonalCutoff6_Localization
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Definitions.hex_0b.hex_49.Def_HlawkaSchatten_DiagonalConstruction_ScalarBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Complex.ExponentialBounds
import Definitions.hex_40.hex_83.Def_HlawkaSchatten_DiagonalConstruction_Localization
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_ee.hex_94.Def_HlawkaSchatten_DiagonalConstruction_BoxGeometry
import Definitions.hex_da.hex_95.Def_HlawkaSchatten_DiagonalConstruction_BoxCoordinates
import Mathlib.Tactic.GCongr
import Definitions.hex_14.hex_9c.Def_HlawkaSchatten_DiagonalConstruction_BoxConvexity
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option Elab.async false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

section

open scoped BigOperators

namespace HlawkaSchatten.MatrixCertificate

noncomputable def quadratic {n : ℕ} (H : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * x i * x j

def scaledSchur {n : ℕ} (A : Fin (n+1) → Fin (n+1) → ℤ) (i j : Fin n) : ℤ :=
  A 0 0 * A i.succ j.succ - A 0 i.succ * A 0 j.succ

def check : (n : ℕ) → (Fin n → Fin n → ℤ) → Bool
  | 0, _ => true
  | n+1, A => decide (0 < A 0 0) && check n (scaledSchur A)

private theorem completeSquare {n : ℕ} (H : Fin (n+1) → Fin (n+1) → ℝ)
    (hH : ∀ i j, H i j = H j i) (x : Fin (n+1) → ℝ) :
    H 0 0 * quadratic H x =
      (H 0 0 * x 0 + ∑ i : Fin n, H 0 i.succ * x i.succ)^2 +
      quadratic (fun i j : Fin n => H 0 0 * H i.succ j.succ - H 0 i.succ * H 0 j.succ)
        (fun i : Fin n => x i.succ) := by
  let C := ∑ i : Fin n, H 0 i.succ*x i.succ
  let D := ∑ i : Fin n, ∑ j : Fin n, H i.succ j.succ*x i.succ*x j.succ
  have hr : (∑ j : Fin n, H 0 j.succ*x 0*x j.succ) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc : (∑ i : Fin n, H i.succ 0*x i.succ*x 0) = x 0*C := by
    simp only [C, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hH i.succ 0]
    ring
  have hsplit : quadratic H x = H 0 0*x 0*x 0+x 0*C+x 0*C+D := by
    unfold quadratic
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ,Finset.sum_add_distrib]
    rw [hr,hc]
    simp [D,add_assoc]
  have hd' : (∑ i : Fin n, ∑ j : Fin n, H 0 0*H i.succ j.succ*x i.succ*x j.succ) = H 0 0*D := by
    simp only [D,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hc' : (∑ i : Fin n, ∑ j : Fin n, H 0 i.succ*H 0 j.succ*x i.succ*x j.succ) = C*C := by
    simp only [C,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hS : quadratic (fun i j : Fin n => H 0 0*H i.succ j.succ-H 0 i.succ*H 0 j.succ)
      (fun i : Fin n => x i.succ) = H 0 0*D-C*C := by
    simp only [quadratic,sub_mul,Finset.sum_sub_distrib,hd',hc']
  rw [hsplit,hS]
  change H 0 0*(H 0 0*x 0*x 0+x 0*C+x 0*C+D) = (H 0 0*x 0+C)^2+(H 0 0*D-C*C)
  ring

theorem sound (n : ℕ) (A : Fin n → Fin n → ℤ) (hA : ∀ i j, A i j = A j i)
    (hcheck : check n A = true) (x : Fin n → ℝ) :
    0 ≤ quadratic (fun i j => (A i j : ℝ)) x := by
  induction n with
  | zero => simp [quadratic]
  | succ n ih =>
      have recorded : (decide (0 < A 0 0) && check n (scaledSchur A)) = true := hcheck
      have h := Bool.and_eq_true_iff.mp recorded
      have ha : (0:ℝ) < (A 0 0 : ℝ) := by exact_mod_cast of_decide_eq_true h.1
      have hS (i j : Fin n) : scaledSchur A i j = scaledSchur A j i := by
        unfold scaledSchur
        rw [hA i.succ j.succ,mul_comm (A 0 i.succ) (A 0 j.succ)]
      have hq := ih (scaledSchur A) hS h.2 (fun i : Fin n => x i.succ)
      simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using (show 0 ≤ quadratic _ x from by
        refine nonneg_of_mul_nonneg_left ?_ ha
        rw [mul_comm,completeSquare (fun i j => (A i j : ℝ)) (fun i j => by rw [hA i j]) x]
        exact add_nonneg (sq_nonneg _) (by simpa only [scaledSchur,Int.cast_sub,Int.cast_mul] using hq))


end HlawkaSchatten.MatrixCertificate
end

section

/- Portions adapted from the accepted Prove2Me proofs e2a20870, 936285f6, 5be64096 and 80c17568 (Apache-2.0). -/
/- Generic norm facts retain Apache-2.0 attribution to Ezzeri Esa,
bwdaugherty and Yuxuan Xu. All new numerical implications are checked below. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace HlawkaSchatten.DiagonalConstruction

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

/-- The coordinate `p`-norm is nonnegative. -/
theorem lpNorm_nonneg (p : ℝ) (x : ι → E) : 0 ≤ lpNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _

/-- The coordinate `p`-norm agrees with the `PiLp` norm. -/
theorem lpNorm_eq_piLp {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = ‖WithLp.toLp (ENNReal.ofReal p) x‖ := by
  rw [PiLp.norm_eq_sum (by simpa only [ENNReal.toReal_ofReal hp.le] using hp)]
  simp [lpNorm, ENNReal.toReal_ofReal hp.le]

/-- The `p`-norm of zero is zero. -/
@[simp]
theorem lpNorm_zero {p : ℝ} (hp : 0 < p) : lpNorm p (0 : ι → E) = 0 := by
  simp [lpNorm, hp.ne']

/-- The `p`-norm is invariant under negation. -/
@[simp]
theorem lpNorm_neg (p : ℝ) (x : ι → E) : lpNorm p (-x) = lpNorm p x := by
  simp [lpNorm]

/-- Minkowski's inequality for the coordinate `p`-norm. -/
theorem lpNorm_add {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    lpNorm p (x + y) ≤ lpNorm p x + lpNorm p y := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  simpa only [lpNorm_eq_piLp hp0, ← WithLp.toLp_add] using
    norm_add_le (WithLp.toLp (ENNReal.ofReal p) x) (WithLp.toLp (ENNReal.ofReal p) y)

/-- Each coordinate norm is at most the `p`-norm. -/
theorem norm_apply_le_lpNorm {p : ℝ} (hp : 1 ≤ p) (x : ι → E) (i : ι) :
    ‖x i‖ ≤ lpNorm p x := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  rw [lpNorm_eq_piLp hp0]
  exact PiLp.norm_apply_le (WithLp.toLp (ENNReal.ofReal p) x) i

/-- Raising the `p`-norm to the `p`-th power recovers the sum of `p`-th powers. -/
theorem lpNorm_rpow {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x ^ p = ∑ i, ‖x i‖ ^ p := by
  unfold lpNorm
  rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
  rw [one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm vanishes iff the vector is zero. -/
theorem lpNorm_eq_zero_iff {p : ℝ} (hp : 0 < p) (x : ι → E) :
    lpNorm p x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hs : (∑ i, ‖x i‖ ^ p) = 0 := by
      rw [← lpNorm_rpow hp x, h, Real.zero_rpow hp.ne']
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ Finset.univ) ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)).mp hs
    funext i
    exact norm_eq_zero.mp ((Real.rpow_eq_zero (norm_nonneg (x i)) hp.ne').mp
      (hi i (Finset.mem_univ i)))
  · rintro rfl
    exact lpNorm_zero hp

/-- A nonzero vector has strictly positive `p`-norm. -/
theorem lpNorm_pos {p : ℝ} (hp : 0 < p) {x : ι → E} (hx : x ≠ 0) :
    0 < lpNorm p x :=
  lt_of_le_of_ne (lpNorm_nonneg p x) (Ne.symm ((lpNorm_eq_zero_iff hp x).not.mpr hx))

/-- The `p`-norm of a constant vector. -/
theorem lpNorm_const {p : ℝ} (hp : 0 < p) (x : E) :
    lpNorm p (fun _ : ι ↦ x) = (Fintype.card ι : ℝ) ^ (1 / p) * ‖x‖ := by
  unfold lpNorm
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _),
    ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The `p`-norm scales homogeneously. -/
theorem lpNorm_smul [NormedSpace ℝ E] {p : ℝ} (hp : 0 < p)
    (c : ℝ) (x : ι → E) : lpNorm p (c • x) = |c| * lpNorm p x := by
  unfold lpNorm
  simp only [Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), ← Finset.mul_sum]
  rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The coordinate `p`-norm is convex for `p ≥ 1`. -/
theorem convexOn_lpNorm [NormedSpace ℝ E] {p : ℝ} (hp : 1 ≤ p) :
    ConvexOn ℝ Set.univ (lpNorm p : (ι → E) → ℝ) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have hp0 := zero_lt_one.trans_le hp
  simpa only [lpNorm_smul hp0, abs_of_nonneg ha, abs_of_nonneg hb, smul_eq_mul]
    using lpNorm_add hp (a • x) (b • y)

/-- The coordinate `p`-norm is continuous. -/
theorem continuous_lpNorm {p : ℝ} (hp : 0 < p) :
    Continuous (lpNorm p : (ι → E) → ℝ) := by
  exact (continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).norm.rpow_const (fun _ ↦ Or.inr hp.le)).rpow_const
      (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- The `p`-norm is at most `n^(1/p) * M` when each coordinate norm is at most `M`. -/
theorem lpNorm_le_card_root_mul {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M)
    (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ M) :
    lpNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * M := by
  have hsum : (∑ i, ‖x i‖ ^ p) ≤ (Fintype.card ι : ℝ) * M ^ p := by
    calc
      _ ≤ ∑ _ : ι, M ^ p :=
        Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (norm_nonneg _) (hx i) hp.le
      _ = _ := by simp
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg hM _),
    ← Real.rpow_mul hM, mul_one_div_cancel hp.ne', Real.rpow_one] at h
  exact h

/-- The `p`-norm of real coordinates equals the `p`-norm of their complex embeddings. -/
theorem lpNorm_ofReal (p : ℝ) (x : ι → ℝ) :
    lpNorm p (fun i ↦ (x i : ℂ)) = lpNorm p x := by
  simp [lpNorm]

/-- Appending zero coordinates does not change the `p`-norm. -/
theorem lpNorm_fin_append_zero {p : ℝ} (hp : 0 < p) {n : ℕ}
    (x : Fin n → E) (m : ℕ) :
    lpNorm p (Fin.append x (0 : Fin m → E)) = lpNorm p x := by
  simp [lpNorm, Fin.sum_univ_add, hp.ne']

/-- A Hlawka constant in dimension `n` is also admissible in every lower dimension. -/
theorem hasHlawkaConstant_fin_of_le {p C : ℝ} (hp : 0 < p)
    {m n : ℕ} (hn : m ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin m → E) → ℝ) C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro x y z
  have h := hC (Fin.append x (0 : Fin k → E))
    (Fin.append y (0 : Fin k → E)) (Fin.append z (0 : Fin k → E))
  have hadd (u v : Fin m → E) :
      Fin.append u (0 : Fin k → E) + Fin.append v (0 : Fin k → E) =
        Fin.append (u + v) (0 : Fin k → E) := by
    ext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_fin_append_zero hp] using h

/-- A Hlawka constant in dimension `n ≥ 3` is admissible in dimension 3. -/
theorem hasHlawkaConstant_fin_three_of_ge {p C : ℝ} (hp : 0 < p)
    {n : ℕ} (hn : 3 ≤ n)
    (hC : HasHlawkaConstant (lpNorm p : (Fin n → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C :=
  hasHlawkaConstant_fin_of_le hp hn hC

/-- The `p`-norm is invariant under coordinate permutation. -/
theorem lpNorm_comp_equiv {κ : Type*} [Fintype κ]
    (p : ℝ) (x : κ → E) (e : ι ≃ κ) : lpNorm p (x ∘ e) = lpNorm p x := by
  unfold lpNorm
  congr 1
  exact e.sum_comp (fun i ↦ ‖x i‖ ^ p)

/-- The `p`-norm restricted to a subtype equals the full norm when unsupported entries vanish. -/
theorem lpNorm_subtype {p : ℝ} (hp : 0 < p) (x : ι → E)
    (P : ι → Prop) [DecidablePred P] (hx : ∀ i, ¬P i → x i = 0) :
    lpNorm p (fun i : Subtype P ↦ x i.1) = lpNorm p x := by
  unfold lpNorm
  congr 1
  have hzero : (∑ i : {i : ι // ¬P i}, ‖x i.1‖ ^ p) = 0 := by
    exact Finset.sum_eq_zero fun i _ ↦ by simp [hx i.1 i.2, hp.ne']
  rw [← Fintype.sum_subtype_add_sum_subtype P (fun i ↦ ‖x i‖ ^ p), hzero, add_zero]

/-- A Hlawka constant in dimension 3 lifts to any index type of cardinality at most 3. -/
theorem hasHlawkaConstant_of_card_le_three {p C : ℝ} (hp : 0 < p)
    (hcard : Fintype.card ι ≤ 3)
    (hC : HasHlawkaConstant (lpNorm p : (Fin 3 → E) → ℝ) C) :
    HasHlawkaConstant (lpNorm p : (ι → E) → ℝ) C := by
  let e := (Fintype.equivFin ι).symm
  have hf := hasHlawkaConstant_fin_of_le hp hcard hC
  intro x y z
  have h := hf (x ∘ e) (y ∘ e) (z ∘ e)
  have hadd (u v : ι → E) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
  simpa only [tripleGap, pairGapSum, pairGap, hadd, lpNorm_comp_equiv] using h

/-- The pair deficit is nonneg for `p ≥ 1` by Minkowski. -/
theorem pairGap_nonneg {p : ℝ} (hp : 1 ≤ p) (x y : ι → E) :
    0 ≤ pairGap (lpNorm p) x y := sub_nonneg.mpr (lpNorm_add hp x y)

/-- The sum of pair deficits is nonneg for `p ≥ 1`. -/
theorem pairGapSum_nonneg {p : ℝ} (hp : 1 ≤ p) (x y z : ι → E) :
    0 ≤ pairGapSum (lpNorm p) x y z :=
  add_nonneg (add_nonneg (pairGap_nonneg hp x y) (pairGap_nonneg hp x z))
    (pairGap_nonneg hp y z)

end HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff12
theorem norm_cap_of_power_budget {p a U : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hU : 0 ≤ U) (b x : Fin 3 → ℝ)
    (hb0 : ∀ i, 0 ≤ b i) (hb1 : ∀ i, b i ≤ 1)
    (hx : ∀ i, |x i| ≤ U*b i) (hbudget : (∑ i, (b i)^a) ≤ 1) :
    lpNorm p x ≤ U := by
  have hs : (∑ i, (b i)^p) ≤ 1 :=
    (Finset.sum_le_sum fun i _ => Real.rpow_le_rpow_of_exponent_ge'
      (hb0 i) (hb1 i) ha hap).trans hbudget
  have hsum : (∑ i, ‖x i‖^p) ≤ U^p := by
    calc
      _ ≤ ∑ i, U^p*(b i)^p := by
        apply Finset.sum_le_sum
        intro i _
        rw [Real.norm_eq_abs, ← Real.mul_rpow hU (hb0 i)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hx i) hp.le
      _ = U^p*(∑ i, (b i)^p) := by rw [Finset.mul_sum]
      _ ≤ U^p*1 := mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hU p)
      _ = U^p := mul_one _
  have h := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (norm_nonneg (x i)) p)
    hsum (one_div_nonneg.mpr hp.le)
  rw [one_div, Real.rpow_rpow_inv hU hp.ne'] at h
  simpa only [lpNorm, one_div] using h
end HlawkaSchatten.DiagonalCutoff12
namespace HlawkaSchatten.DiagonalCutoff6
theorem norm_cap_power_sum {p a C : ℝ} (hp : 0 < p) (ha : 0 ≤ a)
    (hap : a ≤ p) (hC : 0 < C) (x : Fin 3 → ℝ)
    (hx : ∀ i, |x i| ≤ C) (hbudget : (∑ i, |x i|^a) ≤ C^a) :
    lpNorm p x ≤ C := by
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget hp ha hap hC.le
    (fun i => |x i|/C) x
  · intro i; positivity
  · intro i; exact (div_le_one hC).mpr (hx i)
  · intro i; rw [mul_div_cancel₀ _ hC.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hC.le]
    rw [← Finset.sum_div]
    exact (div_le_one (Real.rpow_pos_of_pos hC a)).mpr hbudget
end HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalConstruction
theorem cyclicA_pos {p t : ℝ} (ht : 0 ≤ t) : 0 < cyclicA p t := by
  unfold cyclicA
  exact Real.rpow_pos_of_pos (by positivity) _

/-- The cyclic pair-sum norm is nonneg. -/
theorem cyclicB_nonneg (p t : ℝ) : 0 ≤ cyclicB p t := by
  unfold cyclicB
  positivity

/-- Raising `cyclicA` to the `p`-th power recovers `t^p + 2`. -/
theorem cyclicA_rpow {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    cyclicA p t ^ p = t ^ p + 2 := by
  rw [cyclicA, ← Real.rpow_mul (by positivity : 0 ≤ t ^ p + 2),
    one_div_mul_cancel hp.ne', Real.rpow_one]

/-- Raising `cyclicB` to the `p`-th power recovers `2|1-t|^p + 2^p`. -/
theorem cyclicB_rpow {p : ℝ} (hp : 0 < p) (t : ℝ) :
    cyclicB p t ^ p = 2 * |1 - t| ^ p + (2 : ℝ) ^ p := by
  rw [cyclicB, ← Real.rpow_mul (by positivity :
    0 ≤ 2 * |1 - t| ^ p + (2 : ℝ) ^ p), one_div_mul_cancel hp.ne', Real.rpow_one]

/-- The denominator of the cyclic ratio is strictly positive for `p > 1`. -/
theorem cyclic_denominator_pos {p t : ℝ} (hp : 1 < p) (ht : 0 ≤ t) :
    0 < 6 * cyclicA p t - 3 * cyclicB p t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have habs : |1 - t| ^ p ≤ 1 + t ^ p := by
    rcases le_total t 1 with h | h
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ 1 by rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith) hp0.le
      rw [Real.one_rpow] at hpow
      linarith [Real.rpow_nonneg ht p]
    · have hpow := Real.rpow_le_rpow (abs_nonneg (1 - t))
        (show |1 - t| ≤ t by rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith) hp0.le
      linarith
  have htwo : (2 : ℝ) < (2 : ℝ) ^ p := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hp
  have hlt : cyclicB p t ^ p < (2 * cyclicA p t) ^ p := by
    rw [cyclicB_rpow hp0, Real.mul_rpow (by norm_num) (cyclicA_pos ht).le,
      cyclicA_rpow hp0 ht]
    nlinarith [Real.rpow_nonneg ht p]
  have h := (Real.rpow_lt_rpow_iff (cyclicB_nonneg p t)
    (mul_nonneg (by norm_num) (cyclicA_pos ht).le) hp0).mp hlt
  linarith

/-- `cyclicA p` is continuous in `t`. -/
theorem continuous_cyclicA {p : ℝ} (hp : 0 < p) : Continuous (cyclicA p) := by
  exact ((Real.continuous_rpow_const hp.le).add continuous_const).rpow_const
    (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))

/-- `cyclicB p` is continuous in `t`. -/
theorem continuous_cyclicB {p : ℝ} (hp : 0 < p) : Continuous (cyclicB p) := by
  apply Continuous.rpow_const _ (fun _ ↦ Or.inr (one_div_nonneg.mpr hp.le))
  exact (continuous_const.mul
    ((continuous_const.sub continuous_id).abs.rpow_const
      (fun _ ↦ Or.inr hp.le))).add continuous_const

/-- `cyclicRatio p` is continuous on `[0, ∞)`. -/
theorem continuousOn_cyclicRatio {p : ℝ} (hp : 1 < p) :
    ContinuousOn (cyclicRatio p) (Set.Ici 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  apply ContinuousOn.div
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_const.sub continuous_id).abs)).continuousOn
  · exact ((continuous_const.mul (continuous_cyclicA hp0)).sub
      (continuous_const.mul (continuous_cyclicB hp0))).continuousOn
  · intro t ht
    exact (cyclic_denominator_pos hp ht).ne'

/-- The cyclic constant is attained at some `t ∈ [1/2, 2]`. -/
theorem cyclic_maximum_attained {p : ℝ} (hp : 1 < p) :
    ∃ t ∈ Set.Icc (1 / 2 : ℝ) 2, cyclicRatio p t = cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun t ht ↦ by
      simp only [Set.mem_Ici]; linarith [ht.1])
  obtain ⟨t, ht, heq⟩ := isCompact_Icc.exists_sSup_image_eq
    (Set.nonempty_Icc.mpr (by norm_num : (1 / 2 : ℝ) ≤ 2)) hc
  exact ⟨t, ht, heq.symm⟩

/-- Every cyclic ratio on `[1/2, 2]` is at most `cyclicConstant p`. -/
theorem cyclicRatio_le_constant {p t : ℝ} (hp : 1 < p)
    (ht : t ∈ Set.Icc (1 / 2 : ℝ) 2) : cyclicRatio p t ≤ cyclicConstant p := by
  have hc := (continuousOn_cyclicRatio hp).mono
    (show Set.Icc (1 / 2 : ℝ) 2 ⊆ Set.Ici 0 from fun s hs ↦ by
      simp only [Set.mem_Ici]; linarith [hs.1])
  exact le_csSup (isCompact_Icc.image_of_continuousOn hc).bddAbove
    (Set.mem_image_of_mem (cyclicRatio p) ht)

/-- At `t = 2`, the cyclic ratio equals 1. -/
theorem cyclicRatio_two (p : ℝ) : cyclicRatio p 2 = 1 := by
  have hA : 0 < cyclicA p 2 := cyclicA_pos (by norm_num)
  have hB : cyclicB p 2 = cyclicA p 2 := by
    norm_num [cyclicA, cyclicB, add_comm]
  rw [cyclicRatio, hB]
  norm_num only [sub_self, abs_zero, mul_zero, sub_zero]
  have hden : 6 * cyclicA p 2 - 3 * cyclicA p 2 = 3 * cyclicA p 2 := by ring
  rw [hden, div_self (by positivity)]

/-- The cyclic constant is at least 1. -/
theorem one_le_cyclicConstant {p : ℝ} (hp : 1 < p) : 1 ≤ cyclicConstant p := by
  rw [← cyclicRatio_two p]
  exact cyclicRatio_le_constant hp (by norm_num)


end HlawkaSchatten.DiagonalConstruction

set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6

namespace HlawkaSchatten.DiagonalCutoff4

theorem cyclicA_eq_norm {p t : ℝ} (ht : 0 ≤ t) :
    cyclicA p t = lpNorm p ![t,1,1] := by
  simp only [cyclicA,lpNorm,Fin.sum_univ_three]
  congr 1
  change t^p+2=‖t‖^p+‖(1:ℝ)‖^p+‖(1:ℝ)‖^p
  simp [Real.norm_eq_abs,abs_of_nonneg ht]
  ring

theorem cyclicB_eq_norm (p t : ℝ) :
    cyclicB p t = lpNorm p ![2,1-t,1-t] := by
  simp only [cyclicB,lpNorm,Fin.sum_univ_three]
  congr 1
  change 2*|1-t|^p+2^p=‖(2:ℝ)‖^p+‖1-t‖^p+‖1-t‖^p
  norm_num only [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

/-- A witness bound retaining the small positive tails in the pair norm. -/
theorem cyclicConstant_lower_from_bounds {p k t AU CU BL : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hk : 1/2 ≤ k)
    (hA : cyclicA p t ≤ AU) (hC : (3 : ℝ)^(1/p) ≤ CU) (hB : BL ≤ cyclicB p t)
    (hmargin : (6*k-3)*AU+CU*(2-t) < 3*k*BL) :
    k < cyclicConstant p := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*k-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*k by linarith)
  have hratio : k < cyclicRatio p t := by
    rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),lt_div_iff₀ hden]
    nlinarith only [h1,h2,h3,hmargin]
  exact hratio.trans_le (cyclicRatio_le_constant hp ht)

/-- An affine supporting line for the singleton norm and a uniform pair cap
give a one-dimensional interval bound for the cyclic quotient. -/
theorem cyclicRatio_upper_from_affine {p t K alpha beta CL BU : ℝ}
    (hp : 1 < p) (ht : t ∈ Set.Icc (1/2 : ℝ) 2) (hK : 1/2 ≤ K)
    (hA : alpha*t+beta ≤ cyclicA p t) (hC : CL ≤ (3 : ℝ)^(1/p))
    (hB : cyclicB p t ≤ BU)
    (hmargin : 3*K*BU ≤ (6*K-3)*(alpha*t+beta)+CL*(2-t)) :
    cyclicRatio p t ≤ K := by
  have hden := cyclic_denominator_pos hp (show 0 ≤ t by linarith [ht.1])
  have h1 := mul_le_mul_of_nonneg_left hA (show 0 ≤ 6*K-3 by linarith)
  have h2 := mul_le_mul_of_nonneg_right hC (show 0 ≤ 2-t by linarith [ht.2])
  have h3 := mul_le_mul_of_nonneg_left hB (show 0 ≤ 3*K by linarith)
  rw [cyclicRatio,abs_of_nonneg (show 0 ≤ 2-t by linarith [ht.2]),div_le_iff₀ hden]
  nlinarith only [h1,h2,h3,hmargin]

theorem cyclicConstant_upper_of_ratios {p K : ℝ} (hp : 1 < p)
    (h : ∀ t ∈ Set.Icc (1/2 : ℝ) 2, cyclicRatio p t ≤ K) :
    cyclicConstant p ≤ K := by
  obtain ⟨t,ht,he⟩ := cyclic_maximum_attained hp
  rw [← he]
  exact h t ht

theorem cyclicA_cap_from_power {p a t C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (ht : 0 ≤ t) (htC : t ≤ C) (hC : 1 ≤ C)
    (hbudget : t^a+2 ≤ C^a) : cyclicA p t ≤ C := by
  rw [cyclicA_eq_norm ht]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp [abs_of_nonneg ht] <;> linarith
  · simp [Fin.sum_univ_three,abs_of_nonneg ht]
    nlinarith only [hbudget]

theorem cyclicB_cap_from_power {p a t H C : ℝ}
    (hp : 0 < p) (ha : 0 ≤ a) (hap : a ≤ p)
    (hH : 0 ≤ H) (hHC : H ≤ C) (hC : 2 ≤ C) (ht : |1-t| ≤ H)
    (hbudget : (2 : ℝ)^a+2*H^a ≤ C^a) : cyclicB p t ≤ C := by
  rw [cyclicB_eq_norm]
  apply norm_cap_power_sum hp ha hap (by linarith)
  · intro i; fin_cases i <;> simp <;> linarith
  · have htail := Real.rpow_le_rpow (abs_nonneg (1-t)) ht ha
    simp [Fin.sum_univ_three]
    nlinarith only [htail,hbudget]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
def permutation3 : Fin 6 → Equiv.Perm (Fin 3) := ![
  Equiv.refl _, Equiv.swap 1 2, Equiv.swap 0 1,
  (Equiv.swap 1 2).trans (Equiv.swap 0 1),
  (Equiv.swap 0 1).trans (Equiv.swap 1 2), Equiv.swap 0 2]

end HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.DiagonalCutoff4
theorem lpNorm_antitone_exponent_three {p q : ℝ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (X : Fin 3 → ℝ) : lpNorm q X ≤ lpNorm p X := by
  by_cases hX : X = 0
  · simp [hX,lpNorm_zero (show 0 < p by linarith),lpNorm_zero (show 0 < q by linarith)]
  have hp₀ : 0 < p := by linarith
  have hN := lpNorm_pos hp₀ hX
  apply HlawkaSchatten.DiagonalCutoff12.norm_cap_of_power_budget (a := p)
    (hp₀.trans_le hpq) hp₀.le hpq hN.le (fun i => |X i| / lpNorm p X) X
  · intro i; positivity
  · intro i; apply (div_le_one hN).mpr
    simpa only [Real.norm_eq_abs] using norm_apply_le_lpNorm hp X i
  · intro i; rw [mul_div_cancel₀ _ hN.ne']
  · simp_rw [Real.div_rpow (abs_nonneg _) hN.le, ← Finset.sum_div]
    rw [lpNorm_rpow hp₀]
    simp only [Real.norm_eq_abs]
    have hm : (∑ i : Fin 3, |X i| ^ p) ≠ 0 := by
      rw [← show lpNorm p X ^ p = ∑ i : Fin 3, |X i| ^ p by simpa [Real.norm_eq_abs] using lpNorm_rpow hp₀ X]
      positivity
    rw [div_self hm]

end HlawkaSchatten.DiagonalCutoff4
end

section


/- Derivative facts adapted from the Prove2Me submissions 4753aff4-c621-4df6-9535-63c865f87fd0
   and de577b6b-0253-45ac-9b17-ccf002bb69a6. Authors Ezzeri Esa, bwdaugherty and Yuxuan Xu.
   Distributed under Apache-2.0. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set Filter Topology
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace HlawkaSchatten.DiagonalConstruction

variable {ι : Type*} [Fintype ι]

/-- The power sum is nonneg. -/
theorem powerSum_nonneg (p : ℝ) (v : ι → ℝ) : 0 ≤ powerSum p v :=
  Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg (v i)) p

/-- The power sum equals the `p`-norm raised to `p`. -/
theorem powerSum_eq_lpNorm_rpow {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v = lpNorm p v ^ p := by
  rw [lpNorm_rpow hp]
  rfl

/-- The power sum is strictly positive for nonzero `v`. -/
theorem powerSum_pos {p : ℝ} (hp : 0 < p) {v : ι → ℝ} (hv : v ≠ 0) : 0 < powerSum p v := by
  rw [powerSum_eq_lpNorm_rpow hp]
  exact Real.rpow_pos_of_pos (lpNorm_pos hp hv) p

omit [Fintype ι] in
private theorem abs_rpow_mul_sq {q : ℝ} (hq : 0 < q) (x : ℝ) :
    |x| ^ q * x ^ 2 = |x| ^ (q + 2) := by
  by_cases hx : x = 0
  · simp [hx, hq.ne', show q + 2 ≠ 0 by linarith]
  · rw [← sq_abs, ← Real.rpow_two, ← Real.rpow_add (abs_pos.mpr hx)]

/-- The quadratic form at `h = v` equals the power sum. -/
theorem powerQuad_self {p : ℝ} (hp : 2 < p) (v : ι → ℝ) :
    powerQuad p v v = powerSum p v := by
  unfold powerQuad powerSum
  apply Finset.sum_congr rfl
  intro i _
  simpa only [sub_add_cancel] using abs_rpow_mul_sq (by linarith : 0 < p - 2) (v i)

/-- The power residual decomposes into radial and tangential parts. -/
theorem powerResidual_eq {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerResidual p v h a = powerQuad p v h - 2 * a * powerPair p v h + a ^ 2 * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerResidual, powerQuad, powerPair, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The optimal radial coefficient minimizes the residual. -/
theorem powerResidual_radial {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) :
    powerResidual p v h (radialCoefficient p v h) =
      powerQuad p v h - powerPair p v h ^ 2 / powerSum p v := by
  rw [powerResidual_eq hp, radialCoefficient]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The residual at the optimal coefficient is minimal. -/
theorem powerResidual_min {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    powerResidual p v h (radialCoefficient p v h) ≤ powerResidual p v h a := by
  have hS := powerSum_pos (by linarith : 0 < p) hv
  rw [powerResidual_radial hp v h hv, powerResidual_eq hp]
  have hn := mul_nonneg hS.le (sq_nonneg (a - powerPair p v h / powerSum p v))
  have hmul : powerSum p v * (powerPair p v h / powerSum p v) = powerPair p v h :=
    mul_div_cancel₀ _ hS.ne'
  have hmul2 : powerSum p v * (powerPair p v h / powerSum p v) ^ 2 =
      powerPair p v h ^ 2 / powerSum p v := by field_simp
  nlinarith [congrArg (fun x : ℝ ↦ a * x) hmul]

/-- The power residual is nonneg. -/
theorem powerResidual_nonneg (p : ℝ) (v h : ι → ℝ) (a : ℝ) : 0 ≤ powerResidual p v h a :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg
    (Real.rpow_nonneg (abs_nonneg (v i)) (p - 2)) (sq_nonneg (h i - a * v i))

/-- The norm Hessian is nonneg for `p ≥ 1`. -/
theorem normHessian_nonneg {p : ℝ} (hp : 1 ≤ p) (v h : ι → ℝ) : 0 ≤ normHessian p v h :=
  mul_nonneg (mul_nonneg (sub_nonneg.mpr hp) (Real.rpow_nonneg (powerSum_nonneg p v) _))
    (powerResidual_nonneg p v h _)

/-- The norm Hessian is bounded by the power residual. -/
theorem normHessian_le_residual {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v h ≤ (p - 1) * powerSum p v ^ (1 / p - 1) * powerResidual p v h a := by
  exact mul_le_mul_of_nonneg_left (powerResidual_min hp v h hv a)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (powerSum_nonneg p v) _))

omit [Fintype ι] in
private theorem hasDerivAt_abs_power_slope {p : ℝ} (hp : 2 < p) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ |x| ^ (p - 2) * x) ((p - 1) * |x| ^ (p - 2)) x := by
  have hq : 0 < p-2 := by linarith
  by_cases hx : x = 0
  · subst x
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun t : ℝ ↦ t⁻¹ • (|0+t|^(p-2)*(0+t)-|0|^(p-2)*0)) =
        (fun t : ℝ ↦ |t|^(p-2)) := by
      funext t
      by_cases ht : t = 0
      · simp [ht,Real.zero_rpow hq.ne']
      · simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
        field_simp
    rw [he]
    have hc : ContinuousAt (fun t : ℝ ↦ |t|^(p-2)) 0 :=
      continuousAt_id.abs.rpow_const (Or.inr hq.le)
    simpa [Real.zero_rpow hq.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds
  · have h := ((hasDerivAt_abs hx).rpow_const (p := p-2)
      (Or.inl (abs_pos.mpr hx).ne')).mul (hasDerivAt_id x)
    have he : |x|^(p-2-1)*|x| = |x|^(p-2) := by
      rw [← Real.rpow_add_one (abs_pos.mpr hx).ne']
      congr 1
      ring
    have hsign : (SignType.sign x : ℝ)*x = |x| := by
      rcases lt_or_gt_of_ne hx with hn | hp
      · simp [hn, abs_of_neg hn]
      · simp [hp, abs_of_pos hp]
    have hd : ((SignType.sign x : ℝ)*(p-2)*|x|^(p-2-1))*x+|x|^(p-2)*1 =
        (p-1)*|x|^(p-2) := by
      calc
        _ = (p-2)*(|x|^(p-2-1)*((SignType.sign x : ℝ)*x))+|x|^(p-2) := by ring
        _ = (p-1)*|x|^(p-2) := by rw [hsign,he]; ring
    convert! h using 1
    simpa only [id_eq] using hd.symm


/-- Differentiability of the power sum along a line. -/
theorem hasDerivAt_powerSum_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerSum p (v + s • h))
      (p * powerPair p (v + t • h) h) t := by
  have hi (i : ι) : HasDerivAt (fun s : ℝ ↦ |v i + s * h i| ^ p)
      (p * |v i + t * h i| ^ (p - 2) * (v i + t * h i) * h i) t := by
    simpa only [one_mul, id_eq, Function.comp_def] using
      (hasDerivAt_abs_rpow _ hp).comp t (((hasDerivAt_id t).mul_const (h i)).const_add (v i))
  simpa only [powerSum, powerPair, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc] using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the first-order form along a line. -/
theorem hasDerivAt_powerPair_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ powerPair p (v + s • h) h)
      ((p - 1) * powerQuad p (v + t • h) h) t := by
  have hi (i : ι) := ((hasDerivAt_abs_power_slope hp (v i + t * h i)).comp t
    (((hasDerivAt_id t).mul_const (h i)).const_add (v i))).mul_const (h i)
  simpa only [powerPair, powerQuad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    pow_two, mul_assoc, Function.comp_def, id_eq, one_mul] using
      HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hi i)

/-- Differentiability of the `p`-norm along a line. -/
theorem hasDerivAt_lpNorm_line {p : ℝ} (hp : 1 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ lpNorm p (v + s • h)) (normSlope p (v + t • h) h) t := by
  have hp0 := zero_lt_one.trans hp
  have hh := (hasDerivAt_powerSum_line hp v h t).rpow_const (p := 1 / p)
    (Or.inl (powerSum_pos hp0 hv).ne')
  have he : p * powerPair p (v + t • h) h * (1 / p) * powerSum p (v + t • h) ^ (1 / p - 1) =
      normSlope p (v + t • h) h := by
    unfold normSlope
    field_simp
  convert hh using 1
  · rfl
  · exact he.symm

/-- Differentiability of the norm slope along a line. -/
theorem hasDerivAt_normSlope_line {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (t : ℝ)
    (hv : v + t • h ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ normSlope p (v + s • h) h) (normHessian p (v + t • h) h) t := by
  have hp0 : 0 < p := by linarith
  have hS := powerSum_pos hp0 hv
  have hh := ((hasDerivAt_powerSum_line (by linarith) v h t).rpow_const (p := 1 / p - 1)
    (Or.inl hS.ne')).mul (hasDerivAt_powerPair_line hp v h t)
  have hpow : powerSum p (v + t • h) ^ (1 / p - 1 - 1) =
      powerSum p (v + t • h) ^ (1 / p - 1) / powerSum p (v + t • h) := by
    rw [Real.rpow_sub hS, Real.rpow_one]
  have he : (p * powerPair p (v + t • h) h * (1 / p - 1) *
      powerSum p (v + t • h) ^ (1 / p - 1 - 1)) * powerPair p (v + t • h) h +
      powerSum p (v + t • h) ^ (1 / p - 1) * ((p - 1) * powerQuad p (v + t • h) h) =
        normHessian p (v + t • h) h := by
    rw [normHessian, powerResidual_radial (by linarith) _ _ hv, hpow]
    field_simp
    ring
  rwa [he] at hh

/-- The first-order form with a radial correction. -/
theorem powerPair_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (a : ℝ) :
    powerPair p v (h - a • v) = powerPair p v h - a * powerSum p v := by
  rw [← powerQuad_self hp v]
  simp only [powerPair, powerQuad, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- The norm Hessian with a radial correction. -/
theorem normHessian_sub_smul {p : ℝ} (hp : 2 < p) (v h : ι → ℝ) (hv : v ≠ 0) (a : ℝ) :
    normHessian p v (h - a • v) = normHessian p v h := by
  simp only [normHessian, powerResidual_radial hp v _ hv, powerPair_sub_smul hp]
  congr 1
  have hquad : powerQuad p v (h - a • v) = powerResidual p v h a := rfl
  rw [hquad, powerResidual_eq hp]
  field_simp [(powerSum_pos (by linarith : 0 < p) hv).ne']
  ring

/-- The `(p-1)/p`-th power of the power sum root. -/
theorem powerSum_root_pred {p : ℝ} (hp : 0 < p) (v : ι → ℝ) :
    powerSum p v ^ (1 / p - 1) = (lpNorm p v ^ (p - 1))⁻¹ := by
  rw [powerSum_eq_lpNorm_rpow hp, ← Real.rpow_mul (lpNorm_nonneg p v),
    show p * (1 / p - 1) = -(p - 1) by field_simp; ring,
    Real.rpow_neg (lpNorm_nonneg p v)]

/-- The norm Hessian as a ratio of quadratic form to power sum. -/
theorem normHessian_eq_div {p : ℝ} (hp : 0 < p) (v h : ι → ℝ) :
    normHessian p v h = (p - 1) / lpNorm p v ^ (p - 1) *
      powerResidual p v h (radialCoefficient p v h) := by
  rw [normHessian, powerSum_root_pred hp]
  rfl

end HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalRealBundle
open HlawkaSchatten.DiagonalConstruction
theorem totalTriple_eq (X : Triple) : totalTriple X = X 0 + X 1 + X 2 := by
  simp [totalTriple, Fin.sum_univ_three]
/-- The deficit expressed in terms of power sums. -/
theorem tripleDeficit_eq_sums (p K : ℝ) (X : Triple) :
    tripleDeficit p K X = (2 * K - 1) * (∑ j, lpNorm p (X j)) +
      lpNorm p (totalTriple X) - K * (∑ j, lpNorm p (pairTriple X j)) := by
  simp only [tripleDeficit, hlawkaDeficit, totalTriple_eq, pairTriple, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- The total of a linearly perturbed triple. -/
theorem totalTriple_add_smul (X Z : Triple) (t : ℝ) :
    totalTriple (X + t • Z) = totalTriple X + t • totalTriple Z := by
  simp [totalTriple, Finset.sum_add_distrib, Finset.smul_sum]

/-- The pairs of a linearly perturbed triple. -/
theorem pairTriple_add_smul (X Z : Triple) (t : ℝ) :
    pairTriple (X + t • Z) = pairTriple X + t • pairTriple Z := by
  ext j i
  fin_cases j <;> simp [pairTriple] <;> ring

/-- Differentiability of the deficit along a line. -/
theorem hasDerivAt_tripleDeficit_line {p : ℝ} (hp : 1 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ tripleDeficit p K (X + s • Z))
      (deficitSlope p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_lpNorm_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_lpNorm_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_lpNorm_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [tripleDeficit_eq_sums, deficitSlope, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Differentiability of the deficit slope along a line. -/
theorem hasDerivAt_deficitSlope_line {p : ℝ} (hp : 2 < p) (K : ℝ) (X Z : Triple) (t : ℝ)
    (hcol0 : ∀ j, (X + t • Z) j ≠ 0)
    (htotal0 : totalTriple (X + t • Z) ≠ 0)
    (hpair0 : ∀ j, pairTriple (X + t • Z) j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ deficitSlope p K (X + s • Z) Z)
      (deficitHessian p K (X + t • Z) Z) t := by
  have hcol (j : Fin 3) := hasDerivAt_normSlope_line hp (X j) (Z j) t
    (hcol0 j)
  have htotal := hasDerivAt_normSlope_line hp (totalTriple X) (totalTriple Z) t
    (by rw [← totalTriple_add_smul]; exact htotal0)
  have hpair (j : Fin 3) := hasDerivAt_normSlope_line hp (pairTriple X j) (pairTriple Z j) t
    (by change (pairTriple X + t • pairTriple Z) j ≠ 0
        rw [← pairTriple_add_smul]; exact hpair0 j)
  have h := (((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hcol j)).const_mul (2 * K - 1)).add
    htotal).sub ((HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hpair j)).const_mul K)
  convert! h using 1 <;>
    simp only [deficitSlope, deficitHessian, totalTriple_add_smul, pairTriple_add_smul,
      Pi.add_apply, Pi.smul_apply]
  rfl

/-- Continuity of the deficit functional. -/
theorem continuous_tripleDeficit {p : ℝ} (hp : 0 < p) (K : ℝ) :
    Continuous (tripleDeficit p K) := by
  have hc (j : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j)) :=
    (continuous_lpNorm hp).comp (continuous_apply j)
  have ht : Continuous (fun X : Triple ↦ lpNorm p (X 0 + X 1 + X 2)) :=
    (continuous_lpNorm hp).comp
      (((continuous_apply 0).add (continuous_apply 1)).add (continuous_apply 2))
  have hpairs (j k : Fin 3) : Continuous (fun X : Triple ↦ lpNorm p (X j + X k)) :=
    (continuous_lpNorm hp).comp ((continuous_apply j).add (continuous_apply k))
  exact ((continuous_const.mul (((hc 0).add (hc 1)).add (hc 2))).add ht).sub
    (continuous_const.mul (((hpairs 0 1).add (hpairs 0 2)).add (hpairs 1 2)))
end HlawkaSchatten.DiagonalRealBundle

open scoped BigOperators
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.HessianCertificate

noncomputable def crossSquare (p : ℝ) (v z : Fin 3 → ℝ) (i j : Fin 3) : ℝ :=
  |v i|^(p-2)*|v j|^(p-2)*(v i*z j-v j*z i)^2

noncomputable def crossSum (p : ℝ) (v z : Fin 3 → ℝ) : ℝ :=
  crossSquare p v z 0 1+crossSquare p v z 0 2+crossSquare p v z 1 2

theorem crossSum_eq {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) :
    crossSum p v z = powerSum p v*powerQuad p v z-powerPair p v z^2 := by
  rw [← powerQuad_self hp v]
  simp only [crossSum,crossSquare,powerQuad,powerPair,Fin.sum_univ_three]
  ring

theorem normHessian_cross {p : ℝ} (hp : 2 < p) (v z : Fin 3 → ℝ) (hv : v ≠ 0) :
    normHessian p v z = (p-1)*(crossSum p v z / powerSum p v^(2-1/p)) := by
  have hs := powerSum_pos (by linarith only [hp] : 0 < p) hv
  have hres : powerResidual p v z (radialCoefficient p v z) = crossSum p v z/powerSum p v := by
    rw [powerResidual_radial hp v z hv,crossSum_eq hp]
    field_simp [hs.ne']
  rw [normHessian,hres]
  have hpow : powerSum p v^(1/p-1) / powerSum p v = 1 / powerSum p v^(2-1/p) := by
    calc
      _ = powerSum p v^(1/p-1-1) := by rw [Real.rpow_sub hs (1/p-1) 1,Real.rpow_one]
      _ = powerSum p v^(-(2-1/p)) := by congr 1; ring
      _ = _ := by simp only [Real.rpow_neg hs.le,one_div]
  calc
    _ = (p-1)*(crossSum p v z*(powerSum p v^(1/p-1)/powerSum p v)) := by ring
    _ = _ := by rw [hpow]; ring

theorem square_lower {e a b : ℝ} (he : 0 < e) :
    (1-e)*a^2 - (1/e-1)*b^2 ≤ (a+b)^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a+b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_upper {e a b : ℝ} (he : 0 < e) :
    (a+b)^2 ≤ (1+e)*a^2+(1+1/e)*b^2 := by
  refine le_of_sub_nonneg ?_
  apply nonneg_of_mul_nonneg_left _ he
  calc
    _ = (e*a-b)^2 := by field_simp [he.ne']; ring
    _ ≥ 0 := sq_nonneg _

theorem square_center_error {x y u v rx ry : ℝ}
    (hx : |x| ≤ rx) (hy : |y| ≤ ry) :
    (x*u-y*v)^2 ≤ (rx+ry)*(rx*u^2+ry*v^2) := by
  have hrx : 0 ≤ rx := (abs_nonneg _).trans hx
  have hry : 0 ≤ ry := (abs_nonneg _).trans hy
  have habs : |x*u-y*v| ≤ rx*|u|+ry*|v| := by
    apply (abs_sub_le (x*u) 0 (y*v)).trans
    simp only [sub_zero,zero_sub,abs_neg,abs_mul]
    gcongr
  have hsq := (sq_le_sq₀ (abs_nonneg (x*u-y*v)) (by positivity)).mpr habs
  rw [sq_abs] at hsq
  apply hsq.trans
  apply le_of_sub_nonneg
  calc
    _ = rx*ry*(|u|-|v|)^2 := by
      rw [← sq_abs u,← sq_abs v]
      ring
    _ ≥ 0 := by positivity

end HlawkaSchatten.HessianCertificate
end

section

open scoped BigOperators
open HlawkaSchatten.MatrixCertificate HlawkaSchatten.HessianCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

theorem quadratic_rank_one {n : ℕ} (c : ℝ) (v x : Fin n → ℝ) :
    quadratic (fun i j => c*v i*v j) x=c*(∑ i,v i*x i)^2 := by
  simp only [pow_two,quadratic,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem quadratic_rounding_error {n : ℕ} (E : Fin n → Fin n → ℝ)
    (hE : ∀ i j, |E i j|≤1) (x : Fin n → ℝ) :
    -((n:ℝ)*(∑ i,(x i)^2))≤quadratic E x := by
  have point (i j : Fin n) : -(|x i| * |x j|)≤E i j*x i*x j := by
    have e : |E i j*x i*x j|≤|x i| * |x j| := by
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hE i j) (abs_nonneg (x i)))
        (abs_nonneg (x j))
    exact (neg_le_neg e).trans (neg_abs_le _)
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun i (_ : i∈Finset.univ) =>
    Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j∈Finset.univ) => point i j))
  have G := Finset.sum_mul_sq_le_sq_mul_sq (s:=Finset.univ)
    (fun _ : Fin n => (1:ℝ)) (fun i => |x i|)
  have G' : (∑ i,|x i|)^2≤(n:ℝ)*(∑ i,(x i)^2) := by
    simpa only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,sq_abs] using G
  calc
    _ ≤ -((∑ i,|x i|)^2) := neg_le_neg G'
    _ = ∑ i,∑ j,-(|x i| * |x j|) := by
      simp only [pow_two,Finset.sum_mul,Finset.mul_sum,Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    _ ≤ quadratic E x := H

theorem integer_padded_quadratic_nonneg {n : ℕ} {scale : ℝ} (hs : 0<scale)
    (M : Fin n → Fin n → ℝ) (A : Fin n → Fin n → ℤ)
    (hA : ∀ i j,A i j=A j i) (hRound : ∀ i j,|scale*M i j-(A i j : ℝ)|≤1)
    (hCheck : check n (fun i j => A i j-(if i=j then (n:ℤ) else 0))=true)
    (x : Fin n → ℝ) : 0≤quadratic M x := by
  let B (i j : Fin n) := A i j-(if i=j then (n:ℤ) else 0)
  have hB (i j : Fin n) : B i j=B j i := by
    simp only [B,hA i j]
    by_cases h : i=j
    · subst j; rfl
    · simp only [if_neg h,if_neg (Ne.symm h)]
  have SPD := sound n B hB hCheck x
  have Error := quadratic_rounding_error (fun i j => scale*M i j-(A i j : ℝ)) hRound x
  have hDiag : (∑ i,∑ j, (if i=j then (n:ℝ) else 0)*x i*x j)=(n:ℝ)*(∑ i,(x i)^2) := by
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hSPD : 0≤quadratic (fun i j => (A i j : ℝ)) x-(n:ℝ)*(∑ i,(x i)^2) := by
    unfold quadratic at SPD ⊢
    simp only [B,Int.cast_sub,Int.cast_ite,Int.cast_natCast,Int.cast_zero,sub_mul,
      Finset.sum_sub_distrib,hDiag] at SPD
    exact SPD
  have hError : -((n:ℝ)*(∑ i,(x i)^2))≤scale*quadratic M x-quadratic (fun i j => (A i j : ℝ)) x := by
    unfold quadratic at Error ⊢
    simp only [sub_mul,Finset.sum_sub_distrib] at Error
    simp only [Finset.mul_sum,mul_assoc] at Error ⊢
    exact Error
  exact nonneg_of_mul_nonneg_right (by linarith only [hSPD,hError]) hs

private theorem split_cross_error {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) :
    ((v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀))^2≤(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2) := by
  have H := square_center_error (u:=z₁) (v:=z₀) h₀ h₁
  rw [show (v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)=(v₀-c₀)*z₁-(v₁-c₁)*z₀ by ring]
  exact H

theorem cross_square_interval_lower {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hb : 0≤bound) (hg : bound≤gain) :
    bound*((1-ε)*(c₀*z₁-c₁*z₀)^2-(1/ε-1)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2))≤
      gain*(v₀*z₁-v₁*z₀)^2 := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1/ε-1 := sub_nonneg.mpr ((le_div_iff₀ hε).mpr (by simpa using hε₁))
  have Q := square_lower (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  apply le_trans _ (mul_le_mul_of_nonneg_right hg (sq_nonneg _))
  apply mul_le_mul_of_nonneg_left _ hb
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]

theorem cross_square_interval_upper {v₀ v₁ c₀ c₁ z₀ z₁ r₀ r₁ ε gain bound : ℝ}
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε)
    (hg : 0≤gain) (hb : gain≤bound) :
    gain*(v₀*z₁-v₁*z₀)^2≤
      bound*((1+ε)*(c₀*z₁-c₁*z₀)^2+(1+1/ε)*(r₀+r₁)*(r₀*z₁^2+r₁*z₀^2)) := by
  have E := split_cross_error (z₀:=z₀) (z₁:=z₁) h₀ h₁
  have hLoss : 0≤1+1/ε := by positivity
  have Q := square_upper (a:=c₀*z₁-c₁*z₀) (b:=(v₀*z₁-v₁*z₀)-(c₀*z₁-c₁*z₀)) hε
  rw [add_sub_cancel] at Q
  refine (mul_le_mul_of_nonneg_right hb (sq_nonneg _)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (hg.trans hb)
  linarith only [Q,mul_le_mul_of_nonneg_left E hLoss]


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logScale : ℕ := 10^32

private theorem logScale_pos : 0<logScale := by decide

private theorem logScale_real_pos : 0<(logScale:ℝ) := by exact_mod_cast logScale_pos

def ceilDiv (a b : ℕ) : ℕ := (a+b-1)/b

private theorem le_ceilDiv_mul (a b : ℕ) (hb : 0<b) : a≤ceilDiv a b*b := by
  have h₁ := Nat.mod_lt (a+b-1) hb
  have h₂ := Nat.mod_add_div' (a+b-1) b
  unfold ceilDiv
  omega

private theorem floorDiv_real (a b : ℕ) (hb : 0<b) :
    ((a/b:ℕ):ℝ)≤(a:ℝ)/b := by
  rw [le_div_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem ceilDiv_real (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤(ceilDiv a b:ℝ) := by
  rw [div_le_iff₀ (show (0:ℝ)<b by exact_mod_cast hb)]
  exact_mod_cast le_ceilDiv_mul a b hb

private noncomputable abbrev logScaled (a : ℕ) : ℝ := (a:ℝ)/logScale

private theorem scaledFloor (a b : ℕ) (hb : 0<b) :
    logScaled (a*logScale/b)≤(a:ℝ)/b := by
  calc
    _ ≤ (((a*logScale:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*logScale) b hb) logScale_real_pos.le
    _ = _ := by push_cast; field_simp [logScale_real_pos.ne']

private theorem scaledCeil (a b : ℕ) (hb : 0<b) :
    (a:ℝ)/b≤logScaled (ceilDiv (a*logScale) b) := by
  calc
    _ = (((a*logScale:ℕ):ℝ)/b)/logScale := by
      push_cast
      field_simp [logScale_real_pos.ne']
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*logScale) b hb) logScale_real_pos.le

private theorem scaledFloorMul (a b : ℕ) :
    logScaled (a*b/logScale)≤logScaled a*logScaled b := by
  calc
    _ ≤ (((a*b:ℕ):ℝ)/logScale)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem scaledCeilMul (a b : ℕ) :
    logScaled a*logScaled b≤logScaled (ceilDiv (a*b) logScale) := by
  calc
    _ = (((a*b:ℕ):ℝ)/logScale)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (a*b) logScale logScale_pos) logScale_real_pos.le

def lowerLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => lowerLogPower a b n*b/logScale

def upperLogPower (a b : ℕ) : ℕ → ℕ
  | 0 => a
  | n+1 => ceilDiv (upperLogPower a b n*b) logScale

private theorem lowerLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : logScaled a≤r) (hb : logScaled b≤r^2) (j : ℕ) :
    logScaled (lowerLogPower a b j)≤r^(2*j+1) := by
  induction j with
  | zero => simpa [lowerLogPower] using ha
  | succ j ih =>
    rw [lowerLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (scaledFloorMul _ _).trans (mul_le_mul ih hb (by positivity) (by positivity))

private theorem upperLogPower_sound {a b : ℕ} {r : ℝ} (hr : 0≤r)
    (ha : r≤logScaled a) (hb : r^2≤logScaled b) (j : ℕ) :
    r^(2*j+1)≤logScaled (upperLogPower a b j) := by
  induction j with
  | zero => simpa [upperLogPower] using ha
  | succ j ih =>
    rw [upperLogPower,show 2*(j+1)+1=(2*j+1)+2 by omega,pow_add]
    exact (mul_le_mul ih hb (by positivity) (by positivity)).trans (scaledCeilMul _ _)

private theorem logTerm_floor (a b : ℕ) (hb : 0<b) :
    logScaled (2*a/b)≤2*logScaled a/b := by
  calc
    _ ≤ (((2*a:ℕ):ℝ)/b)/logScale :=
      div_le_div_of_nonneg_right (floorDiv_real (2*a) b hb) logScale_real_pos.le
    _ = _ := by push_cast; ring

private theorem logTerm_ceil (m a b : ℕ) (hb : 0<b) :
    (m:ℝ)*logScaled a/b≤logScaled (ceilDiv (m*a) b) := by
  calc
    _ = (((m*a:ℕ):ℝ)/b)/logScale := by push_cast; ring
    _ ≤ _ := div_le_div_of_nonneg_right (ceilDiv_real (m*a) b hb) logScale_real_pos.le

def normalizedLogBoundsWithTerms (n a b : ℕ) : ℕ × ℕ :=
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let loSq := lo*lo/logScale
  let hiSq := ceilDiv (hi*hi) logScale
  (∑ j ∈ Finset.range n, 2*lowerLogPower lo loSq j/(2*j+1),
   (∑ j ∈ Finset.range n, ceilDiv (2*upperLogPower hi hiSq j) (2*j+1))+
           ceilDiv (9*upperLogPower hi hiSq n) 4)

theorem normalizedLogBoundsWithTerms_sound (n a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBoundsWithTerms n a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBoundsWithTerms n a b).2 := by
  let r := ((a-b:ℕ):ℝ)/((a+b:ℕ):ℝ)
  let lo := (a-b)*logScale/(a+b)
  let hi := ceilDiv ((a-b)*logScale) (a+b)
  let ls := lo*lo/logScale
  let us := ceilDiv (hi*hi) logScale
  have hab_pos : 0<a+b := by omega
  have hr : 0≤r := by dsimp [r]; positivity
  have hA : (a:ℝ)≤2*(b:ℝ) := by exact_mod_cast hab
  have hB : (0:ℝ)<b := by exact_mod_cast hb
  have hA₀ : 0<(a:ℝ) := by exact_mod_cast (hb.trans_le hba)
  have hr₃ : r≤1/3 := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add,div_le_iff₀ (add_pos hA₀ hB)]
    linarith only [hA]
  have hr₁ : r<1 := hr₃.trans_lt (by norm_num)
  have hratio : (1+r)/(1-r)=(a:ℝ)/b := by
    dsimp [r]
    rw [Nat.cast_sub hba,Nat.cast_add]
    field_simp [hB.ne']
    <;> ring
  have hlo : logScaled lo≤r := scaledFloor _ _ hab_pos
  have hhi : r≤logScaled hi := scaledCeil _ _ hab_pos
  have hls : logScaled ls≤r^2 := by
    rw [pow_two]
    exact (scaledFloorMul lo lo).trans (mul_le_mul hlo hlo (by positivity) hr)
  have hus : r^2≤logScaled us := by
    rw [pow_two]
    exact (mul_le_mul hhi hhi hr (by positivity)).trans (scaledCeilMul hi hi)
  have hLo (j : ℕ) : logScaled (2*lowerLogPower lo ls j/(2*j+1))≤
      2*(r^(2*j+1))/((2*j+1:ℕ):ℝ) := by
    exact (logTerm_floor _ _ (by omega)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (lowerLogPower_sound hr hlo hls j)
        (by norm_num)) (by positivity))
  have hHi (j : ℕ) : 2*(r^(2*j+1))/((2*j+1:ℕ):ℝ)≤
      logScaled (ceilDiv (2*upperLogPower hi us j) (2*j+1)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus j) (by norm_num)) (by positivity)).trans ?_
    exact logTerm_ceil 2 _ _ (by omega)
  have hmainder : 2*(r^(2*n+1)/(1-r^2))≤logScaled (ceilDiv (9*upperLogPower hi us n) 4) := by
    have hrsq : r^2≤(1/3:ℝ)^2 := by gcongr
    have hn : 0<1-r^2 := by linarith only [hrsq]
    have hp : 0≤r^(2*n+1) := pow_nonneg hr _
    have hf : (2:ℝ)/(1-r^2)≤9/4 := by
      rw [div_le_iff₀ hn]
      linarith only [hrsq]
    have hrat : 2*(r^(2*n+1)/(1-r^2)) ≤ 9*r^(2*n+1)/4 := by
      calc
        _ = (2/(1-r^2))*r^(2*n+1) := by ring
        _ ≤ (9/4)*r^(2*n+1) := mul_le_mul_of_nonneg_right hf hp
        _ = _ := by ring
    refine hrat.trans ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (upperLogPower_sound hr hhi hus n) (by norm_num)) (by norm_num)).trans ?_)
    exact logTerm_ceil 9 _ 4 (by decide)
  have C₁ := Real.sum_range_le_log_div hr hr₁ n
  have C₂ := Real.log_div_le_sum_range_add hr hr₁ n
  rw [hratio] at C₁ C₂
  have H₁ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hLo j
  have H₂ := Finset.sum_le_sum (s:=Finset.range n) fun j _ => hHi j
  simp only [logScaled,← Finset.sum_div,← Nat.cast_sum] at H₁ H₂
  push_cast at H₁ H₂
  have C (j : ℕ) : 2*r^(2*j+1)/(2*(j:ℝ)+1)=2*(r^(2*j+1)/(2*(j:ℝ)+1)) := by ring
  simp_rw [C,← Finset.mul_sum] at H₁ H₂
  constructor
  · change logScaled (∑ j ∈ Finset.range n,2*lowerLogPower lo ls j/(2*j+1))≤_
    simp only [logScaled,Nat.cast_sum]
    linarith only [H₁,C₁]
  · change _≤logScaled ((∑ j ∈ Finset.range n,ceilDiv (2*upperLogPower hi us j) (2*j+1))+
        ceilDiv (9*upperLogPower hi us n) 4)
    simp only [logScaled,Nat.cast_add,add_div,Nat.cast_sum] at hmainder ⊢
    linarith only [H₂,C₂,hmainder]

def normalizedLogBounds : ℕ → ℕ → ℕ × ℕ := normalizedLogBoundsWithTerms 22

theorem normalizedLogBounds_sound (a b : ℕ) (hb : 0<b) (hba : b≤a) (hab : a≤2*b) :
    logScaled (normalizedLogBounds a b).1≤Real.log ((a:ℝ)/b) ∧
      Real.log ((a:ℝ)/b)≤logScaled (normalizedLogBounds a b).2 :=
  normalizedLogBoundsWithTerms_sound 22 a b hb hba hab


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure LogWitness where
  num : ℕ
  den : ℕ
  shift : ℤ

def LogWitness.rational (a : LogWitness) : ℚ := (a.num:ℚ)/a.den*(2:ℚ)^a.shift

def LogWitness.Valid (a : LogWitness) (x : ℚ) : Prop :=
  0<a.den ∧ a.den≤a.num ∧ a.num≤2*a.den ∧ x=a.rational

instance (a : LogWitness) (x : ℚ) : Decidable (a.Valid x) := by
  unfold LogWitness.Valid
  infer_instance

private def logTwoIntegerBounds : ℕ × ℕ :=
  (69314718055994530941721528616600,69314718055994530941797688462369)

private theorem exact_log_two_bounds : normalizedLogBounds 2 1=logTwoIntegerBounds := by
  decide +kernel

def LogWitness.bounds (a : LogWitness) : ℤ × ℤ :=
  let l := normalizedLogBounds a.num a.den
  let base := logTwoIntegerBounds
  if 0≤a.shift then
    (l.1+a.shift*base.1,l.2+a.shift*base.2)
  else (l.1+a.shift*base.2,l.2+a.shift*base.1)

private theorem LogWitness.real_eq {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (x:ℝ)=(a.num:ℝ)/a.den*(2:ℝ)^a.shift := by
  rw [ha.2.2.2]
  simp [LogWitness.rational]

theorem LogWitness.real_pos {a : LogWitness} {x : ℚ} (ha : a.Valid x) : 0<(x:ℝ) := by
  rw [LogWitness.real_eq ha]
  have hn : 0<a.num := ha.1.trans_le ha.2.1
  have hn' : 0<(a.num:ℝ) := by exact_mod_cast hn
  have hd' : 0<(a.den:ℝ) := by exact_mod_cast ha.1
  exact mul_pos (div_pos hn' hd') (zpow_pos (by norm_num) _)

theorem LogWitness.sound {a : LogWitness} {x : ℚ} (ha : a.Valid x) :
    (a.bounds.1:ℝ)/logScale≤Real.log (x:ℝ) ∧
      Real.log (x:ℝ)≤(a.bounds.2:ℝ)/logScale := by
  have hb := normalizedLogBounds_sound a.num a.den ha.1 ha.2.1 ha.2.2.1
  have ht := normalizedLogBounds_sound 2 1 (by decide) (by decide) (by decide)
  rw [exact_log_two_bounds] at ht
  norm_num at ht
  have hn : (0:ℝ)<a.num := by exact_mod_cast (ha.1.trans_le ha.2.1)
  have hd : (0:ℝ)<a.den := by exact_mod_cast ha.1
  rw [LogWitness.real_eq ha,Real.log_mul (div_pos hn hd).ne' (zpow_pos (by norm_num : (0:ℝ)<2) _).ne',
    Real.log_zpow]
  by_cases h : 0≤a.shift
  · rw [LogWitness.bounds,if_pos h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (0:ℝ)≤a.shift := by exact_mod_cast h
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonneg_left ht.1 hE),
      add_le_add hb.2 (mul_le_mul_of_nonneg_left ht.2 hE)⟩
  · rw [LogWitness.bounds,if_neg h]
    push_cast
    simp only [add_div,mul_div_assoc]
    have hE : (a.shift:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    exact ⟨add_le_add hb.1 (mul_le_mul_of_nonpos_left ht.2 hE),
      add_le_add hb.2 (mul_le_mul_of_nonpos_left ht.1 hE)⟩

private theorem scale_pos : (0:ℝ)<logScale := by norm_num [logScale]

theorem rational_rpow_upper {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (p:ℚ)*(a.bounds.2:ℚ)≤(b.bounds.1:ℚ)) :
    (x:ℝ)^(p:ℝ)≤(y:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (p:ℝ)*(a.bounds.2:ℝ)≤(b.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _) (LogWitness.real_pos hb)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((mul_le_mul_of_nonneg_left (LogWitness.sound ha).2 hp').trans hs).trans (LogWitness.sound hb).1

theorem rational_rpow_lower {x y p : ℚ} (a b : LogWitness)
    (ha : a.Valid x) (hb : b.Valid y) (hp : 0≤p)
    (test : (b.bounds.2:ℚ)≤(p:ℚ)*(a.bounds.1:ℚ)) :
    (y:ℝ)≤(x:ℝ)^(p:ℝ) := by
  have hp' : (0:ℝ)≤p := by exact_mod_cast hp
  have htest : (b.bounds.2:ℝ)≤(p:ℝ)*(a.bounds.1:ℝ) := by exact_mod_cast test
  have hs := div_le_div_of_nonneg_right htest scale_pos.le
  rw [mul_div_assoc] at hs
  apply (Real.log_le_log_iff (LogWitness.real_pos hb) (Real.rpow_pos_of_pos (LogWitness.real_pos ha) _)).mp
  rw [Real.log_rpow (LogWitness.real_pos ha)]
  exact ((LogWitness.sound hb).2.trans hs).trans (mul_le_mul_of_nonneg_left (LogWitness.sound ha).1 hp')


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure RatInterval where
  lo : ℚ
  hi : ℚ

def RatInterval.Contains (I : RatInterval) (x : ℝ) : Prop := (I.lo:ℝ)≤x ∧ x≤(I.hi:ℝ)

def RatInterval.scale (b : ℚ) (I : RatInterval) : RatInterval :=
  if 0≤b then ⟨b*I.lo,b*I.hi⟩ else ⟨b*I.hi,b*I.lo⟩

def RatInterval.sum {ι : Type*} [Fintype ι] (F : ι → RatInterval) : RatInterval :=
  ⟨∑ i,(F i).lo,∑ i,(F i).hi⟩

def RatInterval.absUpper (I : RatInterval) : ℚ := max (-I.lo) I.hi

theorem RatInterval.contains_scale {x : ℝ} {I : RatInterval} (h : I.Contains x) (b : ℚ) :
    (I.scale b).Contains ((b:ℝ)*x) := by
  unfold RatInterval.Contains RatInterval.scale
  by_cases H : 0≤b
  · rw [if_pos H]
    have H' : (0:ℝ)≤b := by exact_mod_cast H
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_left h.1 H',mul_le_mul_of_nonneg_left h.2 H'⟩
  · rw [if_neg H]
    have H' : (b:ℝ)≤0 := by exact_mod_cast (le_of_not_ge H)
    simp only [Rat.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_left h.2 H',mul_le_mul_of_nonpos_left h.1 H'⟩

theorem RatInterval.contains_sum {ι : Type*} [Fintype ι] {F : ι → RatInterval} {f : ι → ℝ}
    (h : ∀ i,(F i).Contains (f i)) : (RatInterval.sum F).Contains (∑ i,f i) := by
  unfold RatInterval.sum RatInterval.Contains
  simp only [Rat.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (h i).1,Finset.sum_le_sum fun i _ => (h i).2⟩

theorem RatInterval.abs_le_upper {x : ℝ} {I : RatInterval} (h : I.Contains x) :
    |x|≤(I.absUpper:ℝ) := by
  have h₁ : -I.lo≤I.absUpper := le_max_left _ _
  have h₂ : I.hi≤I.absUpper := le_max_right _ _
  have hL : -(I.lo:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₁
  have hR : (I.hi:ℝ)≤(I.absUpper:ℝ) := by exact_mod_cast h₂
  exact abs_le.mpr ⟨(neg_le_neg hL).trans_eq (neg_neg _)|>.trans h.1,h.2.trans hR⟩

end HlawkaSchatten.Threshold
end

section

open scoped BigOperators

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

structure PowerIntervalCertificate where
  values : RatInterval
  argumentLog : LogWitness
  lowerLog : LogWitness
  upperLog : LogWitness

def lowerPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then hi else lo
def upperPowerExponent (x lo hi : ℚ) : ℚ := if x≤1 then lo else hi

def PowerIntervalCertificate.Valid (c : PowerIntervalCertificate) (x lo hi : ℚ) : Prop :=
  if x=0 then c.values.lo≤0 ∧ 0≤c.values.hi
  else c.argumentLog.Valid x ∧ c.upperLog.Valid c.values.hi ∧
    upperPowerExponent x lo hi*(c.argumentLog.bounds.2:ℚ)≤(c.upperLog.bounds.1:ℚ) ∧
    (c.values.lo≤0 ∨ c.lowerLog.Valid c.values.lo ∧
      (c.lowerLog.bounds.2:ℚ)≤lowerPowerExponent x lo hi*(c.argumentLog.bounds.1:ℚ))

instance (c : PowerIntervalCertificate) (x lo hi : ℚ) : Decidable (c.Valid x lo hi) := by
  unfold PowerIntervalCertificate.Valid
  split <;> infer_instance

theorem PowerIntervalCertificate.sound {c : PowerIntervalCertificate} {x lo hi : ℚ}
    (hc : c.Valid x lo hi) (hlo : 0<lo) {q : ℝ} (hl : (lo:ℝ)≤q) (hh : q≤(hi:ℝ)) :
    c.values.Contains ((x:ℝ)^q) := by
  have hLo : (0:ℝ)<lo := by exact_mod_cast hlo
  have hq := hLo.trans_le hl
  have hHi : (0:ℝ)<hi := hq.trans_le hh
  by_cases hzero : x=0
  · rw [PowerIntervalCertificate.Valid,if_pos hzero] at hc
    rw [hzero,Rat.cast_zero,Real.zero_rpow hq.ne']
    exact ⟨by exact_mod_cast hc.1,by exact_mod_cast hc.2⟩
  rw [PowerIntervalCertificate.Valid,if_neg hzero] at hc
  obtain ⟨ha,hb,hhigh,hlow⟩ := hc
  have hpos := LogWitness.real_pos ha
  have hplo : 0≤lowerPowerExponent x lo hi := by
    unfold lowerPowerExponent
    split
    · exact_mod_cast hHi.le
    · exact hlo.le
  have hphi : 0≤upperPowerExponent x lo hi := by
    unfold upperPowerExponent
    split
    · exact hlo.le
    · exact_mod_cast hHi.le
  have hleft : (x:ℝ)^((lowerPowerExponent x lo hi):ℝ)≤(x:ℝ)^q := by
    unfold lowerPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hq.le hh
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hl
  have hright : (x:ℝ)^q≤(x:ℝ)^((upperPowerExponent x lo hi):ℝ) := by
    unfold upperPowerExponent
    split
    · have h : (x:ℝ)≤1 := by exact_mod_cast ‹x≤1›
      exact Real.rpow_le_rpow_of_exponent_ge' hpos.le h hLo.le hl
    · have h : (1:ℝ)≤x := by exact_mod_cast (le_of_not_ge ‹¬x≤1›)
      exact Real.rpow_le_rpow_of_exponent_le h hh
  refine ⟨?_,hright.trans (rational_rpow_upper _ _ ha hb hphi hhigh)⟩
  rcases hlow with h | ⟨h,test⟩
  · exact (show (c.values.lo:ℝ)≤0 by exact_mod_cast h).trans (Real.rpow_nonneg hpos.le _)
  · exact (rational_rpow_lower _ _ ha h hplo test).trans hleft


end HlawkaSchatten.Threshold
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def RatInterval.point (a : ℚ) : RatInterval := ⟨a,a⟩
def RatInterval.add (a b : RatInterval) : RatInterval := ⟨a.lo+b.lo,a.hi+b.hi⟩
def RatInterval.sub (a b : RatInterval) : RatInterval := ⟨a.lo-b.hi,a.hi-b.lo⟩
def RatInterval.mulNonneg (a b : RatInterval) : RatInterval := ⟨a.lo*b.lo,a.hi*b.hi⟩
def RatInterval.reciprocal (a : RatInterval) : RatInterval := ⟨1/a.hi,1/a.lo⟩

theorem RatInterval.point_contains (a : ℚ) : (RatInterval.point a).Contains (a:ℝ) :=
  ⟨le_rfl,le_rfl⟩

theorem RatInterval.contains_add {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.add b).Contains (x+y) := by
  simp only [RatInterval.add,RatInterval.Contains,Rat.cast_add]
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩

theorem RatInterval.contains_sub {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.sub b).Contains (x-y) := by
  simp only [RatInterval.sub,RatInterval.Contains,Rat.cast_sub]
  exact ⟨sub_le_sub ha.1 hb.2,sub_le_sub ha.2 hb.1⟩

def RatInterval.maximum (a b : RatInterval) : RatInterval :=
  ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem RatInterval.contains_maximum {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.maximum b).Contains (max x y) := by
  simp only [RatInterval.maximum,RatInterval.Contains,Rat.cast_max]
  exact ⟨max_le_max ha.1 hb.1,max_le_max ha.2 hb.2⟩

def RatInterval.absolute (a : RatInterval) : RatInterval :=
  ⟨max 0 (max a.lo (-a.hi)),a.absUpper⟩

theorem RatInterval.contains_absolute {a : RatInterval} {x : ℝ} (ha : a.Contains x) :
    a.absolute.Contains |x| := by
  refine ⟨?_,RatInterval.abs_le_upper ha⟩
  simp only [RatInterval.absolute,Rat.cast_max,Rat.cast_zero,Rat.cast_neg]
  exact max_le (abs_nonneg _) (max_le (ha.1.trans (le_abs_self _))
    ((neg_le_neg ha.2).trans (neg_le_abs _)))

theorem RatInterval.contains_mulNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0≤b.lo) :
    (a.mulNonneg b).Contains (x*y) := by
  have h₁' : (0:ℝ)≤a.lo := by exact_mod_cast h₁
  have h₂' : (0:ℝ)≤b.lo := by exact_mod_cast h₂
  simp only [RatInterval.mulNonneg,RatInterval.Contains,Rat.cast_mul]
  exact ⟨mul_le_mul ha.1 hb.1 h₂' (h₁'.trans ha.1),
    mul_le_mul ha.2 hb.2 (h₂'.trans hb.1) (h₁'.trans (ha.1.trans ha.2))⟩

def RatInterval.mul (a b : RatInterval) : RatInterval :=
  let lower := b.scale a.lo
  let upper := b.scale a.hi
  ⟨min lower.lo upper.lo,max lower.hi upper.hi⟩

theorem RatInterval.contains_mul {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) : (a.mul b).Contains (x*y) := by
  have lo := RatInterval.contains_scale hb a.lo
  have hi := RatInterval.contains_scale hb a.hi
  simp only [RatInterval.mul,RatInterval.Contains,Rat.cast_min,Rat.cast_max] at ⊢
  rcases le_total 0 y with hy | hy
  · exact ⟨(min_le_left _ _).trans (lo.1.trans (mul_le_mul_of_nonneg_right ha.1 hy)),
      (mul_le_mul_of_nonneg_right ha.2 hy).trans (hi.2.trans (le_max_right _ _))⟩
  · exact ⟨(min_le_right _ _).trans (hi.1.trans (mul_le_mul_of_nonpos_right ha.2 hy)),
      (mul_le_mul_of_nonpos_right ha.1 hy).trans (lo.2.trans (le_max_left _ _))⟩

theorem RatInterval.contains_reciprocal {a : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : 0<a.lo) : a.reciprocal.Contains (1/x) := by
  have h₁' : (0:ℝ)<a.lo := by exact_mod_cast h₁
  simp only [RatInterval.reciprocal,RatInterval.Contains,Rat.cast_div,Rat.cast_one]
  exact ⟨one_div_le_one_div_of_le (h₁'.trans_le ha.1) ha.2,one_div_le_one_div_of_le h₁' ha.1⟩

def RatInterval.divPos (a b : RatInterval) : RatInterval :=
  a.mul b.reciprocal

theorem RatInterval.contains_divPos {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (hn : 0<b.lo) :
    (a.divPos b).Contains (x/y) := by
  simpa only [RatInterval.divPos,div_eq_mul_inv,one_mul] using
    RatInterval.contains_mul ha (RatInterval.contains_reciprocal hb hn)

theorem RatInterval.contains_divNonneg {a b : RatInterval} {x y : ℝ}
    (ha : a.Contains x) (hb : b.Contains y) (h₁ : 0≤a.lo) (h₂ : 0<b.lo)
    (h₃ : 0≤b.reciprocal.lo) : (a.mulNonneg b.reciprocal).Contains (x/y) := by
  simpa only [div_eq_mul_inv,one_mul] using
    RatInterval.contains_mulNonneg ha (RatInterval.contains_reciprocal hb h₂) h₁ h₃

theorem RatInterval.contains_of_endpoints {a b : RatInterval} {x : ℝ}
    (ha : a.Contains x) (h₁ : b.lo≤a.lo) (h₂ : a.hi≤b.hi) : b.Contains x := by
  exact ⟨(by exact_mod_cast h₁ : (b.lo:ℝ)≤a.lo).trans ha.1,
    ha.2.trans (by exact_mod_cast h₂)⟩

theorem RatInterval.contains_rpow_of_certificates {a exponent : RatInterval} {x q : ℝ}
    (ha : a.Contains x) (he : exponent.Contains q) (hX : 0≤a.lo) (hE : 0<exponent.lo)
    {left right : PowerIntervalCertificate}
    (hl : left.Valid a.lo exponent.lo exponent.hi) (hr : right.Valid a.hi exponent.lo exponent.hi) :
    (⟨left.values.lo,right.values.hi⟩ : RatInterval).Contains (x^q) := by
  have h0 : (0:ℝ)≤a.lo := by exact_mod_cast hX
  have h1 : (0:ℝ)<exponent.lo := by exact_mod_cast hE
  have hq : 0≤q := h1.le.trans he.1
  have hl' := PowerIntervalCertificate.sound hl hE he.1 he.2
  have hr' := PowerIntervalCertificate.sound hr hE he.1 he.2
  exact ⟨hl'.1.trans (Real.rpow_le_rpow h0 ha.1 hq),
    (Real.rpow_le_rpow (h0.trans ha.1) ha.2 hq).trans hr'.2⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.MatrixCertificate
  HlawkaSchatten.HessianCertificate HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def crossFirst : Fin 3 → Fin 3 := ![0,0,1]
def crossSecond : Fin 3 → Fin 3 := ![1,2,2]

noncomputable def crossGain (p : ℝ) (v : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  |v (crossFirst i)|^(p-2)*|v (crossSecond i)|^(p-2)/powerSum p v^(2-1/p)

theorem normHessian_crossGain {p : ℝ} {v : Fin 3 → ℝ} (hp : 2<p) (hv : v≠0)
    (z : Fin 3 → ℝ) : normHessian p v z=(p-1)*∑ i,
      crossGain p v i*(v (crossFirst i)*z (crossSecond i)-v (crossSecond i)*z (crossFirst i))^2 := by
  rw [normHessian_cross hp v z hv]
  congr 1
  simp only [crossGain,crossSum,crossSquare,Fin.sum_univ_three,
    show crossFirst 0=0 from rfl,show crossFirst 1=0 from rfl,show crossFirst 2=1 from rfl,
    show crossSecond 0=1 from rfl,show crossSecond 1=2 from rfl,show crossSecond 2=2 from rfl]
  ring

theorem crossGain_in_interval {p : ℝ} {v : Fin 3 → ℝ} (i : Fin 3)
    {weights : Fin 3 → RatInterval} {D : RatInterval}
    (hw : ∀ j,(weights j).Contains (|v j|^(p-2)))
    (hD : D.Contains (powerSum p v^(2-1/p)))
    (hw₀ : ∀ j,0≤(weights j).lo) (hD₀ : 0<D.lo) (hD₁ : 0≤D.reciprocal.lo) :
    (((weights (crossFirst i)).mulNonneg (weights (crossSecond i))).mulNonneg D.reciprocal).Contains
      (crossGain p v i) := by
  unfold crossGain
  apply RatInterval.contains_divNonneg
  · exact RatInterval.contains_mulNonneg (hw _) (hw _) (hw₀ _) (hw₀ _)
  · exact hD
  · exact mul_nonneg (hw₀ _) (hw₀ _)
  · exact hD₀
  · exact hD₁

def rankOne {n : ℕ} (c : ℚ) (f : Fin n → ℚ) (i j : Fin n) : ℚ := c*f i*f j

def crossMatrix {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (i j : Fin n) : ℚ :=
  let phi (k : Fin n) := c₀*f₁ k-c₁*f₀ k
  let nominal := if negative then -gain*(1+ε) else gain*(1-ε)
  let error := if negative then -gain*(1+1/ε)*(r₀+r₁) else -gain*(1/ε-1)*(r₀+r₁)
  rankOne nominal phi i j + rankOne (error*r₀) f₁ i j + rankOne (error*r₁) f₀ i j

theorem quadratic_add {n : ℕ} (A B : Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => A i j+B i j) x=quadratic A x+quadratic B x := by
  simp only [quadratic,add_mul,Finset.sum_add_distrib]

theorem quadratic_rankOne {n : ℕ} (a : ℚ) (f : Fin n → ℚ) (x : Fin n → ℝ) :
    quadratic (fun i j => (rankOne a f i j : ℝ)) x=(a:ℝ)*(∑ i,(f i:ℝ)*x i)^2 := by
  simp only [rankOne,Rat.cast_mul]
  exact quadratic_rank_one (a:ℝ) _ x

theorem crossMatrix_eval {n : ℕ} (negative : Bool) (c₀ c₁ r₀ r₁ ε gain : ℚ)
    (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ) :
    let z₀ := ∑ k,(f₀ k:ℝ)*x k
    let z₁ := ∑ k,(f₁ k:ℝ)*x k
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε gain f₀ f₁ i j:ℝ)) x =
      if negative then
        -(gain:ℝ)*((1+(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2+
          (1+1/(ε:ℝ))*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2))
      else
        (gain:ℝ)*((1-(ε:ℝ))*((c₀:ℝ)*z₁-(c₁:ℝ)*z₀)^2-
          (1/(ε:ℝ)-1)*((r₀:ℝ)+(r₁:ℝ))*((r₀:ℝ)*z₁^2+(r₁:ℝ)*z₀^2)) := by
  dsimp only
  have H : (∑ k, (↑(c₀*f₁ k-c₁*f₀ k):ℝ)*x k)=
      (c₀:ℝ)*(∑ k,(f₁ k:ℝ)*x k)-(c₁:ℝ)*(∑ k,(f₀ k:ℝ)*x k) := by
    simp only [Rat.cast_sub,Rat.cast_mul,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum,mul_assoc]
  simp only [Rat.cast_sub,Rat.cast_mul] at H
  cases negative <;> simp only [crossMatrix,Rat.cast_add,quadratic_add,quadratic_rankOne,H,
    Bool.false_eq_true,if_false,if_true,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_neg] <;> ring

theorem crossMatrix_lower_bound {n : ℕ} {negative : Bool} {c₀ c₁ r₀ r₁ ε bound : ℚ}
    {v₀ v₁ gain : ℝ} (f₀ f₁ : Fin n → ℚ) (x : Fin n → ℝ)
    (h₀ : |v₀-c₀|≤r₀) (h₁ : |v₁-c₁|≤r₁) (hε : 0<ε) (hε₁ : ε≤1)
    (hgain : 0≤gain) (hbound : 0≤bound)
    (hg : if negative then gain≤bound else (bound:ℝ)≤gain) :
    quadratic (fun i j => (crossMatrix negative c₀ c₁ r₀ r₁ ε bound f₀ f₁ i j : ℝ)) x ≤
      (if negative then -gain else gain)*
        (v₀*(∑ k,(f₁ k:ℝ)*x k)-v₁*(∑ k,(f₀ k:ℝ)*x k))^2 := by
  have hε' : (0:ℝ)<ε := by exact_mod_cast hε
  have hε₁' : (ε:ℝ)≤1 := by exact_mod_cast hε₁
  have hb' : (0:ℝ)≤bound := by exact_mod_cast hbound
  rw [crossMatrix_eval]
  cases negative
  · exact cross_square_interval_lower h₀ h₁ hε' hε₁' hb' hg
  · simpa only [neg_mul,if_true] using neg_le_neg (cross_square_interval_upper h₀ h₁ hε' hgain hg
       (z₀:=∑ k,(f₀ k:ℝ)*x k) (z₁:=∑ k,(f₁ k:ℝ)*x k))


end HlawkaSchatten.MiddlePrimal
end

section

namespace HlawkaSchatten.Threshold

set_option autoImplicit false

def logWitnessFor (x : ℚ) : LogWitness :=
  if x.num≤0 then ⟨1,1,0⟩ else
    let a := x.num.natAbs
    let b := x.den
    let k := (a.log2:ℤ)-(b.log2:ℤ)
    let numerator := a <<< (-k).toNat
    let denominator := b <<< k.toNat
    if numerator<denominator then ⟨2*numerator,denominator,k-1⟩
    else ⟨numerator,denominator,k⟩

def packedPowerScale : ℕ := 10^13

def powerIntervalFromScaled (x : ℚ) (data : ℕ × ℕ) : PowerIntervalCertificate :=
  let lower := (data.1:ℚ)/packedPowerScale
  let upper := (data.2:ℚ)/packedPowerScale
  ⟨⟨lower,upper⟩,logWitnessFor x,logWitnessFor lower,logWitnessFor upper⟩


end HlawkaSchatten.Threshold
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure EndpointPowers where
  lower : ℕ × ℕ
  upper : ℕ × ℕ

def EndpointPowers.range (e : EndpointPowers) (a : RatInterval) : RatInterval :=
  ⟨(powerIntervalFromScaled a.lo e.lower).values.lo,(powerIntervalFromScaled a.hi e.upper).values.hi⟩

def EndpointPowers.Valid (e : EndpointPowers) (a ex : RatInterval) : Prop :=
  0≤a.lo ∧ 0<ex.lo ∧ (powerIntervalFromScaled a.lo e.lower).Valid a.lo ex.lo ex.hi ∧
    (powerIntervalFromScaled a.hi e.upper).Valid a.hi ex.lo ex.hi

instance endpointPowersValidDecidable (e : EndpointPowers) (a ex : RatInterval) : Decidable (e.Valid a ex) := by
  unfold EndpointPowers.Valid
  infer_instance

theorem EndpointPowers.sound {e : EndpointPowers} {a ex : RatInterval} {x q : ℝ}
    (h : e.Valid a ex) (hx : a.Contains x) (hq : ex.Contains q) :
    (e.range a).Contains (x^q) :=
  RatInterval.contains_rpow_of_certificates hx hq h.1 h.2.1 h.2.2.1 h.2.2.2

structure BlockPowers where
  momentPowers : Fin 3 → EndpointPowers
  weightPowers : Fin 3 → EndpointPowers
  denominatorPower : EndpointPowers

def BlockPowers.momentRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.momentPowers j).range (x j).absolute

def BlockPowers.weightRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  (b.weightPowers j).range (x j).absolute

def BlockPowers.massRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  ((b.momentRange x 0).add (b.momentRange x 1)).add (b.momentRange x 2)

def BlockPowers.denominatorRange (b : BlockPowers) (x : Fin 3 → RatInterval) : RatInterval :=
  b.denominatorPower.range (b.massRange x)

def weightExponent (p : RatInterval) : RatInterval := p.sub (RatInterval.point 2)
def denExponent (p : RatInterval) : RatInterval := (RatInterval.point 2).sub p.reciprocal

def BlockPowers.Valid (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Prop :=
  (∀ j, (b.momentPowers j).Valid (x j).absolute p ∧
    (b.weightPowers j).Valid (x j).absolute (weightExponent p)) ∧
  b.denominatorPower.Valid (b.massRange x) (denExponent p) ∧
  0 < (b.denominatorRange x).lo ∧ 0 ≤ (b.denominatorRange x).reciprocal.lo

instance blockPowersValidDecidable (b : BlockPowers) (x : Fin 3 → RatInterval) (p : RatInterval) : Decidable (b.Valid x p) := by
  unfold BlockPowers.Valid
  infer_instance

theorem BlockPowers.weight_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (j : Fin 3) : (b.weightRange x j).Contains (|v j|^(p-2)) := by
  apply EndpointPowers.sound (hb.1 j).2 (RatInterval.contains_absolute (hx j))
  exact RatInterval.contains_sub hp (RatInterval.point_contains 2)

theorem BlockPowers.denominator_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) : (b.denominatorRange x).Contains (powerSum p v^(2-1/p)) := by
  have H (j : Fin 3) : (b.momentRange x j).Contains (|v j|^p) :=
    EndpointPowers.sound (hb.1 j).1 (RatInterval.contains_absolute (hx j)) hp
  have hm : (b.massRange x).Contains (powerSum p v) := by
    simp only [powerSum,Fin.sum_univ_three]
    exact RatInterval.contains_add (RatInterval.contains_add (H 0) (H 1)) (H 2)
  exact EndpointPowers.sound hb.2.1 hm
    (RatInterval.contains_sub (RatInterval.point_contains 2) (RatInterval.contains_reciprocal hp hP))

def BlockPowers.gainRange (b : BlockPowers) (x : Fin 3 → RatInterval) (j : Fin 3) : RatInterval :=
  ((b.weightRange x (crossFirst j)).mulNonneg (b.weightRange x (crossSecond j))).mulNonneg
    (b.denominatorRange x).reciprocal

theorem BlockPowers.gain_contains {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    {p : ℝ} {v : Fin 3 → ℝ} (hb : b.Valid x P) (hx : ∀ j,(x j).Contains (v j))
    (hp : P.Contains p) (hP : 0<P.lo) (j : Fin 3) :
    (b.gainRange x j).Contains (crossGain p v j) := by
  apply crossGain_in_interval j (b.weight_contains hb hx hp) (b.denominator_contains hb hx hp hP)
  · intro i
    change 0≤((powerIntervalFromScaled (x i).absolute.lo (b.weightPowers i).lower).values.lo)
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  · exact hb.2.2.1
  · exact hb.2.2.2

theorem BlockPowers.gain_lo_nonneg {b : BlockPowers} {x : Fin 3 → RatInterval} {P : RatInterval}
    (hb : b.Valid x P) (j : Fin 3) : 0≤(b.gainRange x j).lo := by
  have h (i : Fin 3) : 0≤(b.weightRange x i).lo := by
    change 0≤((b.weightPowers i).lower.1:ℚ)/packedPowerScale
    positivity
  exact mul_nonneg (mul_nonneg (h _) (h _)) hb.2.2.2


end HlawkaSchatten.MiddlePrimal
end

section

/- The cyclic-vector norm identities and permutation average are adapted from
   Ezzeri Esa, bwdaugherty and Yuxuan Xu's Apache-2.0 Hlawka-Schatten proofs. -/
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
open Set
open scoped BigOperators

set_option autoImplicit false

namespace HlawkaSchatten.MiddlePrimal

/-- Permute both row and column indices of a triple. -/
def conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) : Triple :=
  fun j i ↦ X (e j) (e i)

private def permutations : Fin 6 → Equiv.Perm (Fin 3) :=
  ![Equiv.refl _, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2,
    (Equiv.swap 0 1).trans (Equiv.swap 1 2), (Equiv.swap 1 2).trans (Equiv.swap 0 1)]

private theorem tripleDeficit_conjugate_six (p K : ℝ) (X : Triple) (k : Fin 6) :
    tripleDeficit p K (conjugate (permutations k) X) = tripleDeficit p K X := by
  have he (e : Equiv.Perm (Fin 3)) :
      tripleDeficit p K (conjugate e X) = hlawkaDeficit p K (X (e 0)) (X (e 1)) (X (e 2)) := by
    have hsum (u v : Fin 3 → ℝ) : u ∘ e + v ∘ e = (u + v) ∘ e := rfl
    change hlawkaDeficit p K (X (e 0) ∘ e) (X (e 1) ∘ e) (X (e 2) ∘ e) = _
    simp only [hlawkaDeficit, hsum, lpNorm_comp_equiv]
  rw [he]
  fin_cases k <;> simp [permutations, tripleDeficit, hlawkaDeficit, Equiv.swap_apply_def,
    add_comm, add_left_comm, add_assoc]

/-- The orbit average over the six simultaneous row-and-column permutations. -/
noncomputable def orbitAverage (X : Triple) : Triple :=
  ∑ k : Fin 6, (1 / 6 : ℝ) • conjugate (permutations k) X

/-- The average diagonal entry of a triple. -/
noncomputable def averageDiagonal (X : Triple) : ℝ := (X 0 0 + X 1 1 + X 2 2) / 3

/-- The average off-diagonal entry of a triple. -/
noncomputable def averageOffDiagonal (X : Triple) : ℝ :=
  (X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) / 6

/-- The orbit average is constant on diagonal and off-diagonal entries. -/
theorem orbitAverage_apply (X : Triple) (j i : Fin 3) :
    orbitAverage X j i = if i = j then averageDiagonal X else averageOffDiagonal X := by
  fin_cases j <;> fin_cases i <;>
    norm_num [orbitAverage, permutations, conjugate, Fin.sum_univ_succ, Equiv.swap_apply_def,
      averageDiagonal, averageOffDiagonal, Fin.ext_iff] <;> ring!

def ClosedCyclicBox (ell u v w : ℝ) (X : Triple) : Prop :=
  ∀ i j, if i=j then -u≤X i j ∧ X i j≤ -ell else v≤X i j ∧ X i j≤w

def TransverseDirection (Z : Triple) : Prop :=
  averageDiagonal Z=0 ∧ averageOffDiagonal Z=0

private theorem average_mem_box {ell u v w : ℝ} {X : Triple} (h : ClosedCyclicBox ell u v w X) :
    ClosedCyclicBox ell u v w (orbitAverage X) := by
  have d0 := h 0 0; have d1 := h 1 1; have d2 := h 2 2
  have a01 := h 0 1; have a02 := h 0 2; have a10 := h 1 0
  have a12 := h 1 2; have a20 := h 2 0; have a21 := h 2 1
  norm_num [Fin.ext_iff] at d0 d1 d2 a01 a02 a10 a12 a20 a21
  intro i j
  by_cases H : i=j
  · simp only [orbitAverage_apply,if_pos H,if_pos H.symm,averageDiagonal]
    constructor <;> linarith only [d0.1,d0.2,d1.1,d1.2,d2.1,d2.2]
  · simp only [orbitAverage_apply,if_neg H,if_neg (Ne.symm H),averageOffDiagonal]
    constructor <;> linarith only [a01.1,a02.1,a10.1,a12.1,a20.1,a21.1,
      a01.2,a02.2,a10.2,a12.2,a20.2,a21.2]

private theorem direction_from_average (X : Triple) : TransverseDirection (X-orbitAverage X) := by
  have off (i j : Fin 3) (h : j≠i) : orbitAverage X i j=averageOffDiagonal X := by
    rw [orbitAverage_apply,if_neg h]
  have diag (i : Fin 3) : orbitAverage X i i=averageDiagonal X := by
    rw [orbitAverage_apply,if_pos rfl]
  constructor
  · simp only [averageDiagonal,Pi.sub_apply,diag]; ring
  · simp only [averageOffDiagonal,Pi.sub_apply,off 0 1 (by decide),
      off 0 2 (by decide),off 1 0 (by decide),off 1 2 (by decide),off 2 0 (by decide),
      off 2 1 (by decide)]
    ring

private theorem box_nonzero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) :
    (∀ j,Y j≠0) ∧ totalTriple Y≠0 ∧ (∀ j,pairTriple Y j≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro i hi
    have H : -u≤Y i i ∧ Y i i≤ -ell := by
      simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    have hi' : Y i i=0 := congrFun hi i
    linarith only [hi',H.2,hEll]
  · intro h
    have H := congrFun h 0
    have h0 := hY 0 0; have h1 := hY 1 0; have h2 := hY 2 0
    norm_num [Fin.ext_iff] at h0 h1 h2
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at H
    change Y 0 0+Y 1 0+Y 2 0=0 at H
    linarith only [H,h0.1,h1.1,h2.1,hu]
  · intro i hi
    have H := congrFun hi i
    have h01 := hY 0 1; have h02 := hY 0 2; have h10 := hY 1 0
    have h12 := hY 1 2; have h20 := hY 2 0; have h21 := hY 2 1
    norm_num [Fin.ext_iff] at h01 h02 h10 h12 h20 h21
    fin_cases i
    · change Y 1 0+Y 2 0=0 at H; linarith only [H,h10.1,h20.1,hv]
    · change Y 0 1+Y 2 1=0 at H; linarith only [H,h01.1,h21.1,hv]
    · change Y 0 2+Y 1 2=0 at H; linarith only [H,h02.1,h12.1,hv]

private theorem box_line {ell u v w : ℝ} {Y X : Triple}
    (hY : ClosedCyclicBox ell u v w Y) (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (Y+t • (X-Y)) := by
  intro i j
  have HY := hY i j
  have HX := hX i j
  have comb : (Y+t • (X-Y)) i j=(1-t)*Y i j+t*X i j := by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]; ring
  rw [comb]
  have aux {b c : ℝ} (hy : b≤Y i j ∧ Y i j≤c) (hx : b≤X i j ∧ X i j≤c) :
      b≤(1-t)*Y i j+t*X i j ∧ (1-t)*Y i j+t*X i j≤c := by
    have h := sub_nonneg.mpr ht.2
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left hy.1 h,mul_le_mul_of_nonneg_left hx.1 ht.1],
      by linarith only [mul_le_mul_of_nonneg_left hy.2 h,mul_le_mul_of_nonneg_left hx.2 ht.1]⟩
  split_ifs at HY HX ⊢ <;> exact aux HY HX

private theorem normSlope_add (p : ℝ) (v x y : Fin 3 → ℝ) :
    normSlope p v (x+y)=normSlope p v x+normSlope p v y := by
  simp only [normSlope,powerPair,Pi.add_apply,mul_add,Finset.sum_add_distrib]

private theorem normSlope_smul (p t : ℝ) (v x : Fin 3 → ℝ) :
    normSlope p v (t • x)=t*normSlope p v x := by
  unfold normSlope powerPair
  have H : (∑ i, |v i|^(p-2)*v i*(t • x) i)=t*(∑ i, |v i|^(p-2)*v i*x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply,smul_eq_mul]
    ring
  rw [H]
  ring

private noncomputable def slopeLinear (p K : ℝ) (Y : Triple) : Triple →ₗ[ℝ] ℝ where
  toFun := deficitSlope p K Y
  map_add' Z W := by
    have pair : pairTriple (Z+W)=pairTriple Z+pairTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.pairTriple_add_smul Z W 1
    have total : totalTriple (Z+W)=totalTriple Z+totalTriple W := by
      simpa only [one_smul] using HlawkaSchatten.DiagonalRealBundle.totalTriple_add_smul Z W 1
    simp only [deficitSlope,pair,total,Pi.add_apply,normSlope_add,Finset.sum_add_distrib]
    ring
  map_smul' t Z := by
    have pair : pairTriple (t • Z)=t • pairTriple Z := by
      ext i j
      fin_cases i <;> simp [pairTriple,mul_add]
    have total : totalTriple (t • Z)=t • totalTriple Z := by
      simp only [totalTriple,Pi.smul_apply,Finset.smul_sum]
    simp only [deficitSlope,pair,total,Pi.smul_apply,normSlope_smul,←Finset.mul_sum,
      RingHom.id_apply,smul_eq_mul]
    ring

private theorem stationary_average {p K ell u v w : ℝ} (hp : 1<p) (hEll : 0<ell)
    (hv : 0<v) (hu : u<2*v) {X Z : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hZ : TransverseDirection Z) : deficitSlope p K (orbitAverage X) Z=0 := by
  let Y := orbitAverage X
  have hNon := box_nonzero hEll hv hu (average_mem_box hX)
  have derivative (W : Triple) : HasDerivAt (fun s : ℝ => tripleDeficit p K (Y+s • W))
      (deficitSlope p K Y W) 0 := by
    have H := HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line hp K Y W 0
    simpa using H (by simpa using hNon.1) (by simpa using hNon.2.1) (by simpa using hNon.2.2)
  have hSym (k : Fin 6) : deficitSlope p K Y (conjugate (permutations k) Z)=deficitSlope p K Y Z := by
    let e := permutations k
    have hY : conjugate e Y=Y := by
      ext i j
      change orbitAverage X (e i) (e j)=orbitAverage X i j
      simp only [orbitAverage_apply,e.injective.eq_iff]
    have hF : (fun t : ℝ => tripleDeficit p K (Y+t • conjugate e Z))=
        (fun t : ℝ => tripleDeficit p K (Y+t • Z)) := by
      funext t
      have eq : conjugate e (Y+t • Z)=Y+t • conjugate e Z := by
        have R : conjugate e (Y+t • Z)=conjugate e Y+t • conjugate e Z := rfl
        simpa only [hY] using R
      rw [←eq]
      exact tripleDeficit_conjugate_six p K (Y+t • Z) k
    have H := derivative (conjugate e Z)
    rw [hF] at H
    exact H.unique (derivative Z)
  have hAvg : orbitAverage Z=0 := by
    ext i j
    rw [orbitAverage_apply,hZ.1,hZ.2]
    simp
  have hF (k : Fin 6) : slopeLinear p K Y (conjugate (permutations k) Z)=slopeLinear p K Y Z := hSym k
  have h := congrArg (slopeLinear p K Y) hAvg
  simp only [orbitAverage,map_sum,LinearMap.map_smul,hF,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,map_zero,nsmul_eq_mul,smul_eq_mul,Nat.cast_ofNat] at h
  change deficitSlope p K Y Z=0
  change 6*(1/6*deficitSlope p K Y Z)=0 at h
  linarith only [h]

/-- The deficit and its slope along the segment from the cyclic orbit average. -/
theorem orbit_line_derivatives {p K ell u v w : ℝ} (hp : 2<p)
    (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X) :
    let Y := orbitAverage X
    let Z := X-Y
    let f := fun t : ℝ ↦ tripleDeficit p K (Y+t • Z)
    let g := fun t : ℝ ↦ deficitSlope p K (Y+t • Z) Z
    f 0=tripleDeficit p K Y ∧ g 0=0 ∧ f 1=tripleDeficit p K X ∧
    ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧
      HasDerivAt g (deficitHessian p K (Y+t • Z) Z) t := by
  dsimp only
  have hp1 : 1<p := by linarith only [hp]
  have hX' : orbitAverage X+(X-orbitAverage X)=X := by abel
  refine ⟨?_,?_,by simpa only [one_smul,hX'],?_⟩
  · simp only [zero_smul,add_zero]
  · simpa only [zero_smul,add_zero] using stationary_average (K:=K) hp1
      hEll hv hu hX (direction_from_average X)
  · intro t ht
    have htBox := box_line (average_mem_box hX) hX ht
    obtain ⟨a,b,c⟩ := box_nonzero hEll hv hu htBox
    exact ⟨HlawkaSchatten.DiagonalRealBundle.hasDerivAt_tripleDeficit_line
      hp1 K (orbitAverage X) (X-orbitAverage X) t a b c,
      HlawkaSchatten.DiagonalRealBundle.hasDerivAt_deficitSlope_line
      hp K (orbitAverage X) (X-orbitAverage X) t a b c⟩

theorem transverse_orbit_difference (X : Triple) : TransverseDirection (X-orbitAverage X) :=
  direction_from_average X

theorem orbit_line_mem_box {ell u v w : ℝ} {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : ClosedCyclicBox ell u v w (orbitAverage X+t • (X-orbitAverage X)) :=
  box_line (average_mem_box hX) hX ht


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def transverseCoordinates (Z : Triple) : Fin 7 → ℝ :=
  ![Z 0 0,Z 1 1,Z 0 1,Z 0 2,Z 1 0,Z 1 2,Z 2 0]

private def entryForm (i j : Fin 3) (k : Fin 7) : ℚ :=
  let e (l : Fin 7) := if k.val=l.val then (1:ℚ) else 0
  let off := -e 2-e 3-e 4-e 5-e 6
  ![![e 0,e 2,e 3],![e 4,e 1,e 5],![e 6,off,-e 0-e 1]] i j

theorem transverse_entry_eq {Z : Triple} (hZ : TransverseDirection Z) (i j : Fin 3) :
    Z i j=∑ k,(entryForm i j k : ℝ)*transverseCoordinates Z k := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  simp only [Fin.sum_univ_succ,Fin.sum_univ_one]
  fin_cases i <;> fin_cases j <;> norm_num [entryForm,transverseCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.vecHead,Matrix.vecTail,Matrix.head_cons,Matrix.tail_cons] <;>
    first | rfl | change Z 2 1 = _; linarith only [ho] | change Z 2 2 = _; linarith only [hd]

def blockRows (X : Triple) : Fin 7 → Fin 3 → ℝ :=
  ![X 0,X 1,X 0+X 1,X 2,X 0+X 2,X 1+X 2,totalTriple X]

def blockRowForm (r : Fin 7) (j : Fin 3) (k : Fin 7) : ℚ :=
   let a := entryForm 0 j k
   let b := entryForm 1 j k
   let c := entryForm 2 j k
   ![a,b,a+b,c,a+c,b+c,a+b+c] r

theorem transverse_block_eq {Z : Triple} (hZ : TransverseDirection Z) (r : Fin 7) (j : Fin 3) :
    blockRows Z r j=∑ k,(blockRowForm r j k : ℝ)*transverseCoordinates Z k := by
  have H (i : Fin 3) := transverse_entry_eq hZ i j
  fin_cases r <;> simp [blockRows,blockRowForm,Matrix.vecHead,Matrix.vecTail,
    HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Rat.cast_add,add_mul,
    Finset.sum_add_distrib,←H]

theorem block_rows_not_zero {ell u v w : ℝ} (hEll : 0<ell) (hv : 0<v) (hu : u<2*v)
    {Y : Triple} (hY : ClosedCyclicBox ell u v w Y) (r : Fin 7) : blockRows Y r≠0 := by
  have d (i : Fin 3) : Y i i≤ -ell := by
    have H : -u≤Y i i ∧ Y i i≤ -ell := by simpa only [if_pos (show i=i from rfl),if_true] using hY i i
    exact H.2
  have off (i j : Fin 3) (hn : i≠j) : v≤Y i j := by
    have H : v≤Y i j ∧ Y i j≤w := by simpa only [if_neg hn] using hY i j
    exact H.1
  have diag : -u≤Y 0 0 := by
    have H : -u≤Y 0 0 ∧ Y 0 0≤ -ell := by simpa using hY 0 0
    exact H.1
  intro h
  have H (i : Fin 3) : blockRows Y r i=0 := congrFun h i
  fin_cases r
  · have m : Y 0 0=0 := H 0; linarith only [m,d 0,hEll]
  · have m : Y 1 1=0 := H 1; linarith only [m,d 1,hEll]
  · have m : Y 0 2+Y 1 2=0 := H 2; linarith only [m,off 0 2 (by decide),off 1 2 (by decide),hv]
  · have m : Y 2 2=0 := H 2; linarith only [m,d 2,hEll]
  · have m : Y 0 1+Y 2 1=0 := H 1; linarith only [m,off 0 1 (by decide),off 2 1 (by decide),hv]
  · have m : Y 1 0+Y 2 0=0 := H 0; linarith only [m,off 1 0 (by decide),off 2 0 (by decide),hv]
  · have m : totalTriple Y 0=0 := H 0
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] at m
    change Y 0 0+Y 1 0+Y 2 0=0 at m
    linarith only [m,diag,off 1 0 (by decide),off 2 0 (by decide),hu]

def signedBlockCoefficient (K : ℝ) : Fin 7 → ℝ :=
  ![2*K-1,2*K-1,-K,2*K-1,-K,-K,1]

theorem deficitHessian_eq_block_sum (p K : ℝ) (Y Z : Triple) :
    deficitHessian p K Y Z=∑ r,signedBlockCoefficient K r*normHessian p (blockRows Y r) (blockRows Z r) := by
  simp only [deficitHessian,Fin.sum_univ_succ,signedBlockCoefficient,blockRows,pairTriple,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  simp only [show (0:Fin 2).succ=(1:Fin 3) by decide,
    show (0:Fin 1).succ.succ=(2:Fin 3) by decide]
  try simp only [add_comm (Y 2) (Y 0),add_comm (Y 1) (Y 0),
    add_comm (Z 2) (Z 0),add_comm (Z 1) (Z 0)]
  ring


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def blockIntervals (X : Fin 3 → Fin 3 → RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let a := X 0 j
  let b := X 1 j
  let c := X 2 j
  ![a,b,a.add b,c,a.add c,b.add c,(a.add b).add c] r

theorem blockIntervals_contains {X : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hX : ∀ i j,(X i j).Contains (Y i j)) (r : Fin 7) (j : Fin 3) :
    (blockIntervals X r j).Contains (blockRows Y r j) := by
  fin_cases r
  · exact hX _ _
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact hX _ _
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · exact RatInterval.contains_add (hX _ _) (hX _ _)
  · change (blockIntervals X 6 j).Contains (totalTriple Y j)
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq]
    exact RatInterval.contains_add (RatInterval.contains_add (hX _ _) (hX _ _)) (hX _ _)

def negativeBlock (r : Fin 7) : Bool := decide (r=2 ∨ r=4 ∨ r=5)

noncomputable def blockGain (K : ℝ) (r : Fin 7) : ℝ :=
  if negativeBlock r then K else if r=6 then 1 else 2*K-1

def blockGainLit (K : RatInterval) (r : Fin 7) : RatInterval :=
  if negativeBlock r then K else if r=6 then RatInterval.point 1 else
    ⟨2*K.lo-1,2*K.hi-1⟩

theorem blockGain_positive {K : RatInterval} (hK : 1≤K.lo) (r : Fin 7) :
    0≤(blockGainLit K r).lo := by
  unfold blockGainLit
  split_ifs <;> change _ ≤ _ <;> norm_num [RatInterval.point] <;> linarith only [hK]

theorem blockGain_contains {L : RatInterval} {K : ℝ} (hK : L.Contains K) (r : Fin 7) :
    (blockGainLit L r).Contains (blockGain K r) := by
  unfold blockGainLit blockGain
  split_ifs
  · exact hK
  · simpa only [Rat.cast_one] using RatInterval.point_contains 1
  · change (↑(2*L.lo-1):ℝ)≤2*K-1 ∧ 2*K-1≤(↑(2*L.hi-1):ℝ)
    push_cast
    exact ⟨by linarith only [hK.1],by linarith only [hK.2]⟩

theorem signedBlockCoefficient_gain (K : ℝ) (r : Fin 7) :
    signedBlockCoefficient K r=if negativeBlock r then -blockGain K r else blockGain K r := by
  fin_cases r <;> rfl

def midpoint (r : RatInterval) : ℚ := (r.lo+r.hi)/2
def radius (r : RatInterval) : ℚ := (r.hi-r.lo)/2

theorem in_radius {r : RatInterval} {x : ℝ} (h : r.Contains x) : |x-midpoint r|≤radius r := by
  apply abs_le.mpr
  unfold midpoint radius
  push_cast
  exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

structure TransverseCell where
  bounds : Fin 3 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ
  rounded : Fin 7 → Fin 7 → ℤ

structure TransverseBlockModel where
  bounds : Fin 7 → Fin 3 → RatInterval
  powers : Fin 7 → BlockPowers
  eps : Fin 7 → Fin 3 → ℚ

def TransverseCell.block (c : TransverseCell) (r : Fin 7) := blockIntervals c.bounds r

def TransverseCell.toBlocks (c : TransverseCell) : TransverseBlockModel := ⟨c.block,c.powers,c.eps⟩

def TransverseBlockModel.crossGainRange (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7)
    (j : Fin 3) : RatInterval := (blockGainLit K r).mulNonneg ((c.powers r).gainRange (c.bounds r) j)

def TransverseBlockModel.rationalGain (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) : ℚ :=
  let W := c.crossGainRange K r j
  if negativeBlock r then W.hi else W.lo

def TransverseBlockModel.part (c : TransverseBlockModel) (K : RatInterval) (r : Fin 7) (j : Fin 3) :
    Fin 7 → Fin 7 → ℚ :=
  let l := c.bounds r (crossFirst j)
  let h := c.bounds r (crossSecond j)
  crossMatrix (negativeBlock r) (midpoint l) (midpoint h) (radius l) (radius h)
    (c.eps r j) (c.rationalGain K r j) (blockRowForm r (crossFirst j)) (blockRowForm r (crossSecond j))

def TransverseBlockModel.matrix (c : TransverseBlockModel) (K : RatInterval) (i j : Fin 7) : ℚ :=
  ∑ r,∑ l,c.part K r l i j

abbrev TransverseCell.crossGainRange (c : TransverseCell) := c.toBlocks.crossGainRange
abbrev TransverseCell.rationalGain (c : TransverseCell) := c.toBlocks.rationalGain
abbrev TransverseCell.part (c : TransverseCell) := c.toBlocks.part
abbrev TransverseCell.matrix (c : TransverseCell) := c.toBlocks.matrix

def TransverseBlockModel.Valid (c : TransverseBlockModel) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧ (∀ r,(c.powers r).Valid (c.bounds r) P) ∧
    (∀ r j,0<c.eps r j ∧ c.eps r j≤1)

instance transverseBlockModelValidDecidable (c : TransverseBlockModel) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseBlockModel.Valid
  infer_instance

def transverseScale : ℚ := 10^10

def TransverseCell.Valid (c : TransverseCell) (P K : RatInterval) : Prop :=
  2<P.lo ∧ 1≤K.lo ∧
  (∀ r,(c.powers r).Valid (c.block r) P) ∧
  (∀ r j,0<c.eps r j ∧ c.eps r j≤1) ∧
  (∀ i j,c.rounded i j=c.rounded j i) ∧
  (∀ i j,|transverseScale*c.matrix K i j-(c.rounded i j:ℚ)|≤1) ∧
  check 7 (fun i j => c.rounded i j-(if i=j then (7:ℤ) else 0))=true

instance transverseCellValidDecidable (c : TransverseCell) (P K : RatInterval) : Decidable (c.Valid P K) := by
  unfold TransverseCell.Valid
  infer_instance

private theorem quadratic_sum {α : Type*} [Fintype α] {n : ℕ}
    (M : α → Fin n → Fin n → ℝ) (x : Fin n → ℝ) :
    quadratic (fun i j => ∑ r,M r i j) x=∑ r,quadratic (M r) x := by
  unfold quadratic
  simp only [Finset.sum_mul]
  calc
    _ = ∑ i,∑ r,∑ j,M r i j*x i*x j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem TransverseBlockModel.lower_bound {c : TransverseBlockModel} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ r j,(c.bounds r j).Contains (blockRows Y r j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    (p-1)*quadratic (fun i j => (c.matrix K i j:ℝ)) (transverseCoordinates Z)≤
      deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hP₀ : 0<P.lo := (by norm_num : (0:ℚ)<2).trans hc.1
  let x := transverseCoordinates Z
  have E (r : Fin 7) (j : Fin 3) : quadratic (fun a b => (c.part K r j a b:ℝ)) x ≤
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    let v := blockRows Y r
    have hV (i : Fin 3) : (c.bounds r i).Contains (v i) := hY r i
    have hMag := blockGain_contains hk r
    have hMag₀ := blockGain_positive hc.2.1 r
    have hG := BlockPowers.gain_contains (b:=c.powers r) (hc.2.2.1 r) hV hp hP₀ j
    have hG₀ := BlockPowers.gain_lo_nonneg (hc.2.2.1 r) j
    have hW : (c.crossGainRange K r j).Contains (blockGain k r * crossGain p v j) :=
      RatInterval.contains_mulNonneg hMag hG hMag₀ hG₀
    have hW₀ : (0:ℚ) ≤ (c.crossGainRange K r j).lo := mul_nonneg hMag₀ hG₀
    have hWlo : (0:ℝ) ≤ (c.crossGainRange K r j).lo := by exact_mod_cast hW₀
    have hB₀ : 0≤c.rationalGain K r j := by
      unfold TransverseBlockModel.rationalGain
      split_ifs
      · have : (0:ℝ)≤(c.crossGainRange K r j).hi := hWlo.trans (hW.1.trans hW.2)
        exact_mod_cast this
      · exact hW₀
    have step := crossMatrix_lower_bound
      (negative:=negativeBlock r) (ε:=c.eps r j) (bound:=c.rationalGain K r j)
      (gain:=blockGain k r*crossGain p v j) (blockRowForm r (crossFirst j))
      (blockRowForm r (crossSecond j)) x (in_radius (hV (crossFirst j))) (in_radius (hV (crossSecond j)))
      (hc.2.2.2 r j).1 (hc.2.2.2 r j).2 (hWlo.trans hW.1) hB₀ (by
        unfold TransverseBlockModel.rationalGain
        split_ifs <;> [exact hW.2; exact hW.1])
    change quadratic (fun a b => (c.part K r j a b:ℝ)) x≤_ at step
    rw [← transverse_block_eq hZ r (crossFirst j),← transverse_block_eq hZ r (crossSecond j)] at step
    rw [signedBlockCoefficient_gain]
    change _ ≤ _ * (crossGain p v j * _)
    split_ifs with hn <;> simp only [hn,Bool.false_eq_true,if_true,if_false] at step <;>
      simpa only [v,neg_mul,mul_assoc] using step
  have hDef : deficitHessian p k Y Z=(p-1)*∑ r,∑ j,
      signedBlockCoefficient k r * (crossGain p (blockRows Y r) j *
        (blockRows Y r (crossFirst j)*blockRows Z r (crossSecond j)-
          blockRows Y r (crossSecond j)*blockRows Z r (crossFirst j))^2) := by
    rw [deficitHessian_eq_block_sum]
    have H (r : Fin 7) := normHessian_crossGain hp₂ (hne r) (blockRows Z r)
    simp only [H]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hMatrix : quadratic (fun i j => (c.matrix K i j:ℝ)) x=
      ∑ r,∑ j,quadratic (fun a b => (c.part K r j a b:ℝ)) x := by
    unfold TransverseBlockModel.matrix
    push_cast
    rw [quadratic_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [quadratic_sum]
  rw [hDef,hMatrix]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun j _ => E r j) (by linarith only [hp₂])

theorem TransverseCell.sound {c : TransverseCell} {P K : RatInterval}
    (hc : c.Valid P K) {p k : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    {Y : Triple} (hY : ∀ i j,(c.bounds i j).Contains (Y i j))
    (hne : ∀ r,blockRows Y r≠0) {Z : Triple} (hZ : TransverseDirection Z) :
    0≤deficitHessian p k Y Z := by
  have hp₂ : (2:ℝ)<p := (by exact_mod_cast hc.1 : (2:ℝ)<P.lo).trans_le hp.1
  have hcoeff : c.toBlocks.Valid P K := ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1⟩
  have hLower := c.toBlocks.lower_bound hcoeff hp hk (blockIntervals_contains hY) hne hZ
  have hRounded := integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
    (M:=fun i j => (c.matrix K i j:ℝ)) (by norm_num [transverseScale]) c.rounded
    hc.2.2.2.2.1 (fun i j => by exact_mod_cast hc.2.2.2.2.2.1 i j) hc.2.2.2.2.2.2
      (transverseCoordinates Z)
  exact (mul_nonneg (by linarith only [hp₂]) hRounded).trans hLower


end HlawkaSchatten.MiddlePrimal
end

section

open Set
open scoped BigOperators

namespace HlawkaSchatten.MiddlePrimal

private noncomputable def weightPrimitive (t : ℝ) : ℝ := t - t^2/2

private theorem weighted_second_derivative_segment {f g h : ℝ → ℝ} {a b L : ℝ}
    (hab : a≤b) (hb : b≤1)
    (hDeriv : ∀ t ∈ Icc a b, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ t ∈ Icc a b, L≤h t) :
    L*(weightPrimitive b-weightPrimitive a) ≤
      (f b+(1-b)*g b)-(f a+(1-a)*g a) := by
  let F (t : ℝ) := f t+(1-t)*g t-L*weightPrimitive t
  have hF (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt F ((1-t)*(h t-L)) t := by
    have hi := hasDerivAt_id t
    have hW : HasDerivAt weightPrimitive (1-t) t := by
      apply (hi.sub ((hi.pow 2).div_const 2)).congr_deriv
      simp [id_eq]
    obtain ⟨hd₁,hd₂⟩ := hDeriv t ht
    apply ((hd₁.add ((hi.const_sub 1).mul hd₂)).sub (hW.const_mul L)).congr_deriv
    simp only [id_eq]
    ring
  have hMono : MonotoneOn F (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
    · exact fun t ht ↦ (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hT : t ∈ Icc a b := interior_subset ht
      rw [(hF t hT).deriv]
      exact mul_nonneg (sub_nonneg.mpr (hT.2.trans hb)) (sub_nonneg.mpr (hBound t hT))
  have h := hMono ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  dsimp only [F] at h
  linarith only [h]

/-- Integrate piecewise constant lower bounds on the second derivative with weight `1-t`. -/
theorem weighted_second_derivative_mesh {f g h : ℝ → ℝ} {n : ℕ} (knot L : ℕ → ℝ)
    (hStart : knot 0=0) (hEnd : knot n=1)
    (hMesh : ∀ i<n, 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (knot i) (knot (i+1)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*(weightPrimitive (knot (i+1))-weightPrimitive (knot i))) ≤
      f 1-f 0-g 0 := by
  let P (t : ℝ) := f t+(1-t)*g t
  have hSum := Finset.sum_le_sum (s:=Finset.range n) (fun i hi ↦ by
    have hi' := Finset.mem_range.mp hi
    have hM := hMesh i hi'
    exact weighted_second_derivative_segment hM.2.1 hM.2.2
      (fun t ht ↦ hDeriv t ⟨hM.1.trans ht.1,ht.2.trans hM.2.2⟩) (hBound i hi'))
  change _ ≤ (∑ i ∈ Finset.range n, (P (knot (i+1))-P (knot i))) at hSum
  rw [Finset.sum_range_sub (fun i ↦ P (knot i)),hStart,hEnd] at hSum
  dsimp only [P] at hSum
  linarith only [hSum]

/-- The exact weight of an equal subinterval of `[0,1]` in the Taylor bound. -/
noncomputable def uniformTaylorWeight (n i : ℕ) : ℝ := (2*((n:ℝ)-i)-1)/(2*(n:ℝ)^2)

theorem weighted_second_derivative_uniform {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n) (L : ℕ → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i<n, ∀ t ∈ Icc (i/(n:ℝ)) ((i+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i ∈ Finset.range n, L i*uniformTaylorWeight n i) ≤ f 1-f 0-g 0 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast hn
  let knot (i : ℕ) : ℝ := i/(n:ℝ)
  have hMesh (i : ℕ) (hi : i<n) : 0≤knot i ∧ knot i≤knot (i+1) ∧ knot (i+1)≤1 := by
    refine ⟨by dsimp [knot]; positivity, ?_, (div_le_one hN).2 ?_⟩
    · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ i) hN.le
    · exact_mod_cast Nat.succ_le_of_lt hi
  have hSum := weighted_second_derivative_mesh knot L (by simp [knot])
    (by simp [knot,hN.ne']) hMesh hDeriv hBound
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) hSum
  intro i _
  congr 1
  unfold uniformTaylorWeight knot weightPrimitive
  push_cast
  field_simp
  ring

theorem weighted_second_derivative_uniform_fin {f g h : ℝ → ℝ} {n : ℕ} (hn : 0<n)
    (L : Fin n → ℝ)
    (hDeriv : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt f (g t) t ∧ HasDerivAt g (h t) t)
    (hBound : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), L i≤h t) :
    (∑ i : Fin n, L i*uniformTaylorWeight n i.val) ≤ f 1-f 0-g 0 := by
  let L' (i : ℕ) := if hi : i<n then L ⟨i,hi⟩ else 0
  have H := weighted_second_derivative_uniform hn L' hDeriv
    (fun i hi t ht ↦ by simpa only [L', dif_pos hi] using hBound ⟨i,hi⟩ t ht)
  rw [← Fin.sum_univ_eq_sum_range] at H
  simpa only [L', dif_pos (Fin.isLt _), Fin.eta] using H


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

structure TransverseTaylorCell (n : ℕ) where
  path : Fin n → TransverseBlockModel
  rounded : Fin 7 → Fin 7 → ℤ

def TransverseTaylorCell.weightNumerator {n : ℕ} (i : Fin n) : ℚ := 2*((n:ℚ)-i.val)-1

def TransverseTaylorCell.matrix {n : ℕ} (c : TransverseTaylorCell n) (K : RatInterval)
    (a b : Fin 7) : ℚ :=
  ∑ i : Fin n, weightNumerator i * (c.path i).matrix K a b

def TransverseTaylorCell.Valid {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellValidDecidable {n : ℕ} (c : TransverseTaylorCell n) (P K : RatInterval) :
    Decidable (c.Valid P K) := by
  unfold TransverseTaylorCell.Valid
  infer_instance

private theorem quadratic_weighted_sum {n : ℕ} (w : Fin n → ℝ) (M : Fin n → Fin 7 → Fin 7 → ℝ)
    (x : Fin 7 → ℝ) :
    quadratic (fun a b ↦ ∑ i, w i * M i a b) x = ∑ i, w i * quadratic (M i) x := by
  unfold quadratic
  simp only [Finset.sum_mul, Finset.mul_sum]
  calc
    _ = ∑ a, ∑ i, ∑ b, (w i * M i a b) * x a * x b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = ∑ i, ∑ a, ∑ b, (w i * M i a b) * x a * x b := Finset.sum_comm
    _ = _ := by simp only [mul_assoc]

theorem TransverseTaylorCell.sound {n : ℕ} {c : TransverseTaylorCell n} {P K : RatInterval}
    (hn : 0<n) (hc : c.Valid P K) {p k ell u v w : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)≤tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hQ : 0≤quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x :=
    integer_padded_quadratic_nonneg (scale:=(transverseScale:ℝ))
      (M:=fun a b ↦ (c.matrix K a b:ℝ)) (by norm_num [transverseScale]) c.rounded
      hc.2.1 (fun a b ↦ by exact_mod_cast hc.2.2.1 a b) hc.2.2.2 x
  have hMatrix : quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x =
      ∑ i, (weightNumerator i:ℝ)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    unfold TransverseTaylorCell.matrix
    push_cast
    exact quadratic_weighted_sum _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hWeighted : 0≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    have he : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
        ((p-1)/(2*(n:ℝ)^2))*quadratic (fun a b ↦ (c.matrix K a b:ℝ)) x := by
      rw [hMatrix,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
      push_cast
      ring
    rw [he]
    exact mul_nonneg (div_nonneg (by linarith only [hp₂]) (by positivity)) hQ
  have hD := orbit_line_derivatives (K:=k) hp₂ hell hv hu hX
  dsimp only at hD
  have hBound (i : Fin n) (t : ℝ) (ht : t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ))) :
      L i ≤ deficitHessian p k (orbitAverage X+t • Z) Z := by
    have ht₀ : (0:ℝ)≤(i.val:ℝ)/n := by positivity
    have ht₁ : ((i.val+1:ℕ):ℝ)/n≤1 := (div_le_one hN).2 (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact (c.path i).lower_bound (hc.1 i) hp hk (hPath i t ht)
      (hne t ⟨ht₀.trans ht.1,ht.2.trans ht₁⟩) (transverse_orbit_difference X)
  have H := hWeighted.trans (weighted_second_derivative_uniform_fin hn L hD.2.2.2 hBound)
  rw [hD.1,hD.2.1,hD.2.2.1,sub_zero] at H
  exact sub_nonneg.mp H

theorem cyclic_deficit_growth_of_endpoints {p lo hi : ℝ} {X : Triple}
    (hlo : lo≤cyclicConstant p) (hhi : cyclicConstant p≤hi)
    (hL : tripleDeficit p lo (orbitAverage X)≤tripleDeficit p lo X)
    (hU : tripleDeficit p hi (orbitAverage X)≤tripleDeficit p hi X) :
    tripleDeficit p (cyclicConstant p) (orbitAverage X)≤tripleDeficit p (cyclicConstant p) X := by
  let K := cyclicConstant p
  let gap (k : ℝ) := tripleDeficit p k X-tripleDeficit p k (orbitAverage X)
  have hL' : 0≤gap lo := sub_nonneg.mpr hL
  have hU' : 0≤gap hi := sub_nonneg.mpr hU
  rcases lt_or_eq_of_le (hlo.trans hhi) with h | h
  · have hMix : (hi-lo)*gap K=(hi-K)*gap lo+(K-lo)*gap hi := by
      unfold gap tripleDeficit hlawkaDeficit
      ring
    have hG : 0≤(hi-lo)*gap K := by
      rw [hMix]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hL') (mul_nonneg (sub_nonneg.mpr hlo) hU')
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hG (sub_pos.mpr h))
  · have he : K=lo := le_antisymm (hhi.trans h.ge) hlo
    change tripleDeficit p K (orbitAverage X)≤tripleDeficit p K X
    rwa [he]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem crossMatrix_swap {n : ℕ} (s : Bool) (a b c d e g : ℚ)
    (f h : Fin n → ℚ) (i j : Fin n) :
    crossMatrix s a b c d e g f h i j=crossMatrix s a b c d e g f h j i := by
  simp only [crossMatrix,rankOne]
  ring

private theorem transverseTaylorCell_matrix_swap {n : ℕ} (c : TransverseTaylorCell n)
    (K : RatInterval) (a b : Fin 7) : c.matrix K a b=c.matrix K b a := by
  unfold TransverseTaylorCell.matrix
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  unfold TransverseBlockModel.matrix
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro l _
  unfold TransverseBlockModel.part
  exact crossMatrix_swap _ _ _ _ _ _ _ _ _ _ _

theorem TransverseTaylorCell.valid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} (hPath : ∀ i, (c.path i).Valid P K)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b-(if a=b then (7:ℤ) else 0))=true) : c.Valid P K := by
  refine ⟨hPath,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [transverseTaylorCell_matrix_swap c K a b,hSymm a b]
    exact hRound b a hba


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

private theorem normHessian_permute (p : ℝ) (x z : Fin 3 → ℝ) (e : Equiv.Perm (Fin 3)) :
    normHessian p (x ∘ e) (z ∘ e)=normHessian p x z := by
  have hs : powerSum p (x ∘ e)=powerSum p x :=
    Equiv.sum_comp e (fun i => |x i|^p)
  have hp : powerPair p (x ∘ e) (z ∘ e)=powerPair p x z :=
    Equiv.sum_comp e (fun i => |x i|^(p-2)*x i*z i)
  have hr : radialCoefficient p (x ∘ e) (z ∘ e)=radialCoefficient p x z := by
    simp only [radialCoefficient,hp,hs]
  have he (a : ℝ) : powerResidual p (x ∘ e) (z ∘ e) a=powerResidual p x z a :=
    Equiv.sum_comp e (fun i => |x i|^(p-2)*(z i-a*x i)^2)
  simp only [normHessian,hs,hr,he]

private theorem total_conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) :
    totalTriple (conjugate e X)=totalTriple X ∘ e := by
  ext i
  change (∑ j, X (e j) (e i))=∑ j,X j (e i)
  exact Equiv.sum_comp e (fun j => X j (e i))

private theorem pair_conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) (i : Fin 3) :
    pairTriple (conjugate e X) i=pairTriple X (e i) ∘ e := by
  have hp (Y : Triple) (j : Fin 3) : pairTriple Y j=totalTriple Y-Y j := by
    rw [HlawkaSchatten.DiagonalRealBundle.totalTriple_eq]
    fin_cases j
    · change Y 1+Y 2=Y 0+Y 1+Y 2-Y 0; abel
    · change Y 0+Y 2=Y 0+Y 1+Y 2-Y 1; abel
    · change Y 0+Y 1=Y 0+Y 1+Y 2-Y 2; abel
  rw [hp,hp,total_conjugate]
  rfl

theorem deficitHessian_conjugate (p K : ℝ) (e : Equiv.Perm (Fin 3)) (X Z : Triple) :
    deficitHessian p K (conjugate e X) (conjugate e Z)=deficitHessian p K X Z := by
  have hRows (i : Fin 3) : normHessian p (conjugate e X i) (conjugate e Z i)=
      normHessian p (X (e i)) (Z (e i)) := normHessian_permute p _ _ e
  simp only [deficitHessian,hRows,total_conjugate,pair_conjugate,normHessian_permute]
  rw [Equiv.sum_comp e (fun i => normHessian p (X i) (Z i)),
    Equiv.sum_comp e (fun i => normHessian p (pairTriple X i) (pairTriple Z i))]

theorem averages_conjugate (e : Equiv.Perm (Fin 3)) (Z : Triple) :
    averageDiagonal (conjugate e Z)=averageDiagonal Z ∧
      averageOffDiagonal (conjugate e Z)=averageOffDiagonal Z := by
  have hd (R : Triple) : averageDiagonal R=(∑ j,R j j)/3 := by
    simp only [averageDiagonal,Fin.sum_univ_three]
  have ho (R : Triple) : averageOffDiagonal R=(∑ j,∑ i,if j=i then (0:ℝ) else R j i)/6 := by
    simp only [averageOffDiagonal,Fin.sum_univ_three]
    norm_num [Fin.ext_iff]
    ring
  refine ⟨?_,?_⟩
  · rw [hd]
    change (∑ j,Z (e j) (e j))/3=averageDiagonal Z
    rw [Equiv.sum_comp e (fun j => Z j j),←hd]
  · rw [ho]
    have hsum : (∑ j,∑ i,if j=i then (0:ℝ) else conjugate e Z j i)=
        ∑ j,∑ i,if j=i then (0:ℝ) else Z j i := calc
      _ = ∑ j,∑ i,if e j=e i then (0:ℝ) else Z (e j) (e i) := by
        simp only [conjugate,e.injective.eq_iff]
      _ = ∑ j,∑ i,if e j=i then (0:ℝ) else Z (e j) i := by
        apply Finset.sum_congr rfl
        intro j _
        exact Equiv.sum_comp e (fun i => if e j=i then (0:ℝ) else Z (e j) i)
      _ = _ := Equiv.sum_comp e (fun j => ∑ i,if j=i then (0:ℝ) else Z j i)
    rw [hsum,←ho]

theorem transverse_conjugate (e : Equiv.Perm (Fin 3)) {Z : Triple} (hZ : TransverseDirection Z) :
    TransverseDirection (conjugate e Z) :=
  ⟨(averages_conjugate e Z).1.trans hZ.1,(averages_conjugate e Z).2.trans hZ.2⟩

theorem orbitAverage_conjugate (e : Equiv.Perm (Fin 3)) (X : Triple) :
    orbitAverage (conjugate e X)=orbitAverage X := by
  ext i j
  rw [orbitAverage_apply,orbitAverage_apply,(averages_conjugate e X).1,(averages_conjugate e X).2]

theorem tripleDeficit_conjugate (p K : ℝ) (e : Equiv.Perm (Fin 3)) (X : Triple) :
    tripleDeficit p K (conjugate e X)=tripleDeficit p K X := by
  rw [HlawkaSchatten.DiagonalRealBundle.tripleDeficit_eq_sums,
    HlawkaSchatten.DiagonalRealBundle.tripleDeficit_eq_sums]
  have hRows (i : Fin 3) : lpNorm p (conjugate e X i)=lpNorm p (X (e i)) := by
    change lpNorm p (X (e i) ∘ e)=lpNorm p (X (e i))
    rw [lpNorm_comp_equiv]
  simp only [hRows,total_conjugate,pair_conjugate,lpNorm_comp_equiv]
  rw [Equiv.sum_comp e (fun i => lpNorm p (X i)),Equiv.sum_comp e (fun i => lpNorm p (pairTriple X i))]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000

def middleP : RatInterval := ⟨349/100,351/100⟩
def middleK : RatInterval := ⟨25389/20000,27/20⟩

abbrev MiddleBox (X : Triple) := ClosedCyclicBox (113/200) (131/200) (727/1000) (823/1000) X

def middleEntry (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-131/200,-113/200⟩ else ⟨727/1000,823/1000⟩

def halfInterval (r : RatInterval) (b : Bool) : RatInterval :=
  if b then ⟨midpoint r,r.hi⟩ else ⟨r.lo,midpoint r⟩

def middleCellBounds (bits : Fin 3 → Fin 3 → Bool) (i j : Fin 3) : RatInterval :=
  halfInterval (middleEntry i j) (bits i j)

def decodedMiddleCell (code : Fin 512) (i j : Fin 3) : Bool :=
  code.val.testBit (8-(i.val*3+j.val))

private def bitWeight (b : Bool) (w : ℕ) : ℕ := if b then w else 0

private theorem bitWeight_le (b : Bool) (w : ℕ) : bitWeight b w≤w := by
  cases b <;> simp [bitWeight]

def encodedMiddleCell (bits : Fin 3 → Fin 3 → Bool) : Fin 512 :=
  ⟨bitWeight (bits 0 0) 256 + bitWeight (bits 0 1) 128 + bitWeight (bits 0 2) 64 +
    bitWeight (bits 1 0) 32 + bitWeight (bits 1 1) 16 + bitWeight (bits 1 2) 8 +
    bitWeight (bits 2 0) 4 + bitWeight (bits 2 1) 2 + bitWeight (bits 2 2) 1, by
      have h00 := bitWeight_le (bits 0 0) 256
      have h01 := bitWeight_le (bits 0 1) 128
      have h02 := bitWeight_le (bits 0 2) 64
      have h10 := bitWeight_le (bits 1 0) 32
      have h11 := bitWeight_le (bits 1 1) 16
      have h12 := bitWeight_le (bits 1 2) 8
      have h20 := bitWeight_le (bits 2 0) 4
      have h21 := bitWeight_le (bits 2 1) 2
      have h22 := bitWeight_le (bits 2 2) 1
      omega⟩

theorem decode_encodedMiddleCell : ∀ bits, decodedMiddleCell (encodedMiddleCell bits)=bits := by
  decide +kernel

theorem middleBox_cell {Y : Triple} (hY : MiddleBox Y) :
    ∃ code : Fin 512, ∀ i j,(middleCellBounds (decodedMiddleCell code) i j).Contains (Y i j) := by
  classical
  let b (i j : Fin 3) := decide ((midpoint (middleEntry i j):ℝ) ≤ Y i j)
  refine ⟨encodedMiddleCell b,?_⟩
  rw [decode_encodedMiddleCell]
  intro i j
  have hBox : (middleEntry i j).Contains (Y i j) := by
    have h := hY i j
    by_cases hdiag : i=j
    · simp only [middleEntry,hdiag,if_true,RatInterval.Contains,Rat.cast_div,Rat.cast_neg,
        Rat.cast_ofNat] at h ⊢
      exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
    · simp only [middleEntry,hdiag,if_false,RatInterval.Contains,Rat.cast_div,Rat.cast_neg,
        Rat.cast_ofNat] at h ⊢
      exact h
  unfold middleCellBounds halfInterval b
  by_cases hh : (midpoint (middleEntry i j):ℝ) ≤ Y i j
  · simp only [hh,decide_true,if_true]
    exact ⟨hh,hBox.2⟩
  · simp only [hh,decide_false,Bool.false_eq_true,if_false]
    exact ⟨hBox.1,(lt_of_not_ge hh).le⟩

theorem middleBox_conjugate (e : Equiv.Perm (Fin 3)) {Y : Triple} (hY : MiddleBox Y) :
    MiddleBox (conjugate e Y) := by
  intro i j
  simpa only [conjugate,e.injective.eq_iff] using hY (e i) (e j)

theorem middleCell_conjugate (e : Equiv.Perm (Fin 3)) {code code' : Fin 512} {Y : Triple}
    (hY : ∀ i j,(middleCellBounds (decodedMiddleCell code) i j).Contains (Y i j))
    (h : ∀ i j,decodedMiddleCell code' i j = decodedMiddleCell code (e i) (e j)) :
    ∀ i j,(middleCellBounds (decodedMiddleCell code') i j).Contains (conjugate e Y i j) := by
  intro i j
  simpa only [middleCellBounds,middleEntry,e.injective.eq_iff,h,conjugate] using hY (e i) (e j)

theorem middleBox_hessian_of_cells (representative : Fin 104 → Fin 512)
    (cover : ∀ code : Fin 512, ∃ (i : Fin 104) (r : Fin 6),
      ∀ a b,decodedMiddleCell (representative i) a b=
        decodedMiddleCell code (permutation3 r a) (permutation3 r b))
    (verified : ∀ i, ∃ C : TransverseCell, C.Valid middleP middleK ∧
      C.bounds=middleCellBounds (decodedMiddleCell (representative i)))
    {p k : ℝ} (hp : middleP.Contains p) (hk : middleK.Contains k)
    {Y Z : Triple} (hY : MiddleBox Y) (hZ : TransverseDirection Z) : 0≤deficitHessian p k Y Z := by
  obtain ⟨code,hC⟩ := middleBox_cell hY
  obtain ⟨i,r,hr⟩ := cover code
  obtain ⟨C,hv,he⟩ := verified i
  let e := permutation3 r
  have hM := middleCell_conjugate e hC hr
  have hY' := middleBox_conjugate e hY
  have hNZ := block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) hY'
  have H := TransverseCell.sound hv hp hk (by rw [he]; exact hM) hNZ (transverse_conjugate e hZ)
  rwa [deficitHessian_conjugate] at H


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000
set_option Elab.async false

def middleHessianRepresentative (i : Fin 104) : Fin 512 := Fin.ofNat _ (580581790142969355867696060617024666105321758836200633529120165279791740179083809650578022126274554095666769342602387262139343377268221138595379394381357582311415818216908602884791076542388845924142631391951380681319873752315493687641706464366195842148636532456400294734614676111872 >>> (9*i.val))

private def word (j : Fin 512) : ℕ := (18992298138058008951848918524016010829522781073484990256449065401508245628955984405129688472051693140463378125970629270822730448836581807125344027060153511958218706695488687872414417612022504255243302165620981380339330231548801674792063618577282761137677276769202946486819611871182986022851299156525439449220961043402076373288566433215053826528488915629657158834442624838685408193381920912638726753821083282816257238583847870749291795257287505189512740036652527115378753366615938957235525026150175963654578983951824988026192536716838530773507298308525144990682290254838944346397982542067402503010482287465618126495864956756587010559905212460418875620657360832961069192530856624056545892264312303550823457599980755285591966143441338338589992868162728128417133823553440492666189322448343304851193824561021337754956392646738098468674472306379439174999403548027612505378253356159760109834764179422774519573293719073236197948221620240472970945634962148391341455042376359749012372893987158398936017511189259976313291542961279480757841081648143653324054648607901609310508382867178708327380341389741277395039846475076275327504232072185339885092816804395038988217871881733512061987360010600554176862710645155258562545795512244960052080727967070504136043194374610714628819013341876750600467339703843818037114714096020841246911300688820830140723890770352152406529914570426680919571319654928228186491649527447690702529177773584018114127961173867163635206387332940488060281127124120664053956420826326140561480592925235886540406965270904762504330333914112 >>> (10*j.val)) % 1024

private theorem chosen_orbit : ∀ (code : Fin 512) (a b : Fin 3),
    let i : Fin 104 := Fin.ofNat _ (word code % 128)
    let e := permutation3 (Fin.ofNat _ (word code / 128))
    decodedMiddleCell (middleHessianRepresentative i) a b = decodedMiddleCell code (e a) (e b) := by
  decide +kernel

theorem middleHessianOrbitCover (code : Fin 512) : ∃ (i : Fin 104) (r : Fin 6),
    ∀ a b, decodedMiddleCell (middleHessianRepresentative i) a b =
      decodedMiddleCell code (permutation3 r a) (permutation3 r b) :=
  ⟨Fin.ofNat _ (word code % 128),Fin.ofNat _ (word code / 128),chosen_orbit code⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def seamTransverseEntry (ell u v w : ℚ) (i j : Fin 3) : RatInterval :=
  if i=j then ⟨-u,-ell⟩ else ⟨v,w⟩

def seamTransverseGridCell (ell u v w : ℚ) (code : Fin 512) (i j : Fin 3) : RatInterval :=
  halfInterval (seamTransverseEntry ell u v w i j) (decodedMiddleCell code i j)

private theorem seamTransverseGridCell_covers {ell u v w : ℚ} {Y : Triple}
    (hY : ClosedCyclicBox ell u v w Y) :
    ∃ code : Fin 512, ∀ i j,(seamTransverseGridCell ell u v w code i j).Contains (Y i j) := by
  classical
  let B := seamTransverseEntry ell u v w
  let bits (i j : Fin 3) := decide ((midpoint (B i j):ℝ)≤Y i j)
  refine ⟨encodedMiddleCell bits,?_⟩
  intro i j
  unfold seamTransverseGridCell
  rw [decode_encodedMiddleCell]
  have hBox : (B i j).Contains (Y i j) := by
    have H := hY i j
    by_cases hd : i=j
    · simpa only [B,seamTransverseEntry,hd,if_true,RatInterval.Contains,Rat.cast_neg] using H
    · simpa only [B,seamTransverseEntry,hd,if_false,RatInterval.Contains] using H
  change (halfInterval (B i j) (bits i j)).Contains (Y i j)
  by_cases hh : (midpoint (B i j):ℝ)≤Y i j
  · simp only [halfInterval,bits,hh,decide_true,if_true]
    exact ⟨hh,hBox.2⟩
  · simp only [halfInterval,bits,hh,decide_false,Bool.false_eq_true,if_false]
    exact ⟨hBox.1,(lt_of_not_ge hh).le⟩

def SeamIntegratedGrowthOn (ell u v w : ℚ) (P M : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

theorem seamTransverseGrid_growth {ell u v w : ℚ} {P M : RatInterval} {K : Fin 2 → RatInterval}
    (h : ∀ i : Fin 104, SeamIntegratedGrowthOn ell u v w P M K
      (seamTransverseGridCell ell u v w (middleHessianRepresentative i)))
    {p : ℝ} (hp : P.Contains p) {Y : Triple} (hM : M.Contains (averageOffDiagonal Y))
    (hY : ClosedCyclicBox ell u v w Y) (r : Fin 2) :
    tripleDeficit p (K r).lo (orbitAverage Y)≤tripleDeficit p (K r).lo Y := by
  obtain ⟨code,hCode⟩ := seamTransverseGridCell_covers hY
  obtain ⟨i,j,hj⟩ := middleHessianOrbitCover code
  let e := permutation3 j
  have hCell (a b : Fin 3) :
      (seamTransverseGridCell ell u v w (middleHessianRepresentative i) a b).Contains
        (conjugate e Y a b) := by
    simpa only [seamTransverseGridCell,seamTransverseEntry,hj,conjugate,e.injective.eq_iff]
      using hCode (e a) (e b)
  have hM' : M.Contains (averageOffDiagonal (conjugate e Y)) := by
    rwa [(averages_conjugate e Y).2]
  have hY' : ClosedCyclicBox ell u v w (conjugate e Y) := by
    intro a b
    simpa only [conjugate,e.injective.eq_iff] using hY (e a) (e b)
  have H := h i hp hCell hM' hY' r
  rwa [orbitAverage_conjugate,tripleDeficit_conjugate] at H

theorem seamTransverseGrid_cyclic_growth {ell u v w : ℚ} {P M : RatInterval} {K : Fin 2 → RatInterval}
    (h : ∀ i : Fin 104, SeamIntegratedGrowthOn ell u v w P M K
      (seamTransverseGridCell ell u v w (middleHessianRepresentative i)))
    {p : ℝ} (hp : P.Contains p) {Y : Triple} (hM : M.Contains (averageOffDiagonal Y))
    (hY : ClosedCyclicBox ell u v w Y)
    (hl : ((K 0).lo:ℝ)≤cyclicConstant p) (hu : cyclicConstant p≤(K 1).lo) :
    tripleDeficit p (cyclicConstant p) (orbitAverage Y)≤tripleDeficit p (cyclicConstant p) Y :=
  cyclic_deficit_growth_of_endpoints hl hu (seamTransverseGrid_growth h hp hM hY 0)
    (seamTransverseGrid_growth h hp hM hY 1)


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5500000

def transverseOrbitBox (B : Fin 3 → Fin 3 → RatInterval) (M : RatInterval) :
    Fin 3 → Fin 3 → RatInterval :=
  fun i j => if i=j then (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3) else M

theorem transverseOrbitBox_contains {B : Fin 3 → Fin 3 → RatInterval} {M : RatInterval}
    {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j))
    (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseOrbitBox B M i j).Contains (orbitAverage Y i j) := by
  intro i j
  rw [transverseOrbitBox,orbitAverage_apply]
  by_cases h : i=j
  · rw [if_pos h,if_pos h.symm]
    have H := RatInterval.contains_scale
      (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
    convert H using 1
    unfold averageDiagonal
    push_cast
    ring
  · simp only [if_neg h,if_neg (Ne.symm h)]
    exact hM

private theorem transverse_affine_interval {c d t a b : ℝ} (ha : a≤t) (hb : t≤b) :
    min (c+a*d) (c+b*d)≤c+t*d ∧ c+t*d≤max (c+a*d) (c+b*d) := by
  rcases le_total (0:ℝ) d with h | h
  · exact ⟨(min_le_left _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ha h)),
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hb h)).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_right hb h)),
      (add_le_add le_rfl (mul_le_mul_of_nonpos_right ha h)).trans (le_max_left _ _)⟩

def transverseChordHull (A B T : RatInterval) : RatInterval :=
  let low (t : ℚ) := (1-t)*A.lo+t*B.lo
  let high (t : ℚ) := (1-t)*A.hi+t*B.hi
  ⟨min (low T.lo) (low T.hi),max (high T.lo) (high T.hi)⟩

theorem transverseChordHull_contains {A B T : RatInterval} {x y t : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) :
    (transverseChordHull A B T).Contains ((1-t)*x+t*y) := by
  have hC := sub_nonneg.mpr h1
  have lower := add_le_add (mul_le_mul_of_nonneg_left hx.1 hC) (mul_le_mul_of_nonneg_left hy.1 h0)
  have upper := add_le_add (mul_le_mul_of_nonneg_left hx.2 hC) (mul_le_mul_of_nonneg_left hy.2 h0)
  have L := (transverse_affine_interval (c:=(A.lo:ℝ)) (d:=(B.lo:ℝ)-A.lo) ht.1 ht.2).1
  have U := (transverse_affine_interval (c:=(A.hi:ℝ)) (d:=(B.hi:ℝ)-A.hi) ht.1 ht.2).2
  have E (u v s : ℝ) : u+s*(v-u)=(1-s)*u+s*v := by ring
  simp only [E] at L U
  unfold RatInterval.Contains transverseChordHull
  push_cast
  exact ⟨L.trans lower,upper.trans U⟩

def transversePathBlockIntervals (B : Fin 3 → Fin 3 → RatInterval) (M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  transverseChordHull (blockIntervals (transverseOrbitBox B M) r j) (blockIntervals B r j) T

theorem transverse_blockRows_orbit_line (Y : Triple) (t : ℝ) (r : Fin 7) (j : Fin 3) :
    blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j =
      (1-t)*blockRows (orbitAverage Y) r j+t*blockRows Y r j := by
  fin_cases r <;>
    simp [blockRows,HlawkaSchatten.DiagonalRealBundle.totalTriple_eq,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem transversePathBlockIntervals_contains
    {B : Fin 3 → Fin 3 → RatInterval} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transversePathBlockIntervals B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  rw [transverse_blockRows_orbit_line]
  exact transverseChordHull_contains (blockIntervals_contains (transverseOrbitBox_contains hY hM) r j)
    (blockIntervals_contains hY r j) ht h0 h1

def transverseMeshInterval {n : ℕ} (i : Fin n) : RatInterval :=
  ⟨(i.val:ℚ)/n,((i.val:ℚ)+1)/n⟩

def transverseEntrySplit (B : Fin 3 → Fin 3 → RatInterval) (i j : Fin 3)
    (right : Bool) : Fin 3 → Fin 3 → RatInterval :=
  let c := ((B i j).lo+(B i j).hi)/2
  fun a b => if a=i ∧ b=j then
    if right then ⟨c,(B i j).hi⟩ else ⟨(B i j).lo,c⟩
  else B a b

theorem transverseEntrySplit_covers {B : Fin 3 → Fin 3 → RatInterval} {Y : Triple}
    (hY : ∀ a b,(B a b).Contains (Y a b)) (i j : Fin 3) :
    ∃ right,∀ a b,(transverseEntrySplit B i j right a b).Contains (Y a b) := by
  let c : ℚ := ((B i j).lo+(B i j).hi)/2
  rcases le_total (Y i j) (c:ℝ) with h | h
  · refine ⟨false,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro (hY a b).1 h
    · simpa only [transverseEntrySplit,if_neg e] using hY a b
  · refine ⟨true,fun a b => ?_⟩
    by_cases e : a=i ∧ b=j
    · rcases e with ⟨rfl,rfl⟩
      simpa [transverseEntrySplit,RatInterval.Contains,c] using And.intro h (hY a b).2
    · simpa only [transverseEntrySplit,if_neg e] using hY a b


end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6500000

private abbrev Entry := Fin 3 × Fin 3
private abbrev Box := Fin 3 → Fin 3 → RatInterval

private def offPositions : Finset Entry := Finset.univ.filter (fun ij => ij.1≠ij.2)

private def maskRows (r : Fin 7) : Finset (Fin 3) :=
  ![{0},{1},{0,1},{2},{0,2},{1,2},{0,1,2}] r

private def selected (r : Fin 7) (j : Fin 3) : Finset Entry :=
  (((maskRows r).erase j).map ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩)

private theorem selected_off (r : Fin 7) (j : Fin 3) : selected r j ⊆ offPositions := by
  intro i hi
  rcases Finset.mem_map.mp hi with ⟨k,hk,rfl⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_erase.mp hk).1⟩

private def entriesSum (Y : Triple) (S : Finset Entry) : ℝ :=
  ∑ i ∈ S, Y i.1 i.2

private def entriesRange (B : Box) (S : Finset Entry) : RatInterval :=
  ⟨∑ i ∈ S,(B i.1 i.2).lo, ∑ i ∈ S,(B i.1 i.2).hi⟩

private theorem entriesRange_contains {B : Box} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (S : Finset Entry) :
    (entriesRange B S).Contains (entriesSum Y S) := by
  unfold entriesRange entriesSum RatInterval.Contains
  push_cast
  exact ⟨Finset.sum_le_sum (fun i _ => (hY i.1 i.2).1),
    Finset.sum_le_sum (fun i _ => (hY i.1 i.2).2)⟩

private theorem offSum_eq (Y : Triple) : entriesSum Y offPositions=6*averageOffDiagonal Y := by
  unfold entriesSum offPositions averageOffDiagonal
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_three]
  simp only [if_neg (by decide : (0:Fin 3)≠2),if_neg (by decide : (1:Fin 3)≠2),
    if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1)]
  ring

private def totalOffRange (B : Box) (M : RatInterval) : RatInterval :=
  let all := entriesRange B offPositions
  ⟨max (6*M.lo) all.lo,min (6*M.hi) all.hi⟩

private theorem totalOff_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    (totalOffRange B M).Contains (entriesSum Y offPositions) := by
  have H := entriesRange_contains hY offPositions
  have L : (6:ℝ)*M.lo≤entriesSum Y offPositions := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.1 (by norm_num)
  have U : entriesSum Y offPositions≤(6:ℝ)*M.hi := by
    rw [offSum_eq]
    exact mul_le_mul_of_nonneg_left hM.2 (by norm_num)
  unfold totalOffRange RatInterval.Contains
  push_cast
  exact ⟨max_le L H.1,le_min U H.2⟩

private def offSubsetRange (B : Box) (S : Finset Entry) (T : RatInterval) : RatInterval :=
  let given := entriesRange B S
  let other := entriesRange B (offPositions \ S)
  ⟨max given.lo (T.lo-other.hi),min given.hi (T.hi-other.lo)⟩

private theorem offSubsetRange_contains {B : Box} {T : RatInterval} {Y : Triple} {S : Finset Entry}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hs : S⊆offPositions)
    (hT : T.Contains (entriesSum Y offPositions)) :
    (offSubsetRange B S T).Contains (entriesSum Y S) := by
  have H := entriesRange_contains hY S
  have G := entriesRange_contains hY (offPositions \ S)
  have E : entriesSum Y (offPositions \ S)+entriesSum Y S=entriesSum Y offPositions :=
    Finset.sum_sdiff hs
  unfold offSubsetRange RatInterval.Contains
  push_cast
  exact ⟨max_le H.1 (by linarith only [G.2,hT.1,E]),le_min H.2 (by linarith only [G.1,hT.2,E])⟩

private theorem blockRows_eq_sums (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=∑ i ∈ maskRows r,Y i j := by
  fin_cases r <;>
    simp [blockRows,maskRows,Matrix.vecHead,Matrix.vecTail,Pi.add_apply,
      HlawkaSchatten.DiagonalRealBundle.totalTriple_eq] <;> ring

private theorem blockRows_eq_diag_off (Y : Triple) (r : Fin 7) (j : Fin 3) :
    blockRows Y r j=(if j∈maskRows r then Y j j else 0)+entriesSum Y (selected r j) := by
  rw [blockRows_eq_sums]
  simp only [entriesSum,selected,Finset.sum_map]
  by_cases h : j∈maskRows r
  · rw [if_pos h,add_comm]
    exact (Finset.sum_erase_add (maskRows r) (fun z => Y z j) h).symm
  · simp only [if_neg h,zero_add,Finset.erase_eq_self.mpr h]
    rfl

private def diagAverageRange (B : Box) : RatInterval :=
  (((B 0 0).add (B 1 1)).add (B 2 2)).scale (1/3)

private theorem diagAverage_contains {B : Box} {Y : Triple} (hY : ∀ i j,(B i j).Contains (Y i j)) :
    (diagAverageRange B).Contains (averageDiagonal Y) := by
  unfold diagAverageRange
  have H := RatInterval.contains_scale
    (RatInterval.contains_add (RatInterval.contains_add (hY 0 0) (hY 1 1)) (hY 2 2)) (1/3)
  convert H using 1
  unfold averageDiagonal
  push_cast
  ring

private def meanFromTotal (T : RatInterval) : RatInterval := T.scale (1/6)

private theorem meanFromTotal_contains {T : RatInterval} {Y : Triple} (hT : T.Contains (entriesSum Y offPositions)) :
    (meanFromTotal T).Contains (averageOffDiagonal Y) := by
  unfold meanFromTotal
  have H := RatInterval.contains_scale hT (1/6)
  rw [offSum_eq] at H
  convert H using 1
  push_cast
  ring

def transverseCoupledPathBlocks (B : Box) (M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let S := selected r j
  let off := totalOffRange B M
  let diag0 := if j∈maskRows r then diagAverageRange B else RatInterval.point 0
  let diag1 := if j∈maskRows r then B j j else RatInterval.point 0
  let origin := diag0.add ((meanFromTotal off).scale (S.card:ℚ))
  let target := diag1.add (offSubsetRange B S off)
  transverseChordHull origin target T

theorem transverseCoupledPathBlocks_contains
    {B : Box} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledPathBlocks B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hT := totalOff_contains hY hM
  have hS := offSubsetRange_contains hY (selected_off r j) hT
  have offMean := meanFromTotal_contains hT
  have hScale := RatInterval.contains_scale offMean ((selected r j).card:ℚ)
  have hOff (i : Entry) (hi : i∈selected r j) : orbitAverage Y i.1 i.2=averageOffDiagonal Y := by
    have h := (Finset.mem_filter.mp (selected_off r j hi)).2
    rw [orbitAverage_apply,if_neg (Ne.symm h)]
  have hOffsum : entriesSum (orbitAverage Y) (selected r j)=
      (((selected r j).card:ℚ):ℝ)*averageOffDiagonal Y := by
    unfold entriesSum
    rw [Finset.sum_congr rfl (fun i hi => hOff i hi)]
    simp
  rw [transverse_blockRows_orbit_line,blockRows_eq_diag_off Y,blockRows_eq_diag_off (orbitAverage Y),hOffsum]
  unfold transverseCoupledPathBlocks
  by_cases hh : j∈maskRows r
  · simp only [if_pos hh,orbitAverage_apply,if_pos rfl]
    exact transverseChordHull_contains (RatInterval.contains_add (diagAverage_contains hY) hScale)
      (RatInterval.contains_add (hY j j) hS) ht h0 h1
  · simp only [if_neg hh]
    have hZero : (RatInterval.point 0).Contains (0:ℝ) := by
      simpa only [Rat.cast_zero] using RatInterval.point_contains (0:ℚ)
    exact transverseChordHull_contains (RatInterval.contains_add hZero hScale)
      (RatInterval.contains_add hZero hS) ht h0 h1

def transverseMeanContractBox (B : Box) (M : RatInterval) : Box :=
  fun i j => if i=j then B i j else offSubsetRange B {(i,j)} (M.scale 6)

theorem transverseMeanContractBox_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    ∀ i j,(transverseMeanContractBox B M i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · simpa [transverseMeanContractBox,h] using hY i j
  have H := RatInterval.contains_scale hM (6:ℚ)
  have T : (M.scale 6).Contains (entriesSum Y offPositions) := by
    rw [offSum_eq]
    simpa only [Rat.cast_ofNat] using H
  have ss : ({(i,j)}:Finset Entry)⊆offPositions := by
    rw [Finset.singleton_subset_iff]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  simpa only [transverseMeanContractBox,if_neg h,entriesSum,Finset.sum_singleton] using
    offSubsetRange_contains hY ss T

def transverseMeanBoxAdmissible (B : Box) (M : RatInterval) : Prop :=
  6*M.lo≤(entriesRange B offPositions).hi ∧ (entriesRange B offPositions).lo≤6*M.hi

instance (B : Box) (M : RatInterval) : Decidable (transverseMeanBoxAdmissible B M) := by
  unfold transverseMeanBoxAdmissible
  infer_instance

theorem transverseMeanBoxAdmissible_of_contains {B : Box} {M : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y)) :
    transverseMeanBoxAdmissible B M := by
  have H := entriesRange_contains hY offPositions
  rw [offSum_eq] at H
  have L := (mul_le_mul_of_nonneg_left hM.1 (by norm_num : (0:ℝ)≤6)).trans H.2
  have U := H.1.trans (mul_le_mul_of_nonneg_left hM.2 (by norm_num : (0:ℝ)≤6))
  exact ⟨by exact_mod_cast L,by exact_mod_cast U⟩


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false

def seamIntegratedP : RatInterval := ⟨(15/4:ℚ),(199/50:ℚ)⟩
def seamIntegratedK (i : Fin 2) : RatInterval := RatInterval.point (![(17111/12500:ℚ),(147/100:ℚ)] i)
def seamIntegratedKRange : RatInterval := ⟨(17111/12500:ℚ),(147/100:ℚ)⟩
def seamIntegratedMean : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedGrowth (i : Fin 104) := SeamIntegratedGrowthOn ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ))
  seamIntegratedP seamIntegratedMean seamIntegratedK (seedBox i)

end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398
end

section

open HlawkaSchatten.Threshold HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

set_option maxRecDepth 14000
set_option maxHeartbeats 30000000
set_option Elab.async false


local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)


theorem seed0_growth : SeedGrowth 0 := by
  intro p hp Y hY hM hBox j
  exact ((by decide +kernel : ¬transverseMeanBoxAdmissible (seedBox 0) seamIntegratedMean)
    (transverseMeanBoxAdmissible_of_contains hY hM)).elim

theorem seed1_growth : SeedGrowth 1 := by
  intro p hp Y hY hM hBox j
  exact ((by decide +kernel : ¬transverseMeanBoxAdmissible (seedBox 1) seamIntegratedMean)
    (transverseMeanBoxAdmissible_of_contains hY hM)).elim

private def seamIntegratedPath2Step0 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩],![⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩],![⟨(1/20:ℚ),(83/400:ℚ)⟩,⟨(1/20:ℚ),(83/400:ℚ)⟩,⟨(313/200:ℚ),(41/25:ℚ)⟩],![⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(41/50:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩],![⟨(1/20:ℚ),(83/400:ℚ)⟩,⟨(41/25:ℚ),(69/40:ℚ)⟩,⟨(1/20:ℚ),(83/400:ℚ)⟩],![⟨(313/200:ℚ),(41/25:ℚ)⟩,⟨(3/25:ℚ),(119/400:ℚ)⟩,⟨(1/20:ℚ),(83/400:ℚ)⟩],![⟨(173/200:ℚ),(411/400:ℚ)⟩,⟨(47/50:ℚ),(89/80:ℚ)⟩,⟨(173/200:ℚ),(411/400:ℚ)⟩]]
  powers := ![⟨![⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩,⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩],![⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩,⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩],⟨(6455497813827,6480442880657),(13969830018684,14011413788381)⟩⟩,⟨![⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩],![⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩],⟨(6455497813827,6480442880657),(13969830018684,14011413788381)⟩⟩,⟨![⟨(66359118,132171409),(19130752015,27467420675)⟩,⟨(66359118,132171409),(19130752015,27467420675)⟩,⟨(53632591462580,59452083720130),(63924071732776,71627289205021)⟩],![⟨(26543647945,52868563174),(444319977152,637942706880)⟩,⟨(26543647945,52868563174),(444319977152,637942706880)⟩,⟨(21897780507131,24273835078497),(23767129585356,26631205088126)⟩],⟨(183799821399975,188619192020849),(303887766534777,313253143310272)⟩⟩,⟨![⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩,⟨(4539198056317,4751185057787),(6870443008811,7021101011446)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩],![⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩,⟨(6750740714333,7066009901526),(8296634475077,8478566612059)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩],⟨(8549447790211,8561263105123),(18808294433611,18914224851658)⟩⟩,⟨![⟨(66359118,132171409),(19130752015,27467420675)⟩,⟨(63924071732776,71627289205021),(77260786129780,87583161042086)⟩,⟨(66359118,132171409),(19130752015,27467420675)⟩],![⟨(26543647945,52868563174),(444319977152,637942706880)⟩,⟨(23767129585356,26631205088126),(25964557405512,29433534481694)⟩,⟨(26543647945,52868563174),(444319977152,637942706880)⟩],⟨(249164734897420,256390652946680),(430527685053950,445172517197525)⟩⟩,⟨![⟨(53632591462580,59452083720130),(63924071732776,71627289205021)⟩,⟨(2163422584,3523138148),(80256116490,106065987022)⟩,⟨(66359118,132171409),(19130752015,27467420675)⟩],![⟨(21897780507131,24273835078497),(23767129585356,26631205088126)⟩,⟨(150237679536,244662371259),(906784735446,1198401096202)⟩,⟨(26543647945,52868563174),(444319977152,637942706880)⟩],⟨(183812278447399,188632089360062),(304465560515205,313854044384322)⟩⟩,⟨![⟨(5614668343219,5805109324597),(11070872892614,11140166596607)⟩,⟨(7817157412183,7929201436910),(14915062367139,15285303917477)⟩,⟨(5614668343219,5805109324597),(11070872892614,11140166596607)⟩],![⟨(7503983886156,7758507567372),(10486201613880,10551835801689)⟩,⟨(8846941389976,8973745401663),(12051054052479,12350201372536)⟩,⟨(7503983886156,7758507567372),(10486201613880,10551835801689)⟩],⟨(30550107813320,30854947010343),(99152571494720,101195623140023)⟩⟩]
  eps := ![![(781/10000:ℚ),(781/10000:ℚ),(1439/25000:ℚ)],![(781/10000:ℚ),(1439/25000:ℚ),(781/10000:ℚ)],![(2341/3125:ℚ),(6833/100000:ℚ),(6833/100000:ℚ)],![(3127/50000:ℚ),(781/10000:ℚ),(207/2500:ℚ)],![(6807/100000:ℚ),(2341/3125:ℚ),(6807/100000:ℚ)],![(73/1000:ℚ),(6833/100000:ℚ),(59947/100000:ℚ)],![(9803/100000:ℚ),(1983/20000:ℚ),(9803/100000:ℚ)]]

private def seamIntegratedPath2 : Fin 1 → TransverseBlockModel := ![seamIntegratedPath2Step0]

private theorem seamIntegratedPath2_valid : ∀ i,(seamIntegratedPath2 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox2 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(169/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩]]

theorem seamIntegratedPath2_geometry :
    ∀ (i : Fin 1) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath2 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox2 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell2KRange : TransverseTaylorCell 1 where
  path := seamIntegratedPath2
  rounded := ![![6691300492,3203211631,2486240411,1493292959,2178408307,269394545,1281304978],![3203211631,6542348312,1562873121,-617925705,1699229802,683453703,-498630356],![2486240411,1562873121,4696683151,-289976064,1893939785,2015146113,4127481863],![1493292959,-617925705,-289976064,7565424005,3456778972,4841377782,5634904646],![2178408307,1699229802,1893939785,3456778972,7363154837,1206709497,6859936687],![269394545,683453703,2015146113,4841377782,1206709497,7577515430,5690150563],![1281304978,-498630356,4127481863,5634904646,6859936687,5690150563,11697573085]]

theorem seamIntegratedCell2KRange_valid : seamIntegratedCell2KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath2_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell2K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox2 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell2KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell2KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath2 i).bounds r j).Contains _
    rw [seamIntegratedPath2_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell2K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox2 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell2KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell2KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath2 i).bounds r j).Contains _
    rw [seamIntegratedPath2_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed2_matches :
    ∀ a b,seamIntegratedSpatialBox2 a b=(transverseMeanContractBox (seedBox 2) seamIntegratedMean) a b := by
  decide +kernel

theorem seed2_growth : SeedGrowth 2 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox2 a b).Contains (Y a b) := by
    rw [seed2_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell2K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell2K1_growth hp hLeaf hM hBox

private def seamIntegratedPath3Step0 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-7/12:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩],![⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(-7/10:ℚ),(-7/12:ℚ)⟩,⟨(3/4:ℚ),(41/50:ℚ)⟩],![⟨(1/20:ℚ),(71/300:ℚ)⟩,⟨(1/20:ℚ),(71/300:ℚ)⟩,⟨(313/200:ℚ),(41/25:ℚ)⟩],![⟨(3/4:ℚ),(41/50:ℚ)⟩,⟨(41/50:ℚ),(91/100:ℚ)⟩,⟨(-161/240:ℚ),(-21/40:ℚ)⟩],![⟨(1/20:ℚ),(71/300:ℚ)⟩,⟨(41/25:ℚ),(69/40:ℚ)⟩,⟨(11/80:ℚ),(29/100:ℚ)⟩],![⟨(313/200:ℚ),(41/25:ℚ)⟩,⟨(29/200:ℚ),(119/400:ℚ)⟩,⟨(11/80:ℚ),(29/100:ℚ)⟩],![⟨(173/200:ℚ),(317/300:ℚ)⟩,⟨(24/25:ℚ),(89/80:ℚ)⟩,⟨(381/400:ℚ),(221/200:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2418188765938,2624929538545)⟩,⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩,⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩],![⟨(3439657909553,3893627400041),(4935079114160,5356999058254)⟩,⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩,⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩],⟨(6096183980252,6122829834176),(13969830018684,14011413788381)⟩⟩,⟨![⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩,⟨(1170439149777,1324914879182),(2418188765938,2624929538545)⟩,⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩],![⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩,⟨(3439657909553,3893627400041),(4935079114160,5356999058254)⟩,⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩],⟨(6096183980252,6122829834176),(13969830018684,14011413788381)⟩⟩,⟨![⟨(66359118,132171409),(32289820747,44979446049)⟩,⟨(66359118,132171409),(32289820747,44979446049)⟩,⟨(53632591462580,59452083720130),(63924071732776,71627289205021)⟩],![⟨(26543647945,52868563174),(576489559096,803045059365)⟩,⟨(26543647945,52868563174),(576489559096,803045059365)⟩,⟨(21897780507131,24273835078497),(23767129585356,26631205088126)⟩],⟨(183799821399975,188619192020849),(304145178069176,313520847974010)⟩⟩,⟨![⟨(3182319853913,3400006424912),(4539198056317,4751185057787)⟩,⟨(4539198056317,4751185057787),(6870443008811,7021101011446)⟩,⟨(769545012035,892477729600),(2041391229640,2237715544252)⟩],![⟨(5657457518069,6044455866509),(6750740714333,7066009901526)⟩,⟨(6750740714333,7066009901526),(8296634475077,8478566612059)⟩,⟨(2792000043667,3238014438454),(4536249945114,4972509368809)⟩],⟨(7512298690423,7531258757618),(17940154871916,18033617617358)⟩⟩,⟨![⟨(66359118,132171409),(32289820747,44979446049)⟩,⟨(63924071732776,71627289205021),(77260786129780,87583161042086)⟩,⟨(3719158940,5869959681),(72501005815,96381236156)⟩],![⟨(26543647945,52868563174),(576489559096,803045059365)⟩,⟨(23767129585356,26631205088126),(25964557405512,29433534481694)⟩,⟨(196715844835,310477206201),(862080925279,1146031345477)⟩],⟨(249189414508109,256416274071225),(431263876640480,445940524746945)⟩⟩,⟨![⟨(53632591462580,59452083720130),(63924071732776,71627289205021)⟩,⟨(4594567632,7163578238),(80256116490,106065987022)⟩,⟨(3719158940,5869959681),(72501005815,96381236156)⟩],![⟨(21897780507131,24273835078497),(23767129585356,26631205088126)⟩,⟨(218528781632,340717157515),(906784735446,1198401096202)⟩,⟨(196715844835,310477206201),(862080925279,1146031345477)⟩],⟨(183848420524031,188669508914968),(304972541924775,314381309307938)⟩⟩,⟨![⟨(5614668343219,5805109324597),(12296104010296,12452979404686)⟩,⟨(8500402835655,8580589466620),(14915062367139,15285303917477)⟩,⟨(8239154327595,8331893140000),(14541477732031,14879278289421)⟩],![⟨(7503983886156,7758507567372),(11012641790908,11153142596919)⟩,⟨(9223527382438,9310535445551),(12051054052479,12350201372536)⟩,⟨(9081397154989,9183616139321),(11909238330117,12185891598797)⟩],⟨(40323357671004,40826340608820),(123391971330345,126179588136538)⟩⟩]
  eps := ![![(589/6250:ℚ),(589/6250:ℚ),(1439/25000:ℚ)],![(589/6250:ℚ),(1439/25000:ℚ),(589/6250:ℚ)],![(79751/100000:ℚ),(3827/50000:ℚ),(3827/50000:ℚ)],![(3127/50000:ℚ),(11301/100000:ℚ),(5787/50000:ℚ)],![(759/10000:ℚ),(57607/100000:ℚ),(657/10000:ℚ)],![(3287/50000:ℚ),(6583/100000:ℚ),(42933/100000:ℚ)],![(9947/100000:ℚ),(1997/20000:ℚ),(8527/100000:ℚ)]]

private def seamIntegratedPath3 : Fin 1 → TransverseBlockModel := ![seamIntegratedPath3Step0]

private theorem seamIntegratedPath3_valid : ∀ i,(seamIntegratedPath3 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox3 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(169/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath3_geometry :
    ∀ (i : Fin 1) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath3 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox3 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell3KRange : TransverseTaylorCell 1 where
  path := seamIntegratedPath3
  rounded := ![![5047020360,2184897015,1932693457,1058337765,1538239295,25918622,952681807],![2184897015,5117222634,1063503717,-882289121,1140872335,288546396,-594389330],![1932693457,1063503717,4144123453,-553839609,1613018369,1750803101,3955536003],![1058337765,-882289121,-553839609,6892676915,3104398379,4665280298,5368896692],![1538239295,1140872335,1613018369,3104398379,6622390242,963627262,6494048348],![25918622,288546396,1750803101,4665280298,963627262,6974753344,5533248430],![952681807,-594389330,3955536003,5368896692,6494048348,5533248430,11135426626]]

theorem seamIntegratedCell3KRange_valid : seamIntegratedCell3KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath3_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell3K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox3 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell3KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell3KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath3 i).bounds r j).Contains _
    rw [seamIntegratedPath3_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell3K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox3 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell3KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell3KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath3 i).bounds r j).Contains _
    rw [seamIntegratedPath3_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed3_matches :
    ∀ a b,seamIntegratedSpatialBox3 a b=(transverseMeanContractBox (seedBox 3) seamIntegratedMean) a b := by
  decide +kernel

theorem seed3_growth : SeedGrowth 3 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox3 a b).Contains (Y a b) := by
    rw [seed3_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell3K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell3K1_growth hp hLeaf hM hBox

private def seamIntegratedPath4Step0 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(7/100:ℚ),(83/400:ℚ)⟩,⟨(7/100:ℚ),(83/400:ℚ)⟩,⟨(311/200:ℚ),(41/25:ℚ)⟩],![⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩],![⟨(47/400:ℚ),(101/400:ℚ)⟩,⟨(641/400:ℚ),(673/400:ℚ)⟩,⟨(7/100:ℚ),(83/400:ℚ)⟩],![⟨(641/400:ℚ),(673/400:ℚ)⟩,⟨(47/400:ℚ),(101/400:ℚ)⟩,⟨(7/100:ℚ),(83/400:ℚ)⟩],![⟨(361/400:ℚ),(107/100:ℚ)⟩,⟨(361/400:ℚ),(107/100:ℚ)⟩,⟨(171/200:ℚ),(411/400:ℚ)⟩]]
  powers := ![⟨![⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩,⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩],![⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩,⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩],⟨(7508711320704,7527694018965),(13969830018684,14011413788381)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩],![⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩],⟨(7508711320704,7527694018965),(13969830018684,14011413788381)⟩⟩,⟨![⟨(253215448,466785817),(19130752015,27467420675)⟩,⟨(253215448,466785817),(19130752015,27467420675)⟩,⟨(52358714476690,57954473612514),(63924071732776,71627289205021)⟩],![⟨(51676622272,95262411250),(444319977152,637942706880)⟩,⟨(51676622272,95262411250),(444319977152,637942706880)⟩,⟨(21653504193169,23967690000110),(23767129585356,26631205088126)⟩],⟨(176301025273552,180856782264567),(303887766534777,313253143310272)⟩⟩,⟨![⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩],![⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩],⟨(10685679084913,10691981424898),(18442825353809,18543462103220)⟩⟩,⟨![⟨(1989530992,3255682162),(41783065735,57342970177)⟩,⟨(58612823563925,65327523072805),(70360922259416,79305113337615)⟩,⟨(253215448,466785817),(19130752015,27467420675)⟩],![⟨(144103648236,235812198116),(655356388370,899409393989)⟩,⟨(22824252691723,25439004703671),(24855435535164,28015026933623)⟩,⟨(51676622272,95262411250),(444319977152,637942706880)⟩],⟨(214395690634320,220318705076437),(362738233331511,374506245547694)⟩⟩,⟨![⟨(58612823563925,65327523072805),(70360922259416,79305113337615)⟩,⟨(1989530992,3255682162),(41783065735,57342970177)⟩,⟨(253215448,466785817),(19130752015,27467420675)⟩],![⟨(22824252691723,25439004703671),(24855435535164,28015026933623)⟩,⟨(144103648236,235812198116),(655356388370,899409393989)⟩,⟨(51676622272,95262411250),(444319977152,637942706880)⟩],⟨(214395690634320,220318705076437),(362738233331511,374506245547694)⟩⟩,⟨![⟨(6647829893922,6806550008337),(12888107987665,13090234758141)⟩,⟨(6647829893922,6806550008337),(12888107987665,13090234758141)⟩,⟨(5360744844816,5557416296166),(11070872892614,11140166596607)⟩],![⟨(8161791139015,8356657801382),(11256972650594,11433517999948)⟩,⟨(8161791139015,8356657801382),(11256972650594,11433517999948)⟩,⟨(7333189487112,7602224679273),(10486201613880,10551835801689)⟩],⟨(29473731141722,29758338576900),(98034363086316,100044285442172)⟩⟩]
  eps := ![![(427/6250:ℚ),(427/6250:ℚ),(203/5000:ℚ)],![(427/6250:ℚ),(203/5000:ℚ),(427/6250:ℚ)],![(30343/50000:ℚ),(6571/100000:ℚ),(6571/100000:ℚ)],![(729/20000:ℚ),(651/10000:ℚ),(651/10000:ℚ)],![(49/800:ℚ),(25641/50000:ℚ),(3123/50000:ℚ)],![(49/800:ℚ),(3123/50000:ℚ),(25641/50000:ℚ)],![(1961/20000:ℚ),(10183/100000:ℚ),(10183/100000:ℚ)]]

private def seamIntegratedPath4Step1 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(1/50:ℚ),(41/200:ℚ)⟩,⟨(1/50:ℚ),(41/200:ℚ)⟩,⟨(147/100:ℚ),(327/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩],![⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(1/50:ℚ),(41/200:ℚ)⟩],![⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(1/50:ℚ),(41/200:ℚ)⟩],![⟨(173/200:ℚ),(89/80:ℚ)⟩,⟨(173/200:ℚ),(89/80:ℚ)⟩,⟨(77/100:ℚ),(409/400:ℚ)⟩]]
  powers := ![⟨![⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩,⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩],![⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩,⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩],⟨(5135819617637,5166065925721),(13754525435775,13793563428296)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩],![⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩],⟨(5135819617637,5166065925721),(13754525435775,13793563428296)⟩⟩,⟨![⟨(1730211,4254638),(18229735481,26246837291)⟩,⟨(1730211,4254638),(18229735481,26246837291)⟩,⟨(42407239727786,46336475010267),(63196290783980,70762093466442)⟩],![⟨(4325530626,10636591795),(433783116785,624552939664)⟩,⟨(4325530626,10636591795),(433783116785,624552939664)⟩,⟨(19624804353642,21443137123545),(23640468267347,26470683712162)⟩],⟨(122338383380360,125092660715992),(297540481167185,306652690713857)⟩⟩,⟨![⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩],![⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩],⟨(10492711389315,10497199038200),(24241463203746,24433056061897)⟩⟩,⟨![⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(53632591462580,59452083720130),(77260786129780,87583161042086)⟩,⟨(1730211,4254638),(18229735481,26246837291)⟩],![⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(21897780507131,24273835078497),(25964557405512,29433534481694)⟩,⟨(4325530626,10636591795),(433783116785,624552939664)⟩],⟨(183809892053949,188629618619423),(431186780345335,445860096037490)⟩⟩,⟨![⟨(53632591462580,59452083720130),(77260786129780,87583161042086)⟩,⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(1730211,4254638),(18229735481,26246837291)⟩],![⟨(21897780507131,24273835078497),(25964557405512,29433534481694)⟩,⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(4325530626,10636591795),(433783116785,624552939664)⟩],⟨(183809892053949,188629618619423),(431186780345335,445860096037490)⟩⟩,⟨![⟨(5614668343219,5805109324597),(14915062367139,15285303917477)⟩,⟨(5614668343219,5805109324597),(14915062367139,15285303917477)⟩,⟨(3533727743498,3752668652266),(10870197568028,10925969916188)⟩],![⟨(7503983886156,7758507567372),(12051054052479,12350201372536)⟩,⟨(7503983886156,7758507567372),(12051054052479,12350201372536)⟩,⟨(5960073778882,6329345002977),(10397066079737,10450410904945)⟩],⟨(19644423712444,19762704100923),(117820615775123,120432886507861)⟩⟩]
  eps := ![![(919/10000:ℚ),(919/10000:ℚ),(8187/100000:ℚ)],![(919/10000:ℚ),(8187/100000:ℚ),(919/10000:ℚ)],![(9/10:ℚ),(2147/20000:ℚ),(2147/20000:ℚ)],![(711/10000:ℚ),(4257/50000:ℚ),(4257/50000:ℚ)],![(9759/100000:ℚ),(17281/25000:ℚ),(4997/50000:ℚ)],![(9759/100000:ℚ),(4997/50000:ℚ),(17281/25000:ℚ)],![(3613/25000:ℚ),(3827/25000:ℚ),(3827/25000:ℚ)]]

private def seamIntegratedPath4 : Fin 2 → TransverseBlockModel := ![seamIntegratedPath4Step0,seamIntegratedPath4Step1]

private theorem seamIntegratedPath4_valid : ∀ i,(seamIntegratedPath4 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox4 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩]]

theorem seamIntegratedPath4_geometry :
    ∀ (i : Fin 2) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath4 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox4 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell4KRange : TransverseTaylorCell 2 where
  path := seamIntegratedPath4
  rounded := ![![26026515267,12900781193,9845140370,6793613211,7927172543,1568207277,2651320911],![12900781193,26026515267,5275851631,-1083113634,7193819458,4142292299,-2651320912],![9845140370,5275851631,22508594127,1317555446,10782642483,11192510465,21600078485],![6793613211,-1083113634,1317555446,31961788074,15901571537,20419256623,26309139557],![7927172543,7193819458,10782642483,15901571537,32163204761,6263105008,31254689119],![1568207277,4142292299,11192510465,20419256623,6263105008,32198276564,26545628047],![2651320911,-2651320912,21600078485,26309139557,31254689119,26545628047,52854767605]]

theorem seamIntegratedCell4KRange_valid : seamIntegratedCell4KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath4_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell4K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox4 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell4KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell4KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath4 i).bounds r j).Contains _
    rw [seamIntegratedPath4_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell4K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox4 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell4KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell4KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath4 i).bounds r j).Contains _
    rw [seamIntegratedPath4_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed4_matches :
    ∀ a b,seamIntegratedSpatialBox4 a b=(transverseMeanContractBox (seedBox 4) seamIntegratedMean) a b := by
  decide +kernel

theorem seed4_growth : SeedGrowth 4 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox4 a b).Contains (Y a b) := by
    rw [seed4_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell4K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell4K1_growth hp hLeaf hM hBox

private def seamIntegratedPath5Step0 : TransverseBlockModel where
  bounds := ![![⟨(-49/72:ℚ),(-7/12:ℚ)⟩,⟨(59/75:ℚ),(41/50:ℚ)⟩,⟨(59/75:ℚ),(41/50:ℚ)⟩],![⟨(59/75:ℚ),(41/50:ℚ)⟩,⟨(-49/72:ℚ),(-7/12:ℚ)⟩,⟨(59/75:ℚ),(41/50:ℚ)⟩],![⟨(191/1800:ℚ),(71/300:ℚ)⟩,⟨(191/1800:ℚ),(71/300:ℚ)⟩,⟨(19/12:ℚ),(41/25:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-161/240:ℚ),(-203/360:ℚ)⟩],![⟨(31/225:ℚ),(37/144:ℚ)⟩,⟨(323/200:ℚ),(1001/600:ℚ)⟩,⟨(487/3600:ℚ),(229/900:ℚ)⟩],![⟨(323/200:ℚ),(1001/600:ℚ)⟩,⟨(31/225:ℚ),(37/144:ℚ)⟩,⟨(487/3600:ℚ),(229/900:ℚ)⟩],![⟨(841/900:ℚ),(3871/3600:ℚ)⟩,⟨(841/900:ℚ),(3871/3600:ℚ)⟩,⟨(671/720:ℚ),(1931/1800:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2161708163909,2361774550359)⟩,⟨(3848107341690,4066448775659),(4539198056317,4751185057787)⟩,⟨(3848107341690,4066448775659),(4539198056317,4751185057787)⟩],![⟨(3439657909553,3893627400041),(4667344907000,5099308316974)⟩,⟨(6218214247920,6571035438977),(6750740714333,7066009901526)⟩,⟨(6218214247920,6571035438977),(6750740714333,7066009901526)⟩],⟨(8102988018877,8118022283293),(13448581679095,13484054432634)⟩⟩,⟨![⟨(3848107341690,4066448775659),(4539198056317,4751185057787)⟩,⟨(1170439149777,1324914879182),(2161708163909,2361774550359)⟩,⟨(3848107341690,4066448775659),(4539198056317,4751185057787)⟩],![⟨(6218214247920,6571035438977),(6750740714333,7066009901526)⟩,⟨(3439657909553,3893627400041),(4667344907000,5099308316974)⟩,⟨(6218214247920,6571035438977),(6750740714333,7066009901526)⟩],⟨(8102988018877,8118022283293),(13448581679095,13484054432634)⟩⟩,⟨![⟨(1325953307,2221279627),(32289820747,44979446049)⟩,⟨(1325953307,2221279627),(32289820747,44979446049)⟩,⟨(56026866138457,62272739631150),(63924071732776,71627289205021)⟩],![⟨(117762361774,197279295682),(576489559096,803045059365)⟩,⟨(117762361774,197279295682),(576489559096,803045059365)⟩,⟨(22348666825312,24840095586942),(23767129585356,26631205088126)⟩],⟨(198269511726026,203605417578799),(304145178069176,313520847974010)⟩⟩,⟨![⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(4502589581675,4715072842965),(5237057284166,5436519766726)⟩,⟨(1022704761270,1166744505339),(2041391229640,2237715544252)⟩],![⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(6723600156807,7040895895849),(7248522192617,7524594832838)⟩,⟨(3216349269838,3669346208155),(4536249945114,4972509368809)⟩],⟨(10048381539056,10048812728425),(15991456497152,16058342229520)⟩⟩,⟨![⟨(3749152613,5914552744),(44787842595,61220534911)⟩,⟨(60345789707233,67379325029665),(68164868559429,76680626380847)⟩,⟨(3485630221,5522035913),(43078446381,59016526973)⟩],![⟨(197503487119,311575684300),(678393501889,927296575525)⟩,⟨(23136726972263,25833402037657),(24490347496054,27549898150906)⟩,⟨(190470793770,301749323966),(665386654901,911565127417)⟩],⟨(225533815626846,231868920667132),(342479497769600,353409655504712)⟩⟩,⟨![⟨(60345789707233,67379325029665),(68164868559429,76680626380847)⟩,⟨(3749152613,5914552744),(44787842595,61220534911)⟩,⟨(3485630221,5522035913),(43078446381,59016526973)⟩],![⟨(23136726972263,25833402037657),(24490347496054,27549898150906)⟩,⟨(197503487119,311575684300),(678393501889,927296575525)⟩,⟨(190470793770,301749323966),(665386654901,911565127417)⟩],⟨(225533815626846,231868920667132),(342479497769600,353409655504712)⟩⟩,⟨![⟨(7634891606559,7754888784777),(13128119297390,13349108679079)⟩,⟨(7634891606559,7754888784777),(13128119297390,13349108679079)⟩,⟨(7553918493163,7677372080613),(13014024875792,13226010992766)⟩],![⟨(8743713179504,8881137646380),(11354321140838,11545451671539)⟩,⟨(8743713179504,8881137646380),(11354321140838,11545451671539)⟩,⟨(8697456133172,8839598540759),(11308163917603,11492363178161)⟩],⟨(41802527699453,42337519621627),(110190288530898,112566355871080)⟩⟩]
  eps := ![![(3319/50000:ℚ),(3319/50000:ℚ),(1339/50000:ℚ)],![(3319/50000:ℚ),(1339/50000:ℚ),(3319/50000:ℚ)],![(46647/100000:ℚ),(5423/100000:ℚ),(5423/100000:ℚ)],![(49/2000:ℚ),(873/12500:ℚ),(873/12500:ℚ)],![(4887/100000:ℚ),(3721/10000:ℚ),(4889/100000:ℚ)],![(4887/100000:ℚ),(4889/100000:ℚ),(3721/10000:ℚ)],![(2023/25000:ℚ),(4051/50000:ℚ),(4051/50000:ℚ)]]

private def seamIntegratedPath5Step1 : TransverseBlockModel where
  bounds := ![![⟨(-497/720:ℚ),(-427/720:ℚ)⟩,⟨(113/150:ℚ),(491/600:ℚ)⟩,⟨(113/150:ℚ),(491/600:ℚ)⟩],![⟨(113/150:ℚ),(491/600:ℚ)⟩,⟨(-497/720:ℚ),(-427/720:ℚ)⟩,⟨(113/150:ℚ),(491/600:ℚ)⟩],![⟨(227/3600:ℚ),(811/3600:ℚ)⟩,⟨(227/3600:ℚ),(811/3600:ℚ)⟩,⟨(229/150:ℚ),(491/300:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-469/720:ℚ),(-49/90:ℚ)⟩],![⟨(91/720:ℚ),(499/1800:ℚ)⟩,⟨(159/100:ℚ),(509/300:ℚ)⟩,⟨(437/3600:ℚ),(49/180:ℚ)⟩],![⟨(159/100:ℚ),(509/300:ℚ)⟩,⟨(91/720:ℚ),(499/1800:ℚ)⟩,⟨(437/3600:ℚ),(49/180:ℚ)⟩],![⟨(3239/3600:ℚ),(1969/1800:ℚ)⟩,⟨(3239/3600:ℚ),(1969/1800:ℚ)⟩,⟨(3221/3600:ℚ),(49/45:ℚ)⟩]]
  powers := ![⟨![⟨(1250027613465,1409638230794),(2287257663399,2490804238854)⟩,⟨(3238985427048,3457020394166),(4502589581675,4715072842965)⟩,⟨(3238985427048,3457020394166),(4502589581675,4715072842965)⟩],![⟨(3554093505811,4007900327667),(4800288138110,5227473158556)⟩,⟨(5707351563050,6091546626104),(6723600156807,7040895895849)⟩,⟨(5707351563050,6091546626104),(6723600156807,7040895895849)⟩],⟨(6371738107976,6397095693009),(13560389487649,13597157981493)⟩⟩,⟨![⟨(3238985427048,3457020394166),(4502589581675,4715072842965)⟩,⟨(1250027613465,1409638230794),(2287257663399,2490804238854)⟩,⟨(3238985427048,3457020394166),(4502589581675,4715072842965)⟩],![⟨(5707351563050,6091546626104),(6723600156807,7040895895849)⟩,⟨(3554093505811,4007900327667),(4800288138110,5227473158556)⟩,⟨(5707351563050,6091546626104),(6723600156807,7040895895849)⟩],⟨(6371738107976,6397095693009),(13560389487649,13597157981493)⟩⟩,⟨![⟨(167070185,315473285),(26534997233,37384693587)⟩,⟨(167070185,315473285),(26534997233,37384693587)⟩,⟨(48869831016599,53864422585953),(63438205620925,71049617605770)⟩],![⟨(42019632105,79344325713),(522856293415,736643088598)⟩,⟨(42019632105,79344325713),(522856293415,736643088598)⟩,⟨(20967777080403,23110724589233),(23682656475969,26524137466327)⟩],⟨(156438123663307,160310153092232),(299800345924295,309002550086928)⟩⟩,⟨![⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(4466202619925,4679162320565),(6012305432351,6191701636658)⟩,⟨(889396079946,1022882832497),(1815869266199,2004016525869)⟩],![⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(6696513715839,7015820222420),(7763824163676,7995482485353)⟩,⟨(3000461577497,3450791729788),(4279606964862,4723028932448)⟩],⟨(9690458220103,9693143694652),(18786118346520,18891725715041)⟩⟩,⟨![⟨(2659508639,4279651054),(60597624727,81396391495)⟩,⟨(56916635025662,63322864825299),(72608418695261,81996285686601)⟩,⟨(2264812044,3678502122),(56363224158,76026221390)⟩],![⟨(166488259778,267911013815),(788496046683,1059129515300)⟩,⟨(22513601133523,25047610784898),(25222836420167,28484009679576)⟩,⟨(153700150828,249639404748),(760586615061,1025926519365)⟩],⟨(203772903734496,209307861449096),(384905187412873,397601964255178)⟩⟩,⟨![⟨(56916635025662,63322864825299),(72608418695261,81996285686601)⟩,⟨(2659508639,4279651054),(60597624727,81396391495)⟩,⟨(2264812044,3678502122),(56363224158,76026221390)⟩],![⟨(22513601133523,25047610784898),(25222836420167,28484009679576)⟩,⟨(166488259778,267911013815),(788496046683,1059129515300)⟩,⟨(153700150828,249639404748),(760586615061,1025926519365)⟩],⟨(203772903734496,209307861449096),(384905187412873,397601964255178)⟩⟩,⟨![⟨(6566767196089,6728320600541),(14000693279097,14292670441402)⟩,⟨(6566767196089,6728320600541),(14000693279097,14292670441402)⟩,⟨(6422722107006,6589171938171),(13762216113123,14034424020678)⟩],![⟨(8112126708034,8311698528976),(11700464932269,11944472031094)⟩,⟨(8112126708034,8311698528976),(11700464932269,11944472031094)⟩,⟨(8023108836733,8231033932828),(11607033581455,11836613345220)⟩],⟨(31981236895066,32313506020637),(123403028924953,126190996073648)⟩⟩]
  eps := ![![(4081/50000:ℚ),(4081/50000:ℚ),(5339/100000:ℚ)],![(4081/50000:ℚ),(5339/100000:ℚ),(4081/50000:ℚ)],![(68907/100000:ℚ),(203/2500:ℚ),(203/2500:ℚ)],![(4819/100000:ℚ),(8467/100000:ℚ),(8467/100000:ℚ)],![(7327/100000:ℚ),(23171/50000:ℚ),(3667/50000:ℚ)],![(7327/100000:ℚ),(3667/50000:ℚ),(23171/50000:ℚ)],![(5623/50000:ℚ),(5637/50000:ℚ),(5637/50000:ℚ)]]

private def seamIntegratedPath5Step2 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-217/360:ℚ)⟩,⟨(18/25:ℚ),(49/60:ℚ)⟩,⟨(18/25:ℚ),(49/60:ℚ)⟩],![⟨(18/25:ℚ),(49/60:ℚ)⟩,⟨(-7/10:ℚ),(-217/360:ℚ)⟩,⟨(18/25:ℚ),(49/60:ℚ)⟩],![⟨(1/50:ℚ),(77/360:ℚ)⟩,⟨(1/50:ℚ),(77/360:ℚ)⟩,⟨(147/100:ℚ),(49/30:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-91/144:ℚ),(-21/40:ℚ)⟩],![⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(43/400:ℚ),(29/100:ℚ)⟩],![⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(43/400:ℚ),(29/100:ℚ)⟩],![⟨(173/200:ℚ),(89/80:ℚ)⟩,⟨(173/200:ℚ),(89/80:ℚ)⟩,⟨(343/400:ℚ),(221/200:ℚ)⟩]]
  powers := ![⟨![⟨(1333600616734,1498268414321),(2418188765938,2624929538545)⟩,⟨(2705100071017,2917405931604),(4466202619925,4679162320565)⟩,⟨(2705100071017,2917405931604),(4466202619925,4679162320565)⟩],![⟨(3670382465732,4123586962898),(4935079114160,5356999058254)⟩,⟨(5218171433290,5627712059419),(6696513715839,7015820222420)⟩,⟨(5218171433290,5627712059419),(6696513715839,7015820222420)⟩],⟨(5021092507624,5051668770112),(13683470817677,13721675285594)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4466202619925,4679162320565)⟩,⟨(1333600616734,1498268414321),(2418188765938,2624929538545)⟩,⟨(2705100071017,2917405931604),(4466202619925,4679162320565)⟩],![⟨(5218171433290,5627712059419),(6696513715839,7015820222420)⟩,⟨(3670382465732,4123586962898),(4935079114160,5356999058254)⟩,⟨(5218171433290,5627712059419),(6696513715839,7015820222420)⟩],⟨(5021092507624,5051668770112),(13683470817677,13721675285594)⟩⟩,⟨![⟨(1730211,4254638),(21584854878,30775551307)⟩,⟨(1730211,4254638),(21584854878,30775551307)⟩,⟨(42407239727786,46336475010267),(62955053148026,70475441418642)⟩],![⟨(4325530626,10636591795),(471816021656,672712337534)⟩,⟨(4325530626,10636591795),(471816021656,672712337534)⟩,⟨(19624804353642,21443137123545),(23598312300384,26417283330604)⟩],⟨(122338383380360,125092660715992),(295521689187722,304553638510726)⟩⟩,⟨![⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(769545012035,892477729600),(1609540921834,1788734468592)⟩],![⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(2792000043667,3238014438454),(4030363549712,4479072327098)⟩],⟨(9361305351116,9366751585045),(22172336013050,22329856143238)⟩⟩,⟨![⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(53632591462580,59452083720130),(77260786129780,87583161042086)⟩,⟨(1396386647,2332285656),(72501005815,96381236156)⟩],![⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(21897780507131,24273835078497),(25964557405512,29433534481694)⟩,⟨(120833890634,201820283753),(862080925279,1146031345477)⟩],⟨(183818176791600,188638196182741),(431784544250937,446483701067179)⟩⟩,⟨![⟨(53632591462580,59452083720130),(77260786129780,87583161042086)⟩,⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(1396386647,2332285656),(72501005815,96381236156)⟩],![⟨(21897780507131,24273835078497),(25964557405512,29433534481694)⟩,⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(120833890634,201820283753),(862080925279,1146031345477)⟩],⟨(183818176791600,188638196182741),(431784544250937,446483701067179)⟩⟩,⟨![⟨(5614668343219,5805109324597),(14915062367139,15285303917477)⟩,⟨(5614668343219,5805109324597),(14915062367139,15285303917477)⟩,⟨(5423402441475,5618598290033),(14541477732031,14879278289421)⟩],![⟨(7503983886156,7758507567372),(12051054052479,12350201372536)⟩,⟨(7503983886156,7758507567372),(12051054052479,12350201372536)⟩,⟨(7375705621264,7641167595178),(11909238330117,12185891598797)⟩],⟨(24205190765749,24396172156718),(137950576263170,141207041098667)⟩⟩]
  eps := ![![(9699/100000:ℚ),(9699/100000:ℚ),(8121/100000:ℚ)],![(9699/100000:ℚ),(8121/100000:ℚ),(9699/100000:ℚ)],![(9/10:ℚ),(2189/20000:ℚ),(2189/20000:ℚ)],![(711/10000:ℚ),(311/3125:ℚ),(311/3125:ℚ)],![(9759/100000:ℚ),(3449/6250:ℚ),(9773/100000:ℚ)],![(9759/100000:ℚ),(9773/100000:ℚ),(3449/6250:ℚ)],![(3613/25000:ℚ),(14507/100000:ℚ),(14507/100000:ℚ)]]

private def seamIntegratedPath5 : Fin 3 → TransverseBlockModel := ![seamIntegratedPath5Step0,seamIntegratedPath5Step1,seamIntegratedPath5Step2]

private theorem seamIntegratedPath5_valid : ∀ i,(seamIntegratedPath5 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox5 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath5_geometry :
    ∀ (i : Fin 3) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath5 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox5 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell5KRange : TransverseTaylorCell 3 where
  path := seamIntegratedPath5
  rounded := ![![56915165584,26443756478,20065627354,12501554167,17005522195,1267993982,7293826350],![26443756478,56915165584,9711695844,-6025832368,12771801004,5207727817,-7293826351],![20065627354,9711695844,53775319252,2118144557,25909459022,26934241290,53379752727],![12501554167,-6025832368,2118144557,76941023712,38271966855,51018862418,64717478292],![17005522195,12771801004,25909459022,38271966855,77625664592,14630764332,77230098067],![1267993982,5207727817,26934241290,51018862418,14630764332,78115917921,65892372502],![7293826350,-7293826351,53379752727,64717478292,77230098067,65892372502,130609850794]]

theorem seamIntegratedCell5KRange_valid : seamIntegratedCell5KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath5_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell5K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox5 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell5KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell5KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath5 i).bounds r j).Contains _
    rw [seamIntegratedPath5_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((3:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((3:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell5K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox5 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell5KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell5KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath5 i).bounds r j).Contains _
    rw [seamIntegratedPath5_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((3:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((3:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed5_matches :
    ∀ a b,seamIntegratedSpatialBox5 a b=(transverseMeanContractBox (seedBox 5) seamIntegratedMean) a b := by
  decide +kernel

theorem seed5_growth : SeedGrowth 5 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox5 a b).Contains (Y a b) := by
    rw [seed5_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell5K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell5K1_growth hp hLeaf hM hBox

private def seamIntegratedPath6Step0 : TransverseBlockModel where
  bounds := ![![⟨(-329/480:ℚ),(-7/12:ℚ)⟩,⟨(157/200:ℚ),(41/50:ℚ)⟩,⟨(157/200:ℚ),(41/50:ℚ)⟩],![⟨(157/200:ℚ),(41/50:ℚ)⟩,⟨(-329/480:ℚ),(-7/12:ℚ)⟩,⟨(41/50:ℚ),(173/200:ℚ)⟩],![⟨(239/2400:ℚ),(71/300:ℚ)⟩,⟨(239/2400:ℚ),(71/300:ℚ)⟩,⟨(41/25:ℚ),(673/400:ℚ)⟩],![⟨(157/200:ℚ),(41/50:ℚ)⟩,⟨(157/200:ℚ),(41/50:ℚ)⟩,⟨(-161/240:ℚ),(-133/240:ℚ)⟩],![⟨(239/2400:ℚ),(71/300:ℚ)⟩,⟨(641/400:ℚ),(41/25:ℚ)⟩,⟨(43/300:ℚ),(79/300:ℚ)⟩],![⟨(641/400:ℚ),(41/25:ℚ)⟩,⟨(239/2400:ℚ),(71/300:ℚ)⟩,⟨(179/1200:ℚ),(373/1200:ℚ)⟩],![⟨(2201/2400:ℚ),(317/300:ℚ)⟩,⟨(2201/2400:ℚ),(317/300:ℚ)⟩,⟨(1163/1200:ℚ),(677/600:ℚ)⟩]]
  powers := ![⟨![⟨(1170439149777,1324914879182),(2223819576693,2425660282407)⟩,⟨(3815761606024,4034235184874),(4539198056317,4751185057787)⟩,⟨(3815761606024,4034235184874),(4539198056317,4751185057787)⟩],![⟨(3439657909553,3893627400041),(4733585521847,5163220305304)⟩,⟨(6192156446144,6546691849362),(6750740714333,7066009901526)⟩,⟨(6192156446144,6546691849362),(6750740714333,7066009901526)⟩],⟨(7999885318015,8015632774810),(13574353178927,13611284081750)⟩⟩,⟨![⟨(3815761606024,4034235184874),(4539198056317,4751185057787)⟩,⟨(1170439149777,1324914879182),(2223819576693,2425660282407)⟩,⟨(4539198056317,4751185057787),(5614668343219,5805109324597)⟩],![⟨(6192156446144,6546691849362),(6750740714333,7066009901526)⟩,⟨(3439657909553,3893627400041),(4733585521847,5163220305304)⟩,⟨(6750740714333,7066009901526),(7503983886156,7758507567372)⟩],⟨(9184850092329,9191734914765),(15720130710926,15783480107700)⟩⟩,⟨![⟨(1029871176,1750652598),(32289820747,44979446049)⟩,⟨(1029871176,1750652598),(32289820747,44979446049)⟩,⟨(63924071732776,71627289205021),(70360922259416,79305113337615)⟩],![⟨(103850737558,176533305674),(576489559096,803045059365)⟩,⟨(103850737558,176533305674),(576489559096,803045059365)⟩,⟨(23767129585356,26631205088126),(24855435535164,28015026933623)⟩],⟨(249177754426692,256404169161170),(362779009009098,374548718379076)⟩⟩,⟨![⟨(3815761606024,4034235184874),(4539198056317,4751185057787)⟩,⟨(3815761606024,4034235184874),(4539198056317,4751185057787)⟩,⟨(954308493282,1093078865091),(2041391229640,2237715544252)⟩],![⟨(6192156446144,6546691849362),(6750740714333,7066009901526)⟩,⟨(6192156446144,6546691849362),(6750740714333,7066009901526)⟩,⟨(3107477483922,3559350027088),(4536249945114,4972509368809)⟩],⟨(7659533817881,7677552186436),(13205763861914,13238451485900)⟩⟩,⟨![⟨(1029871176,1750652598),(32289820747,44979446049)⟩,⟨(58612823563925,65327523072805),(63924071732776,71627289205021)⟩,⟨(4387951910,6859650728),(49387066374,67126945711)⟩],![⟨(103850737558,176533305674),(576489559096,803045059365)⟩,⟨(22824252691723,25439004703671),(23767129585356,26631205088126)⟩,⟨(213583381314,333893220846),(712199322838,968021969852)⟩],⟨(214415821002557,220339575501666),(304308000143696,313690181864035)⟩⟩,⟨![⟨(58612823563925,65327523072805),(63924071732776,71627289205021)⟩,⟨(1029871176,1750652598),(32289820747,44979446049)⟩,⟨(5142966600,7966529957),(95556402549,125019698326)⟩],![⟨(22824252691723,25439004703671),(23767129585356,26631205088126)⟩,⟨(103850737558,176533305674),(576489559096,803045059365)⟩,⟨(231137352341,358035115505),(989018965651,1293967221694)⟩],⟨(214420608004280,220344538491513),(304733785207070,314132999344834)⟩⟩,⟨![⟨(7085769609601,7228247308287),(12296104010296,12452979404686)⟩,⟨(7085769609601,7228247308287),(12296104010296,12452979404686)⟩,⟨(8828072789233,8891893604984),(15726798363001,16169661368749)⟩],![⟨(8424990613144,8594396808962),(11012641790908,11153142596919)⟩,⟨(8424990613144,8594396808962),(11012641790908,11153142596919)⟩,⟨(9398725548564,9466671786191),(12352802049795,12700654099457)⟩],⟨(42362561946349,42909797925635),(115756616514597,118304534759507)⟩⟩]
  eps := ![![(3481/50000:ℚ),(3481/50000:ℚ),(563/20000:ℚ)],![(3481/50000:ℚ),(3139/100000:ℚ),(289/4000:ℚ)],![(49931/100000:ℚ),(1007/20000:ℚ),(1007/20000:ℚ)],![(563/20000:ℚ),(7841/100000:ℚ),(7841/100000:ℚ)],![(1001/20000:ℚ),(42287/100000:ℚ),(1123/25000:ℚ)],![(1001/20000:ℚ),(2817/50000:ℚ),(45677/100000:ℚ)],![(4083/50000:ℚ),(1059/12500:ℚ),(1059/12500:ℚ)]]

private def seamIntegratedPath6Step1 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-287/480:ℚ)⟩,⟨(3/4:ℚ),(327/400:ℚ)⟩,⟨(3/4:ℚ),(327/400:ℚ)⟩],![⟨(3/4:ℚ),(327/400:ℚ)⟩,⟨(-7/10:ℚ),(-287/480:ℚ)⟩,⟨(333/400:ℚ),(91/100:ℚ)⟩],![⟨(1/20:ℚ),(527/2400:ℚ)⟩,⟨(1/20:ℚ),(527/2400:ℚ)⟩,⟨(33/20:ℚ),(69/40:ℚ)⟩],![⟨(3/4:ℚ),(327/400:ℚ)⟩,⟨(3/4:ℚ),(327/400:ℚ)⟩,⟨(-77/120:ℚ),(-21/40:ℚ)⟩],![⟨(1/20:ℚ),(527/2400:ℚ)⟩,⟨(313/200:ℚ),(327/200:ℚ)⟩,⟨(11/80:ℚ),(29/100:ℚ)⟩],![⟨(313/200:ℚ),(327/200:ℚ)⟩,⟨(1/20:ℚ),(527/2400:ℚ)⟩,⟨(229/1200:ℚ),(77/200:ℚ)⟩],![⟨(173/200:ℚ),(2489/2400:ℚ)⟩,⟨(173/200:ℚ),(2489/2400:ℚ)⟩,⟨(121/120:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1291307948384,1453457952953),(2418188765938,2624929538545)⟩,⟨(3182319853913,3400006424912),(4484368467504,4697092415132)⟩,⟨(3182319853913,3400006424912),(4484368467504,4697092415132)⟩],![⟨(3612006353214,4065567293037),(4935079114160,5356999058254)⟩,⟨(5657457518069,6044455866509),(6710050171616,7028353266383)⟩,⟨(5657457518069,6044455866509),(6710050171616,7028353266383)⟩],⟨(6268215255720,6294069336640),(13754525435775,13793563428296)⟩⟩,⟨![⟨(3182319853913,3400006424912),(4484368467504,4697092415132)⟩,⟨(1291307948384,1453457952953),(2418188765938,2624929538545)⟩,⟨(4820912886294,5028528410420),(6870443008811,7021101011446)⟩],![⟨(5657457518069,6044455866509),(6710050171616,7028353266383)⟩,⟨(3612006353214,4065567293037),(4935079114160,5356999058254)⟩,⟨(6956019639523,7255584825069),(8296634475077,8478566612059)⟩],⟨(8799111020704,8809036655358),(18685975894260,18790127385184)⟩⟩,⟨![⟨(66359118,132171409),(23964341870,33962343536)⟩,⟨(66359118,132171409),(23964341870,33962343536)⟩,⟨(65398048767965,73381417712260),(77260786129780,87583161042086)⟩],![⟨(26543647945,52868563174),(497011868324,704366842359)⟩,⟨(26543647945,52868563174),(497011868324,704366842359)⟩,⟨(24021321861511,26953688783200),(25964557405512,29433534481694)⟩],⟨(259207262252042,266818136265732),(430638301024680,445287912909437)⟩⟩,⟨![⟨(3182319853913,3400006424912),(4484368467504,4697092415132)⟩,⟨(3182319853913,3400006424912),(4484368467504,4697092415132)⟩,⟨(769545012035,892477729600),(1710376523911,1894133332349)⟩],![⟨(5657457518069,6044455866509),(6710050171616,7028353266383)⟩,⟨(5657457518069,6044455866509),(6710050171616,7028353266383)⟩,⟨(2792000043667,3238014438454),(4154060034464,4600357562120)⟩],⟨(5540345560760,5569252049242),(12337410600706,12360472012813)⟩⟩,⟨![⟨(66359118,132171409),(23964341870,33962343536)⟩,⟨(53632591462580,59452083720130),(63196290783980,70762093466442)⟩,⟨(3719158940,5869959681),(72501005815,96381236156)⟩],![⟨(26543647945,52868563174),(497011868324,704366842359)⟩,⟨(21897780507131,24273835078497),(23640468267347,26470683712162)⟩,⟨(196715844835,310477206201),(862080925279,1146031345477)⟩],⟨(183821520115969,188641657678536),(298107684167271,307242466576598)⟩⟩,⟨![⟨(53632591462580,59452083720130),(63196290783980,70762093466442)⟩,⟨(66359118,132171409),(23964341870,33962343536)⟩,⟨(13708939518,20065657089),(223941046531,278918766347)⟩],![⟨(21897780507131,24273835078497),(23640468267347,26470683712162)⟩,⟨(26543647945,52868563174),(497011868324,704366842359)⟩,⟨(376439673319,550991518212),(1510818327085,1881725527713)⟩],⟨(183880867914538,188703103247042),(299439417466614,308627237773605)⟩⟩,⟨![⟨(5614668343219,5805109324597),(11463076899557,11559481293116)⟩,⟨(5614668343219,5805109324597),(11463076899557,11559481293116)⟩,⟨(10316098162674,10335807557424),(19812061739148,20660525294255)⟩],![⟨(7503983886156,7758507567372),(10657955339605,10747588666686)⟩,⟨(7503983886156,7758507567372),(10657955339605,10747588666686)⟩,⟨(10146288746841,10165673712650),(13758376207741,14347587009900)⟩],⟨(37828209940759,38278324842538),(129281338584096,132256817589151)⟩⟩]
  eps := ![![(8503/100000:ℚ),(8503/100000:ℚ),(5559/100000:ℚ)],![(8503/100000:ℚ),(113/2000:ℚ),(8451/100000:ℚ)],![(77043/100000:ℚ),(6821/100000:ℚ),(6821/100000:ℚ)],![(5559/100000:ℚ),(4853/50000:ℚ),(4853/50000:ℚ)],![(879/12500:ℚ),(13969/25000:ℚ),(6443/100000:ℚ)],![(879/12500:ℚ),(751/10000:ℚ),(6381/12500:ℚ)],![(10447/100000:ℚ),(10209/100000:ℚ),(10209/100000:ℚ)]]

private def seamIntegratedPath6 : Fin 2 → TransverseBlockModel := ![seamIntegratedPath6Step0,seamIntegratedPath6Step1]

private theorem seamIntegratedPath6_valid : ∀ i,(seamIntegratedPath6 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox6 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(169/200:ℚ),(91/100:ℚ)⟩],![⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(3/4:ℚ),(163/200:ℚ)⟩,⟨(-49/80:ℚ),(-21/40:ℚ)⟩]]

theorem seamIntegratedPath6_geometry :
    ∀ (i : Fin 2) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath6 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox6 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell6KRange : TransverseTaylorCell 2 where
  path := seamIntegratedPath6
  rounded := ![![27687339683,12660260691,9413581726,4983408638,8411942905,885032507,3949496948],![12660260691,26955401023,4465354921,-4231604548,4205775488,1740572076,-4356701847],![9413581726,4465354921,25785276422,1327839780,12553439435,12856710645,24613632214],![4983408638,-4231604548,1327839780,37040993582,18169772831,24853612387,29925923077],![8411942905,4205775488,12553439435,18169772831,36702720294,7528471990,35649834487],![885032507,1740572076,12856710645,24853612387,7528471990,35554871892,30670368565],![3949496948,-4356701847,24613632214,29925923077,35649834487,30670368565,60265604344]]

theorem seamIntegratedCell6KRange_valid : seamIntegratedCell6KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath6_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell6K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox6 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell6KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell6KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath6 i).bounds r j).Contains _
    rw [seamIntegratedPath6_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell6K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox6 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell6KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell6KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath6 i).bounds r j).Contains _
    rw [seamIntegratedPath6_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed6_matches :
    ∀ a b,seamIntegratedSpatialBox6 a b=(transverseMeanContractBox (seedBox 6) seamIntegratedMean) a b := by
  decide +kernel

theorem seed6_growth : SeedGrowth 6 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox6 a b).Contains (Y a b) := by
    rw [seed6_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell6K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell6K1_growth hp hLeaf hM hBox

private def seamIntegratedPath7Step0 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(77/100:ℚ),(41/50:ℚ)⟩],![⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩],![⟨(7/100:ℚ),(83/400:ℚ)⟩,⟨(7/100:ℚ),(83/400:ℚ)⟩,⟨(641/400:ℚ),(673/400:ℚ)⟩],![⟨(77/100:ℚ),(41/50:ℚ)⟩,⟨(327/400:ℚ),(173/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩],![⟨(7/100:ℚ),(83/400:ℚ)⟩,⟨(641/400:ℚ),(673/400:ℚ)⟩,⟨(7/100:ℚ),(83/400:ℚ)⟩],![⟨(311/200:ℚ),(41/25:ℚ)⟩,⟨(47/400:ℚ),(101/400:ℚ)⟩,⟨(47/400:ℚ),(101/400:ℚ)⟩],![⟨(171/200:ℚ),(411/400:ℚ)⟩,⟨(361/400:ℚ),(107/100:ℚ)⟩,⟨(361/400:ℚ),(107/100:ℚ)⟩]]
  powers := ![⟨![⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩,⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩],![⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩,⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩],⟨(7508711320704,7527694018965),(13969830018684,14011413788381)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩],![⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩],⟨(9040301846583,9048343074037),(16140733945331,16209583018797)⟩⟩,⟨![⟨(253215448,466785817),(19130752015,27467420675)⟩,⟨(253215448,466785817),(19130752015,27467420675)⟩,⟨(58612823563925,65327523072805),(70360922259416,79305113337615)⟩],![⟨(51676622272,95262411250),(444319977152,637942706880)⟩,⟨(51676622272,95262411250),(444319977152,637942706880)⟩,⟨(22824252691723,25439004703671),(24855435535164,28015026933623)⟩],⟨(214384682522915,220307292278867),(362501659878513,374259826338613)⟩⟩,⟨![⟨(3533727743498,3752668652266),(4539198056317,4751185057787)⟩,⟨(4484368467504,4697092415132),(5614668343219,5805109324597)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩],![⟨(5960073778882,6329345002977),(6750740714333,7066009901526)⟩,⟨(6710050171616,7028353266383),(7503983886156,7758507567372)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩],⟨(9040301846583,9048343074037),(16140733945331,16209583018797)⟩⟩,⟨![⟨(253215448,466785817),(19130752015,27467420675)⟩,⟨(58612823563925,65327523072805),(70360922259416,79305113337615)⟩,⟨(253215448,466785817),(19130752015,27467420675)⟩],![⟨(51676622272,95262411250),(444319977152,637942706880)⟩,⟨(22824252691723,25439004703671),(24855435535164,28015026933623)⟩,⟨(51676622272,95262411250),(444319977152,637942706880)⟩],⟨(214384682522915,220307292278867),(362501659878513,374259826338613)⟩⟩,⟨![⟨(52358714476690,57954473612514),(63924071732776,71627289205021)⟩,⟨(1989530992,3255682162),(41783065735,57342970177)⟩,⟨(1989530992,3255682162),(41783065735,57342970177)⟩],![⟨(21653504193169,23967690000110),(23767129585356,26631205088126)⟩,⟨(144103648236,235812198116),(655356388370,899409393989)⟩,⟨(144103648236,235812198116),(655356388370,899409393989)⟩],⟨(176321293369950,180877758967292),(304326966643237,313709906951600)⟩⟩,⟨![⟨(5360744844816,5557416296166),(11070872892614,11140166596607)⟩,⟨(6647829893922,6806550008337),(12888107987665,13090234758141)⟩,⟨(6647829893922,6806550008337),(12888107987665,13090234758141)⟩],![⟨(7333189487112,7602224679273),(10486201613880,10551835801689)⟩,⟨(8161791139015,8356657801382),(11256972650594,11433517999948)⟩,⟨(8161791139015,8356657801382),(11256972650594,11433517999948)⟩],⟨(29473731141722,29758338576900),(98034363086316,100044285442172)⟩⟩]
  eps := ![![(427/6250:ℚ),(427/6250:ℚ),(203/5000:ℚ)],![(427/6250:ℚ),(769/20000:ℚ),(651/10000:ℚ)],![(30343/50000:ℚ),(3123/50000:ℚ),(3123/50000:ℚ)],![(769/20000:ℚ),(427/6250:ℚ),(651/10000:ℚ)],![(3123/50000:ℚ),(30343/50000:ℚ),(3123/50000:ℚ)],![(6443/100000:ℚ),(6443/100000:ℚ),(44687/100000:ℚ)],![(10183/100000:ℚ),(10183/100000:ℚ),(1961/20000:ℚ)]]

private def seamIntegratedPath7Step1 : TransverseBlockModel where
  bounds := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(18/25:ℚ),(327/400:ℚ)⟩],![⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(1/50:ℚ),(41/200:ℚ)⟩,⟨(1/50:ℚ),(41/200:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩],![⟨(18/25:ℚ),(327/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩],![⟨(1/50:ℚ),(41/200:ℚ)⟩,⟨(313/200:ℚ),(69/40:ℚ)⟩,⟨(1/50:ℚ),(41/200:ℚ)⟩],![⟨(147/100:ℚ),(327/200:ℚ)⟩,⟨(23/200:ℚ),(119/400:ℚ)⟩,⟨(23/200:ℚ),(119/400:ℚ)⟩],![⟨(77/100:ℚ),(409/400:ℚ)⟩,⟨(173/200:ℚ),(89/80:ℚ)⟩,⟨(173/200:ℚ),(89/80:ℚ)⟩]]
  powers := ![⟨![⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩,⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩],![⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩,⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩],⟨(5135819617637,5166065925721),(13754525435775,13793563428296)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩],![⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩],⟨(7613715732267,7632029826380),(18685975894260,18790127385184)⟩⟩,⟨![⟨(1730211,4254638),(18229735481,26246837291)⟩,⟨(1730211,4254638),(18229735481,26246837291)⟩,⟨(53632591462580,59452083720130),(77260786129780,87583161042086)⟩],![⟨(4325530626,10636591795),(433783116785,624552939664)⟩,⟨(4325530626,10636591795),(433783116785,624552939664)⟩,⟨(21897780507131,24273835078497),(25964557405512,29433534481694)⟩],⟨(183799053590017,188618397073060),(430506898463792,445150832443510)⟩⟩,⟨![⟨(2705100071017,2917405931604),(4484368467504,4697092415132)⟩,⟨(4430036278687,4643452772273),(6870443008811,7021101011446)⟩,⟨(1421288526898,1590918195313),(2418188765938,2624929538545)⟩],![⟨(5218171433290,5627712059419),(6710050171616,7028353266383)⟩,⟨(6669481393636,6990782900782),(8296634475077,8478566612059)⟩,⟨(3788524186653,4240681570177),(4935079114160,5356999058254)⟩],⟨(7613715732267,7632029826380),(18685975894260,18790127385184)⟩⟩,⟨![⟨(1730211,4254638),(18229735481,26246837291)⟩,⟨(53632591462580,59452083720130),(77260786129780,87583161042086)⟩,⟨(1730211,4254638),(18229735481,26246837291)⟩],![⟨(4325530626,10636591795),(433783116785,624552939664)⟩,⟨(21897780507131,24273835078497),(25964557405512,29433534481694)⟩,⟨(4325530626,10636591795),(433783116785,624552939664)⟩],⟨(183799053590017,188618397073060),(430506898463792,445150832443510)⟩⟩,⟨![⟨(42407239727786,46336475010267),(63196290783980,70762093466442)⟩,⟨(1826322225,3003425761),(80256116490,106065987022)⟩,⟨(1826322225,3003425761),(80256116490,106065987022)⟩],![⟨(19624804353642,21443137123545),(23640468267347,26470683712162)⟩,⟨(138096198618,227102136859),(906784735446,1198401096202)⟩,⟨(138096198618,227102136859),(906784735446,1198401096202)⟩],⟨(122356631337548,125111485400772),(298704074636309,307862602235728)⟩⟩,⟨![⟨(3533727743498,3752668652266),(10870197568028,10925969916188)⟩,⟨(5614668343219,5805109324597),(14915062367139,15285303917477)⟩,⟨(5614668343219,5805109324597),(14915062367139,15285303917477)⟩],![⟨(5960073778882,6329345002977),(10397066079737,10450410904945)⟩,⟨(7503983886156,7758507567372),(12051054052479,12350201372536)⟩,⟨(7503983886156,7758507567372),(12051054052479,12350201372536)⟩],⟨(19644423712444,19762704100923),(117820615775123,120432886507861)⟩⟩]
  eps := ![![(919/10000:ℚ),(919/10000:ℚ),(8187/100000:ℚ)],![(919/10000:ℚ),(7609/100000:ℚ),(4257/50000:ℚ)],![(9/10:ℚ),(4997/50000:ℚ),(4997/50000:ℚ)],![(7609/100000:ℚ),(919/10000:ℚ),(4257/50000:ℚ)],![(4997/50000:ℚ),(9/10:ℚ),(4997/50000:ℚ)],![(10471/100000:ℚ),(10471/100000:ℚ),(27093/50000:ℚ)],![(3827/25000:ℚ),(3827/25000:ℚ),(3613/25000:ℚ)]]

private def seamIntegratedPath7 : Fin 2 → TransverseBlockModel := ![seamIntegratedPath7Step0,seamIntegratedPath7Step1]

private theorem seamIntegratedPath7_valid : ∀ i,(seamIntegratedPath7 i).Valid seamIntegratedP seamIntegratedKRange := by
  decide +kernel

def seamIntegratedSpatialBox7 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-7/10:ℚ),(-49/80:ℚ)⟩]]

theorem seamIntegratedPath7_geometry :
    ∀ (i : Fin 2) (k : Fin 7) (j : Fin 3),
      (seamIntegratedPath7 i).bounds k j = transverseCoupledPathBlocks seamIntegratedSpatialBox7 seamIntegratedMean (transverseMeshInterval i) k j := by
  decide +kernel

def seamIntegratedCell7KRange : TransverseTaylorCell 2 where
  path := seamIntegratedPath7
  rounded := ![![26193343904,12743552212,10657062209,6989201085,8146966196,2972173402,3779118328],![12743552212,25487104424,6640034526,-695687721,7340021270,5944346805,-1395674466],![10657062209,6640034526,21676312347,257963600,9691732479,10131478233,19934546306],![6989201085,-695687721,257963600,31766584504,14855478345,20221750391,24861072597],![8146966196,7340021270,9691732479,14855478345,30888079711,5052410272,28882249908],![2972173402,5944346805,10131478233,20221750391,5052410272,30353228624,25300818351],![3779118328,-1395674466,19934546306,24861072597,28882249908,25300818351,51136487790]]

theorem seamIntegratedCell7KRange_valid : seamIntegratedCell7KRange.Valid seamIntegratedP seamIntegratedKRange := by
  refine TransverseTaylorCell.valid_of_upper_rounding seamIntegratedPath7_valid ?_ ?_ ?_ <;> decide +kernel


theorem seamIntegratedCell7K0_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox7 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((17111/12500:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell7KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell7KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath7 i).bounds r j).Contains _
    rw [seamIntegratedPath7_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


theorem seamIntegratedCell7K1_growth {p : ℝ} (hp : seamIntegratedP.Contains p) {Y : Triple}
    (hY : ∀ i j,(seamIntegratedSpatialBox7 i j).Contains (Y i j))
    (hM : seamIntegratedMean.Contains (averageOffDiagonal Y))
    (hBox : ClosedCyclicBox ((((21/40:ℚ)):ℚ):ℝ) ((((7/10:ℚ)):ℚ):ℝ) ((((18/25:ℚ)):ℚ):ℝ) ((((91/100:ℚ)):ℚ):ℝ) Y) :
    tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) (orbitAverage Y)≤tripleDeficit p ((((147/100:ℚ)):ℚ):ℝ) Y := by
  have hp₂ : 2<p := (by norm_num [seamIntegratedP] : (2:ℝ)<seamIntegratedP.lo).trans_le hp.1
  apply TransverseTaylorCell.sound (c:=seamIntegratedCell7KRange) (P:=seamIntegratedP) (K:=seamIntegratedKRange)
    (by norm_num) seamIntegratedCell7KRange_valid hp (by norm_num [seamIntegratedKRange,RatInterval.Contains]) hp₂
    (by norm_num) (by norm_num) (by norm_num) hBox
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro i t ht r j
    change ((seamIntegratedPath7 i).bounds r j).Contains _
    rw [seamIntegratedPath7_geometry]
    have ht' : (transverseMeshInterval i).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(i.val:ℝ)/((2:ℕ):ℝ) := by positivity
    have right : ((i.val+1:ℕ):ℝ)/((2:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt i.isLt)
    exact transverseCoupledPathBlocks_contains hY hM ht' (left.trans ht.1) (ht.2.trans right) r j


private theorem seed7_matches :
    ∀ a b,seamIntegratedSpatialBox7 a b=(transverseMeanContractBox (seedBox 7) seamIntegratedMean) a b := by
  decide +kernel

theorem seed7_growth : SeedGrowth 7 := by
  intro p hp Y hY hM hBox j
  have hLeaf (a b : Fin 3) : (seamIntegratedSpatialBox7 a b).Contains (Y a b) := by
    rw [seed7_matches]
    exact transverseMeanContractBox_contains hY hM a b
  fin_cases j
  · exact seamIntegratedCell7K0_growth hp hLeaf hM hBox
  · exact seamIntegratedCell7K1_growth hp hLeaf hM hBox








end HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.HlawkaSeamTaylor375To398

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((7/10:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
  constructor <;> intro H i j
  all_goals
    have h := H i j
    by_cases he : i=j
    · subst j
      cases hb : code.val.testBit (8-(i.val*3+i.val)) <;>
        simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
          RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,hb] using h
    · cases hb : code.val.testBit (8-(i.val*3+j.val)) <;>
      simpa [seamTransverseGridCell,seamTransverseEntry,decodedMiddleCell,halfInterval,
        RatInterval.Contains,HlawkaSchatten.MiddlePrimal.midpoint,he,hb] using h

theorem solution (r : Fin 8) (p : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((15/4:ℚ):ℝ)≤p → p≤((199/50:ℚ):ℝ) →
    (∀ i j, if i=j then -((7/10:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) →
    (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(7/10:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((92396096658457756160 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    (tripleDeficit p ((17111/12500:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((17111/12500:ℚ):ℝ) Y) ∧
    (tripleDeficit p ((147/100:ℚ):ℝ) (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)≤tripleDeficit p ((147/100:ℚ):ℝ) Y) := by
  intro hlo hhi hBox hM hSeed
  have hp : seamIntegratedP.Contains p := ⟨hlo,hhi⟩
  have hmean : seamIntegratedMean.Contains (averageOffDiagonal Y) :=
    ⟨le_of_eq hM.symm,le_of_eq hM⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 0 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 0) Y).mp hSeed
    exact ⟨seed0_growth hp hs hmean hBox 0,seed0_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 1 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 1) Y).mp hSeed
    exact ⟨seed1_growth hp hs hmean hBox 0,seed1_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 2 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 2) Y).mp hSeed
    exact ⟨seed2_growth hp hs hmean hBox 0,seed2_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 3 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 3) Y).mp hSeed
    exact ⟨seed3_growth hp hs hmean hBox 0,seed3_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 4 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 4) Y).mp hSeed
    exact ⟨seed4_growth hp hs hmean hBox 0,seed4_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 5 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 5) Y).mp hSeed
    exact ⟨seed5_growth hp hs hmean hBox 0,seed5_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 6 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 6) Y).mp hSeed
    exact ⟨seed6_growth hp hs hmean hBox 0,seed6_growth hp hs hmean hBox 1⟩
  · have hs : ∀ a b,(seedBox 7 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 7) Y).mp hSeed
    exact ⟨seed7_growth hp hs hmean hBox 0,seed7_growth hp hs hmean hBox 1⟩

#print axioms solution
