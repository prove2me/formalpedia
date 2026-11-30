-- Prove2me | solution 1 for Hlawka330.b0s1g20
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:47:49.174915+00:00
-- url     : https://prove2.me/submissions/01552ddb-c63e-40b4-8fa8-2f655c2d14df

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

end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalCutoff4
namespace HlawkaSchatten.MiddlePrimal

set_option maxRecDepth 14000
set_option maxHeartbeats 20000000
set_option Elab.async false

def middleHessianRepresentative (i : Fin 104) : Fin 512 := Fin.ofNat _ (580581790142969355867696060617024666105321758836200633529120165279791740179083809650578022126274554095666769342602387262139343377268221138595379394381357582311415818216908602884791076542388845924142631391951380681319873752315493687641706464366195842148636532456400294734614676111872 >>> (9*i.val))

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

def SeamIntegratedGrowthOn (ell u v w : ℚ) (P M : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

def SeamIntegratedDiagGrowthOn (ell u v w : ℚ) (P M D : RatInterval) (K : Fin 2 → RatInterval)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p : ℝ}, P.Contains p → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y → ∀ (j : Fin 2),
      tripleDeficit p (K j).lo (orbitAverage Y)≤tripleDeficit p (K j).lo Y

end HlawkaSchatten.MiddlePrimal
end

section

open scoped BigOperators
open Set
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

def seamTransverseGram (i j : Fin 7) : ℤ :=
  (if i.val=j.val then 1 else 0) + (if i.val<2 ↔ j.val<2 then 1 else 0)

def seamTransverseSquares (Z : Triple) : ℝ := ∑ i, ∑ j, (Z i j)^2

theorem seamTransverseGram_eq {Z : Triple} (hZ : TransverseDirection Z) :
    quadratic (fun i j ↦ (seamTransverseGram i j:ℝ)) (transverseCoordinates Z) =
      seamTransverseSquares Z := by
  have hd := hZ.1
  have ho := hZ.2
  unfold averageDiagonal at hd
  unfold averageOffDiagonal at ho
  have hdiag : Z 2 2 = -Z 0 0-Z 1 1 := by linarith only [hd]
  have hoff : Z 2 1 = -Z 0 1-Z 0 2-Z 1 0-Z 1 2-Z 2 0 := by linarith only [ho]
  norm_num [quadratic,seamTransverseGram,seamTransverseSquares,transverseCoordinates,
    Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail]
  rw [hdiag,hoff]
  ring

def TransverseTaylorCell.ShiftValid {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Prop :=
  (∀ i, (c.path i).Valid P K) ∧ 0≤g ∧
  (∀ a b, c.rounded a b=c.rounded b a) ∧
  (∀ a b, |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1) ∧
  check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-(if a=b then (7:ℤ) else 0))=true

instance transverseTaylorCellShiftValidDecidable {n : ℕ} (c : TransverseTaylorCell n)
    (P K : RatInterval) (g : ℤ) : Decidable (c.ShiftValid P K g) := by
  unfold TransverseTaylorCell.ShiftValid
  infer_instance

private theorem seam_weighted_quadratic {n : ℕ} (w : Fin n → ℝ)
    (M : Fin n → Fin 7 → Fin 7 → ℝ) (x : Fin 7 → ℝ) :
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

theorem TransverseTaylorCell.sound_shifted {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hn : 0<n) (hc : c.ShiftValid P K g)
    {p k ell u v w budget V : ℝ} (hp : P.Contains p) (hk : K.Contains k)
    (hp₂ : 2<p) (hell : 0<ell) (hv : 0<v) (hu : u<2*v)
    {X : Triple} (hX : ClosedCyclicBox ell u v w X)
    (hV : seamTransverseSquares (X-orbitAverage X) ≤ V)
    (hCost : ((P.hi:ℝ)-1)*(g:ℝ)*V ≤ budget*(2*(n:ℝ)^2*(transverseScale:ℝ)))
    (hne : ∀ t ∈ Icc (0:ℝ) 1, ∀ r,
      blockRows (orbitAverage X+t • (X-orbitAverage X)) r≠0)
    (hPath : ∀ i : Fin n, ∀ t ∈ Icc (i.val/(n:ℝ)) ((i.val+1:ℕ)/(n:ℝ)), ∀ r j,
      ((c.path i).bounds r j).Contains (blockRows (orbitAverage X+t • (X-orbitAverage X)) r j)) :
    tripleDeficit p k (orbitAverage X)-budget ≤ tripleDeficit p k X := by
  let Z := X-orbitAverage X
  let x := transverseCoordinates Z
  let S := (transverseScale:ℝ)
  let A (i j : Fin 7) : ℤ := c.rounded i j+g*seamTransverseGram i j
  let M (i j : Fin 7) : ℝ := (c.matrix K i j:ℝ)
  let G (i j : Fin 7) : ℝ := (seamTransverseGram i j:ℝ)
  let L (i : Fin n) := (p-1)*quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x
  have hSym (i j) : A i j=A j i := by
    simp only [A,hc.2.2.1 i j]
    have h : seamTransverseGram i j = seamTransverseGram j i := by
      simp only [seamTransverseGram,eq_comm,iff_comm]
    rw [h]
  have hRound (i j) : |1*(S*M i j+(g:ℝ)*G i j)-(A i j:ℝ)|≤1 := by
    simp only [one_mul,A,G,Int.cast_add,Int.cast_mul,add_sub_add_right_eq_sub]
    have H : |S*M i j-(c.rounded i j:ℝ)|≤1 := by
      dsimp [S,M]
      exact_mod_cast hc.2.2.2.1 i j
    exact H
  have hQ := integer_padded_quadratic_nonneg (scale:=(1:ℝ)) (by norm_num)
    (fun i j ↦ S*M i j+(g:ℝ)*G i j) A hSym hRound hc.2.2.2.2 x
  have hForm : quadratic (fun i j ↦ S*M i j+(g:ℝ)*G i j) x =
      S*quadratic M x+(g:ℝ)*quadratic G x := by
    simp only [quadratic,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  have hGram : quadratic G x = seamTransverseSquares Z :=
    seamTransverseGram_eq (transverse_orbit_difference X)
  rw [hForm,hGram] at hQ
  have hQ' : -((g:ℝ)*seamTransverseSquares Z) ≤ S*quadratic M x := by linarith only [hQ]
  have hNonneg : (0:ℝ)≤g := by exact_mod_cast hc.2.1
  have hSquares0 : 0≤seamTransverseSquares Z :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hV0 : 0≤V := hSquares0.trans hV
  have hLoss : (p-1)*((g:ℝ)*seamTransverseSquares Z) ≤ budget*(2*(n:ℝ)^2*S) := by
    have hpp : p-1≤(P.hi:ℝ)-1 := sub_le_sub_right hp.2 1
    calc
      _ ≤ (p-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hV hNonneg) (by linarith only [hp₂])
      _ ≤ ((P.hi:ℝ)-1)*((g:ℝ)*V) := mul_le_mul_of_nonneg_right hpp (mul_nonneg hNonneg hV0)
      _ ≤ _ := by simpa only [S,mul_assoc] using hCost
  have hMatrix : quadratic M x =
      ∑ i, (TransverseTaylorCell.weightNumerator i:ℝ)*
        quadratic (fun a b ↦ ((c.path i).matrix K a b:ℝ)) x := by
    dsimp [M,TransverseTaylorCell.matrix]
    push_cast
    exact seam_weighted_quadratic _ _ x
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hS : 0<S := by norm_num [S,transverseScale]
  have hWeightedEq : (∑ i : Fin n, L i*uniformTaylorWeight n i.val) =
      (p-1)/(2*(n:ℝ)^2)*quadratic M x := by
    rw [hMatrix,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ ↦ ?_)
    unfold L uniformTaylorWeight TransverseTaylorCell.weightNumerator
    push_cast
    ring
  have hWeighted : -budget≤∑ i : Fin n, L i*uniformTaylorWeight n i.val := by
    rw [hWeightedEq,show (p-1)/(2*(n:ℝ)^2)*quadratic M x =
      ((p-1)*(S*quadratic M x))/(2*(n:ℝ)^2*S) by field_simp [hN.ne',hS.ne']]
    apply (le_div_iff₀ (by positivity)).2
    have H := mul_le_mul_of_nonneg_left hQ' (show 0≤p-1 by linarith only [hp₂])
    linarith only [hLoss,H]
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
  linarith only [H]

theorem seam_cyclic_deficit_nonneg_of_slack {p lo hi budget : ℝ} {X : Triple}
    (hlo : lo≤cyclicConstant p) (hhi : cyclicConstant p≤hi)
    (hAvg : budget≤tripleDeficit p (cyclicConstant p) (orbitAverage X))
    (hL : tripleDeficit p lo (orbitAverage X)-budget≤tripleDeficit p lo X)
    (hU : tripleDeficit p hi (orbitAverage X)-budget≤tripleDeficit p hi X) :
    0≤tripleDeficit p (cyclicConstant p) X := by
  let K := cyclicConstant p
  let gap (k : ℝ) := tripleDeficit p k X-tripleDeficit p k (orbitAverage X)+budget
  have hL' : 0≤gap lo := by unfold gap; linarith only [hL]
  have hU' : 0≤gap hi := by unfold gap; linarith only [hU]
  have H : 0≤gap K := by
    rcases lt_or_eq_of_le (hlo.trans hhi) with h | h
    · have hMix : (hi-lo)*gap K=(hi-K)*gap lo+(K-lo)*gap hi := by
        unfold gap tripleDeficit hlawkaDeficit
        ring
      have hG : 0≤(hi-lo)*gap K := by
        rw [hMix]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hhi) hL') (mul_nonneg (sub_nonneg.mpr hlo) hU')
      exact nonneg_of_mul_nonneg_right hG (sub_pos.mpr h)
    · have he : K=lo := le_antisymm (hhi.trans h.ge) hlo
      rwa [he]
  unfold gap at H
  exact le_trans (sub_nonneg.mpr hAvg) (by linarith only [H])

private theorem seam_variance_le {n : ℕ} (z : Fin n → ℝ) {μ a b : ℝ}
    (hsum : ∑ i, z i = (n:ℝ)*μ) (hz : ∀ i, a≤z i ∧ z i≤b) :
    (∑ i,(z i-μ)^2)≤(n:ℝ)*(b-a)^2/4 := by
  let mid := (a+b)/2
  have hzero : ∑ i, (z i-μ) = 0 := by
    simp [Finset.sum_sub_distrib,hsum,nsmul_eq_mul]
  have hpoint (i : Fin n) : (z i-mid)^2 = (z i-μ)^2+2*(μ-mid)*(z i-μ)+(μ-mid)^2 := by ring
  have hsumMid : (∑ i,(z i-mid)^2) = (∑ i,(z i-μ)^2)+(n:ℝ)*(μ-mid)^2 := by
    simp only [hpoint,Finset.sum_add_distrib,←Finset.mul_sum,hzero,mul_zero,add_zero,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmax (i : Fin n) : (z i-mid)^2 ≤ (b-a)^2/4 := by
    dsimp [mid]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hz i).1) (sub_nonneg.mpr (hz i).2)]
  have htotal := Finset.sum_le_sum (s:=Finset.univ) (fun i _ ↦ hmax i)
  rw [hsumMid] at htotal
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at htotal
  nlinarith only [htotal,mul_nonneg (Nat.cast_nonneg n) (sq_nonneg (μ-mid))]

theorem seamTransverseSquares_le_box {ell u v w : ℝ} {X : Triple}
    (hX : ClosedCyclicBox ell u v w X) :
    seamTransverseSquares (X-orbitAverage X) ≤ (3*(u-ell)^2+6*(w-v)^2)/4 := by
  let d (i : Fin 3) := X i i
  let o : Fin 6 → ℝ := ![X 0 1,X 0 2,X 1 0,X 1 2,X 2 0,X 2 1]
  have hdsum : ∑ i, d i = (3:ℝ)*averageDiagonal X := by
    simp [d,averageDiagonal,Fin.sum_univ_succ]
    ring
  have hosum : ∑ i, o i = (6:ℝ)*averageOffDiagonal X := by
    simp [o,averageOffDiagonal,Fin.sum_univ_succ]
    ring
  have hd (i : Fin 3) : -u≤d i ∧ d i≤ -ell := by simpa [d] using hX i i
  have ho (i : Fin 6) : v≤o i ∧ o i≤w := by
    fin_cases i
    · simpa [o] using hX 0 1
    · simpa [o] using hX 0 2
    · simpa [o] using hX 1 0
    · simpa [o] using hX 1 2
    · simpa [o] using hX 2 0
    · simpa [o] using hX 2 1
  have hdVar := seam_variance_le d hdsum hd
  have hoVar := seam_variance_le o hosum ho
  have hSquares : seamTransverseSquares (X-orbitAverage X) =
      (∑ i, (d i-averageDiagonal X)^2)+(∑ i, (o i-averageOffDiagonal X)^2) := by
    simp [seamTransverseSquares,Pi.sub_apply,orbitAverage_apply,Fin.sum_univ_succ,d,o]
    ring
  rw [hSquares]
  nlinarith only [hdVar,hoVar]


end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.Threshold HlawkaSchatten.MatrixCertificate

namespace HlawkaSchatten.MiddlePrimal

set_option autoImplicit false

def SeamIntegratedDiagSlackOn (ell u v w : ℚ) (P M D K : RatInterval) (budget : ℝ)
    (B : Fin 3 → Fin 3 → RatInterval) : Prop :=
  ∀ {p k : ℝ}, P.Contains p → K.Contains k → ∀ {Y : Triple},
    (∀ i j,(B i j).Contains (Y i j)) → M.Contains (averageOffDiagonal Y) →
    D.Contains (averageDiagonal Y) → ClosedCyclicBox ell u v w Y →
    tripleDeficit p k (orbitAverage Y)-budget≤tripleDeficit p k Y

private theorem seamTaylorMatrix_swap {n : ℕ} (c : TransverseTaylorCell n)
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
  unfold TransverseBlockModel.part crossMatrix rankOne
  ring

theorem TransverseTaylorCell.shiftValid_of_upper_rounding {n : ℕ} {c : TransverseTaylorCell n}
    {P K : RatInterval} {g : ℤ} (hPath : ∀ i, (c.path i).Valid P K) (hg : 0≤g)
    (hSymm : ∀ a b,c.rounded a b=c.rounded b a)
    (hRound : ∀ a b,a≤b → |transverseScale*c.matrix K a b-(c.rounded a b:ℚ)|≤1)
    (hCheck : check 7 (fun a b => c.rounded a b+g*seamTransverseGram a b-
      (if a=b then (7:ℤ) else 0))=true) : c.ShiftValid P K g := by
  refine ⟨hPath,hg,hSymm,?_,hCheck⟩
  intro a b
  rcases le_total a b with hab | hba
  · exact hRound a b hab
  · rw [seamTaylorMatrix_swap c K a b,hSymm a b]
    exact hRound b a hba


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

private def coupledPathBlocksFrom (B : Box) (D M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  let S := selected r j
  let off := totalOffRange B M
  let diag0 := if j∈maskRows r then D else RatInterval.point 0
  let diag1 := if j∈maskRows r then B j j else RatInterval.point 0
  let origin := diag0.add ((meanFromTotal off).scale (S.card:ℚ))
  let target := diag1.add (offSubsetRange B S off)
  transverseChordHull origin target T

private theorem coupledPathBlocksFrom_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (coupledPathBlocksFrom B D M T r j).Contains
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
  unfold coupledPathBlocksFrom
  by_cases hh : j∈maskRows r
  · simp only [if_pos hh,orbitAverage_apply]
    exact transverseChordHull_contains (RatInterval.contains_add hD hScale)
      (RatInterval.contains_add (hY j j) hS) ht h0 h1
  · simp only [if_neg hh]
    have hZero : (RatInterval.point 0).Contains (0:ℝ) := by
      simpa only [Rat.cast_zero] using RatInterval.point_contains (0:ℚ)
    exact transverseChordHull_contains (RatInterval.contains_add hZero hScale)
      (RatInterval.contains_add hZero hS) ht h0 h1

def transverseCoupledPathBlocks (B : Box) (M T : RatInterval) (r : Fin 7) (j : Fin 3) : RatInterval :=
  coupledPathBlocksFrom B (diagAverageRange B) M T r j

theorem transverseCoupledPathBlocks_contains
    {B : Box} {M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledPathBlocks B M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) :=
  coupledPathBlocksFrom_contains hY hM (diagAverage_contains hY) ht h0 h1 r j

def transverseCoupledDiagonalPathBlocks (B : Box) (D M T : RatInterval)
    (r : Fin 7) (j : Fin 3) : RatInterval :=
  let J := diagAverageRange B
  coupledPathBlocksFrom B ⟨max D.lo J.lo,min D.hi J.hi⟩ M T r j

theorem transverseCoupledDiagonalPathBlocks_contains
    {B : Box} {D M T : RatInterval} {Y : Triple} {t : ℝ}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hM : M.Contains (averageOffDiagonal Y))
    (hD : D.Contains (averageDiagonal Y))
    (ht : T.Contains t) (h0 : 0≤t) (h1 : t≤1) (r : Fin 7) (j : Fin 3) :
    (transverseCoupledDiagonalPathBlocks B D M T r j).Contains
      (blockRows (orbitAverage Y+t • (Y-orbitAverage Y)) r j) := by
  have hJ := diagAverage_contains hY
  have h : (⟨max D.lo (diagAverageRange B).lo,min D.hi (diagAverageRange B).hi⟩ : RatInterval).Contains
      (averageDiagonal Y) := by
    unfold RatInterval.Contains
    push_cast
    exact ⟨max_le hD.1 hJ.1,le_min hD.2 hJ.2⟩
  exact coupledPathBlocksFrom_contains hY hM h ht h0 h1 r j

def transverseDiagMeanBoxAdmissible (B : Box) (D : RatInterval) : Prop :=
  D.lo≤(diagAverageRange B).hi ∧ (diagAverageRange B).lo≤D.hi

instance (B : Box) (D : RatInterval) : Decidable (transverseDiagMeanBoxAdmissible B D) := by
  unfold transverseDiagMeanBoxAdmissible
  infer_instance

theorem transverseDiagMeanBoxAdmissible_of_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    transverseDiagMeanBoxAdmissible B D := by
  have hJ := diagAverage_contains hY
  exact ⟨by exact_mod_cast hD.1.trans hJ.2,by exact_mod_cast hJ.1.trans hD.2⟩

private def diagonalPositions : Finset Entry :=
  Finset.univ.map ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩

private theorem diagonalSum_eq (Y : Triple) :
    entriesSum Y diagonalPositions=3*averageDiagonal Y := by
  simp only [entriesSum,diagonalPositions,Finset.sum_map,Fin.sum_univ_three,averageDiagonal]
  change Y 0 0+Y 1 1+Y 2 2=3*((Y 0 0+Y 1 1+Y 2 2)/3)
  ring

def transverseDiagMeanContractBox (B : Box) (D : RatInterval) : Box :=
  fun i j => if i=j then
    let other := entriesRange B (diagonalPositions.erase (i,j))
    ⟨max (B i j).lo (3*D.lo-other.hi),min (B i j).hi (3*D.hi-other.lo)⟩
  else B i j

theorem transverseDiagMeanContractBox_contains {B : Box} {D : RatInterval} {Y : Triple}
    (hY : ∀ i j,(B i j).Contains (Y i j)) (hD : D.Contains (averageDiagonal Y)) :
    ∀ i j,(transverseDiagMeanContractBox B D i j).Contains (Y i j) := by
  intro i j
  by_cases h : i=j
  · have hm : (i,j)∈diagonalPositions :=
      Finset.mem_map.mpr ⟨i,Finset.mem_univ _,Prod.ext rfl h⟩
    have hRest := entriesRange_contains hY (diagonalPositions.erase (i,j))
    have E : entriesSum Y (diagonalPositions.erase (i,j))+Y i j=entriesSum Y diagonalPositions :=
      Finset.sum_erase_add diagonalPositions (fun ij => Y ij.1 ij.2) hm
    rw [diagonalSum_eq] at E
    unfold transverseDiagMeanContractBox RatInterval.Contains
    rw [if_pos h]
    push_cast
    exact ⟨max_le (hY i j).1 (by linarith only [E,hRest.2,hD.1]),
      le_min (hY i j).2 (by linarith only [E,hRest.1,hD.2])⟩
  · simpa only [transverseDiagMeanContractBox,if_neg h] using hY i j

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

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band0Slice1

def P : RatInterval := ⟨(33/10:ℚ),(67/20:ℚ)⟩
def K : RatInterval := ⟨(1199/1000:ℚ),(6089/5000:ℚ)⟩
def M : RatInterval := ⟨(41/50:ℚ),(41/50:ℚ)⟩
def D : RatInterval := ⟨(-123/200:ℚ),(-29/50:ℚ)⟩
def budget : ℝ := ((3/2500:ℚ):ℝ)

def seedBox (i : Fin 104) : Fin 3 → Fin 3 → RatInterval :=
  seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) (middleHessianRepresentative i)

abbrev SeedSlack (i : Fin 104) := SeamIntegratedDiagSlackOn ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) P M D K budget (seedBox i)

end HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band0Slice1
end

section

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 30000000

namespace HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band0Slice1

local instance : DecidableEq RatInterval :=
  fun x y => decidable_of_iff (x.lo=y.lo ∧ x.hi=y.hi) (by cases x; cases y; simp)
private def path82_0 : TransverseBlockModel where
  bounds := ![![⟨(-13/20:ℚ),(-29/50:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(59/75:ℚ),(41/50:ℚ)⟩,⟨(-247/400:ℚ),(-337/600:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(41/300:ℚ),(6/25:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩,⟨(491/300:ℚ),(1007/600:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-247/400:ℚ),(-337/600:ℚ)⟩],![⟨(101/600:ℚ),(307/1200:ℚ)⟩,⟨(491/300:ℚ),(1007/600:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩],![⟨(321/200:ℚ),(247/150:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩],![⟨(191/200:ℚ),(53/50:ℚ)⟩,⟨(1223/1200:ℚ),(67/60:ℚ)⟩,⟨(1223/1200:ℚ),(67/60:ℚ)⟩]]
  powers := ![⟨![⟨(1612440799078,1656961351908),(2361890420643,2413315359280)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩],![⟨(4793224729722,4925568822555),(5590273184955,5711989016045)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩],⟨(13300000079834,13310112877892),(17939597034814,17967562184220)⟩⟩,⟨![⟨(4476092024290,4530117526569),(5143709173321,5195001925550)⟩,⟨(1447949712899,1490320058041),(1988995600364,2037520440869)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩],![⟨(7232984095557,7320284713286),(7649775689057,7726058782793)⟩,⟨(4589825539046,4724134410749),(5216268026985,5343527521167)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩],⟨(11815093648925,11820347140342),(15774885374549,15794062079476)⟩⟩,⟨![⟨(12719490540,14050332006),(83889510395,90094254845)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩,⟨(50823993107567,52091491839913),(55220219237639,56668541811575)⟩],![⟨(680995924288,752248590383),(1456415111044,1564136368821)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩,⟨(18973537440449,19446718180165),(19603864236885,20118036753814)⟩],⟨(158136087984440,159304007979643),(191297609491020,192808250167312)⟩⟩,⟨![⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(1447949712899,1490320058041),(1988995600364,2037520440869)⟩],![⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(4589825539046,4724134410749),(5216268026985,5343527521167)⟩],⟨(12987700352829,12996752585489),(17136423848006,17161041834948)⟩⟩,⟨![⟨(25566419660,27948686822),(103909770013,111239371674)⟩,⟨(50823993107567,52091491839913),(55220219237639,56668541811575)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩],![⟨(902255766881,986327541954),(1587603781686,1699590395742)⟩,⟨(18973537440449,19446718180165),(19603864236885,20118036753814)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩],⟨(158203847576249,159372449981255),(191418212129481,192930129258063)⟩⟩,⟨![⟨(47650517463433,48791185792711),(51855973395260,53165398758788)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩],![⟨(18497692166586,18940493897658),(19124381671447,19607295187149)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩],⟨(141934331264165,142941406612502),(172160168972196,173470944812369)⟩⟩,⟨![⟨(8570601347183,8590355289261),(12120187972500,12155550967537)⟩,⟨(10646557310862,10656668513389),(14392880601502,14472511397660)⟩,⟨(10646557310862,10656668513389),(14392880601502,14472511397660)⟩],![⟨(9397331594181,9418991024655),(10786924147828,10818397087520)⟩,⟨(10249879842967,10259614314679),(11542519528939,11606380269899)⟩,⟨(10249879842967,10259614314679),(11542519528939,11606380269899)⟩],⟨(64018384278121,64335948602472),(110073115481982,110779039366151)⟩⟩]
  eps := ![![(1271/25000:ℚ),(1271/25000:ℚ),(49/2000:ℚ)],![(4607/100000:ℚ),(1281/50000:ℚ),(177/4000:ℚ)],![(26881/100000:ℚ),(509/12500:ℚ),(899/25000:ℚ)],![(49/2000:ℚ),(177/4000:ℚ),(177/4000:ℚ)],![(1809/50000:ℚ),(23437/100000:ℚ),(899/25000:ℚ)],![(1831/50000:ℚ),(1831/50000:ℚ),(5477/25000:ℚ)],![(176/3125:ℚ),(176/3125:ℚ),(5271/100000:ℚ)]]

private def path82_1 : TransverseBlockModel where
  bounds := ![![⟨(-137/200:ℚ),(-713/1200:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(113/150:ℚ),(491/600:ℚ)⟩,⟨(-31/50:ℚ),(-163/300:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(41/600:ℚ),(269/1200:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩,⟨(49/30:ℚ),(103/60:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-31/50:ℚ),(-163/300:ℚ)⟩],![⟨(79/600:ℚ),(163/600:ℚ)⟩,⟨(49/30:ℚ),(103/60:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩],![⟨(157/100:ℚ),(124/75:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩],![⟨(177/200:ℚ),(421/400:ℚ)⟩,⟨(76/75:ℚ),(88/75:ℚ)⟩,⟨(76/75:ℚ),(88/75:ℚ)⟩]]
  powers := ![⟨![⟨(1748206580879,1794309417524),(2815551104236,2869319342118)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩],![⟨(4951949226776,5082539575059),(6000428588070,6115018044898)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩],⟨(13426583719670,13437132005857),(22168622390333,22215709321599)⟩⟩,⟨![⟨(3871747867609,3926971131283),(5108769516663,5160238774253)⟩,⟨(1295603973977,1335730842058),(2016100418705,2064869338099)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩],![⟨(6822329628100,6919637438628),(7628792920217,7705650626682)⟩,⟨(4388737162032,4524663170805),(5244798175614,5371668413367)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩],⟨(10412997474337,10414120697975),(17237933305666,17262968859192)⟩⟩,⟨![⟨(1247438750,1426551982),(66744112675,71925752137)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩,⟨(50483205533363,51736931202169),(59492704930151,61122064378818)⟩],![⟨(267149286464,305507860098),(1328222692535,1431338470656)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩,⟨(18923317359444,19393268672201),(20187928904565,20740826822863)⟩],⟨(156266345293384,157415465981550),(217935869063720,219733204254187)⟩⟩,⟨![⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(1295603973977,1335730842058),(2016100418705,2064869338099)⟩],![⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(4388737162032,4524663170805),(5244798175614,5371668413367)⟩],⟨(12571262759979,12578932107317),(20308894911951,20347279545086)⟩⟩,⟨![⟨(11226491890,12424252672),(127063784393,135618822170)⟩,⟨(50483205533363,51736931202169),(59492704930151,61122064378818)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩],![⟨(647578445938,716668957102),(1721666693588,1837584251596)⟩,⟨(18923317359444,19393268672201),(20187928904565,20740826822863)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩],⟨(156318721122229,157468367606030),(218319217562993,220120745312166)⟩⟩,⟨![⟨(44306643718675,45317280051860),(52552017301732,53889904371143)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩],![⟨(17975026864649,18385037953614),(19225097380478,19714536426099)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩],⟨(125449492706900,126298036389815),(177352283577264,178716742976307)⟩⟩,⟨![⟨(6641404878394,6682097270213),(11839488632369,11869817730390)⟩,⟨(10446785686314,10453706480012),(16946914910868,17082904748610)⟩,⟨(10446785686314,10453706480012),(16946914910868,17082904748610)⟩],![⟨(8479561911831,8531516831323),(10687810276285,10715189131535)⟩,⟨(10173678927548,10180418793295),(12309710275521,12408489050999)⟩,⟨(10173678927548,10180418793295),(12309710275521,12408489050999)⟩],⟨(55779037584347,56035150788507),(133429093060649,134353691206142)⟩⟩]
  eps := ![![(7431/100000:ℚ),(7431/100000:ℚ),(4819/100000:ℚ)],![(1847/25000:ℚ),(5067/100000:ℚ),(1743/25000:ℚ)],![(42969/100000:ℚ),(3361/50000:ℚ),(6147/100000:ℚ)],![(4819/100000:ℚ),(1743/25000:ℚ),(1743/25000:ℚ)],![(389/6250:ℚ),(36437/100000:ℚ),(6147/100000:ℚ)],![(797/12500:ℚ),(797/12500:ℚ),(643/2000:ℚ)],![(2291/25000:ℚ),(2291/25000:ℚ),(8449/100000:ℚ)]]

private def path82_2 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-73/120:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(49/60:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(0:ℚ),(5/24:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(307/200:ℚ),(83/50:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(163/200:ℚ),(209/200:ℚ)⟩,⟨(403/400:ℚ),(123/100:ℚ)⟩,⟨(403/400:ℚ),(123/100:ℚ)⟩]]
  powers := ![⟨![⟨(1891796454247,1939399710478),(3327084745096,3382184058556)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩],![⟨(5112003929663,5240637236041),(6417987548411,6524274804313)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩],⟨(13569346281823,13580389545019),(27198577724249,27271207419019)⟩⟩,⟨![⟨(3327084745096,3382184058556),(5073996686898,5125638083779)⟩,⟨(1154871506596,1192684846013),(2043463297672,2092473053985)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩],![⟨(6417987548411,6524274804313),(7607825103222,7685254936111)⟩,⟨(4190010001259,4327201255371),(5273368617082,5399843367646)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩],⟨(9199313815792,9201354817682),(18882057075211,18914072314065)⟩⟩,⟨![⟨(0,2),(52220599680,56481200196)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩,⟨(50144013825807,51384066937011),(63990351924946,65815525718592)⟩],![⟨(0,2),(1203162616670,1301326852481)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩,⟨(18873128016035,19339857328847),(20775919651608,21368503735715)⟩],⟨(154468277845832,155599376683305),(247793529327501,249922613054780)⟩⟩,⟨![⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(1154871506596,1192684846013),(2043463297672,2092473053985)⟩],![⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(4190010001259,4327201255371),(5273368617082,5399843367646)⟩],⟨(12182391317806,12188802607164),(23980492831292,24036460686654)⟩⟩,⟨![⟨(3761612696,4231437179),(153616120929,163495160437)⟩,⟨(50144013825807,51384066937011),(63990351924946,65815525718592)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩],![⟨(416799190812,468857304983),(1858493712580,1978013283157)⟩,⟨(18873128016035,19339857328847),(20775919651608,21368503735715)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩],⟨(154487926499358,155619221970030),(248472625620074,250609372272501)⟩⟩,⟨![⟨(41129899979402,42020679639431),(53254546477813,54621307885159)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩],![⟨(17455845676623,17833899410894),(19325934997028,19821929120758)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩],⟨(110571090628272,111281546902774),(183128676302512,184553340934541)⟩⟩,⟨![⟨(5039390225503,5091199424118),(11563352326768,11588829489842)⟩,⟨(10249641629131,10253471618250),(19800988327048,20007006964705)⟩,⟨(10249641629131,10253471618250),(19800988327048,20007006964705)⟩],![⟨(7586872257901,7664871728883),(10588908062332,10612238263631)⟩,⟨(10097609496155,10101382675345),(13088101214256,13224275870649)⟩,⟨(10097609496155,10101382675345),(13088101214256,13224275870649)⟩],⟨(49091153423129,49299774099201),(161951717716588,163158185827809)⟩⟩]
  eps := ![![(4829/50000:ℚ),(4829/50000:ℚ),(711/10000:ℚ)],![(5137/50000:ℚ),(3789/50000:ℚ),(949/10000:ℚ)],![(29643/50000:ℚ),(9353/100000:ℚ),(4313/50000:ℚ)],![(711/10000:ℚ),(949/10000:ℚ),(949/10000:ℚ)],![(2197/25000:ℚ),(24309/50000:ℚ),(4313/50000:ℚ)],![(2277/25000:ℚ),(2277/25000:ℚ),(1633/4000:ℚ)],![(6367/50000:ℚ),(6367/50000:ℚ),(5741/50000:ℚ)]]

private def path82 : Fin 3 → TransverseBlockModel := ![path82_0,path82_1,path82_2]

private def cell82 : TransverseTaylorCell 3 where
  path := path82
  rounded := ![![64890347232,30780144014,22271458437,11805944126,21475652802,1110992224,9514401129],![30780144014,62384243059,11588432631,-8762861641,11926668026,4189313495,-9300951444],![22271458437,11588432631,43598376242,-1735599350,20063083214,23117316022,46626316114],![11805944126,-8762861641,-1735599350,81272658185,39469789566,60796299938,64531986890],![21475652802,11926668026,20063083214,39469789566,82638011927,16406525599,81164481923],![1110992224,4189313495,23117316022,60796299938,16406525599,82840312797,67578995576],![9514401129,-9300951444,46626316114,64531986890,81164481923,67578995576,131371321893]]

private theorem cell82_valid : (cell82).ShiftValid P K 1111845692 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial82 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial82_matches : ∀ a b, spatial82 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 82) M) D a b := by
  decide +kernel

private theorem cell82_path_matches : ∀ (j : Fin 3) (r : Fin 7) (l : Fin 3),
    ((cell82).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial82 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed82_slack : SeedSlack 82 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial82 a b).Contains (Y a b) := by
    rw [spatial82_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell82) (P:=P) (K:=K)
    (by norm_num) cell82_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell82_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((3:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((3:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l


theorem seed83_slack : SeedSlack 83 := by
  intro p k hp hk Y hY hM hD hBox
  exact ((by decide +kernel : ¬transverseDiagMeanBoxAdmissible (seedBox 83) D)
    (transverseDiagMeanBoxAdmissible_of_contains hY hD)).elim

private def path84_0 : TransverseBlockModel where
  bounds := ![![⟨(-279/400:ℚ),(-59/100:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-279/400:ℚ),(-59/100:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(47/400:ℚ),(23/100:ℚ)⟩,⟨(47/400:ℚ),(23/100:ℚ)⟩,⟨(163/100:ℚ),(83/50:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-123/200:ℚ),(-21/40:ℚ)⟩],![⟨(47/400:ℚ),(23/100:ℚ)⟩,⟨(163/100:ℚ),(83/50:ℚ)⟩,⟨(41/200:ℚ),(8/25:ℚ)⟩],![⟨(163/100:ℚ),(83/50:ℚ)⟩,⟨(47/400:ℚ),(23/100:ℚ)⟩,⟨(41/200:ℚ),(8/25:ℚ)⟩],![⟨(373/400:ℚ),(21/20:ℚ)⟩,⟨(373/400:ℚ),(21/20:ℚ)⟩,⟨(41/40:ℚ),(227/200:ℚ)⟩]]
  powers := ![⟨![⟨(1707474549141,1753119976242),(2991390499449,3045761547363)⟩,⟨(5039390225503,5091199424118),(5688136044647,5736237700948)⟩,⟨(5039390225503,5091199424118),(5688136044647,5736237700948)⟩],![⟨(4905126541633,5036253881761),(6148719568248,6260477737669)⟩,⟨(7586872257901,7664871728883),(7966298161335,8033665069077)⟩,⟨(7586872257901,7664871728883),(7966298161335,8033665069077)⟩],⟨(13216687626865,13226515559758),(18826212139775,18857983819909)⟩⟩,⟨![⟨(5039390225503,5091199424118),(5688136044647,5736237700948)⟩,⟨(1707474549141,1753119976242),(2991390499449,3045761547363)⟩,⟨(5039390225503,5091199424118),(5688136044647,5736237700948)⟩],![⟨(7586872257901,7664871728883),(7966298161335,8033665069077)⟩,⟨(4905126541633,5036253881761),(6148719568248,6260477737669)⟩,⟨(7586872257901,7664871728883),(7966298161335,8033665069077)⟩],⟨(13216687626865,13226515559758),(18826212139775,18857983819909)⟩⟩,⟨![⟨(7667024535,8533456125),(72742504678,78289200654)⟩,⟨(7667024535,8533456125),(72742504678,78289200654)⟩,⟨(50144013825807,51384066937011),(53254546477813,54621307885159)⟩],![⟨(555329980034,618086455288),(1375094606410,1479947082277)⟩,⟨(555329980034,618086455288),(1375094606410,1479947082277)⟩,⟨(18873128016035,19339857328847),(19325934997028,19821929120758)⟩],⟨(154339084655373,155468890764201),(179221769715619,180605659416285)⟩⟩,⟨![⟨(5039390225503,5091199424118),(5688136044647,5736237700948)⟩,⟨(5039390225503,5091199424118),(5688136044647,5736237700948)⟩,⟨(1154871506596,1192684846013),(1962147438875,2010425027360)⟩],![⟨(7586872257901,7664871728883),(7966298161335,8033665069077)⟩,⟨(7586872257901,7664871728883),(7966298161335,8033665069077)⟩,⟨(4190010001259,4327201255371),(5187778277154,5315420787518)⟩],⟨(12182391317806,12188802607164),(16604980639486,16627438984611)⟩⟩,⟨![⟨(7667024535,8533456125),(72742504678,78289200654)⟩,⟨(50144013825807,51384066937011),(53254546477813,54621307885159)⟩,⟨(49473818847,53553485449),(219913771829,232806407118)⟩],![⟨(555329980034,618086455288),(1375094606410,1479947082277)⟩,⟨(18873128016035,19339857328847),(19325934997028,19821929120758)⟩,⟨(1177247325364,1274324460375),(2147595428028,2273500069494)⟩],⟨(154557443660834,155689434876015),(180080512317499,181473344901381)⟩⟩,⟨![⟨(50144013825807,51384066937011),(53254546477813,54621307885159)⟩,⟨(7667024535,8533456125),(72742504678,78289200654)⟩,⟨(49473818847,53553485449),(219913771829,232806407118)⟩],![⟨(18873128016035,19339857328847),(19325934997028,19821929120758)⟩,⟨(555329980034,618086455288),(1375094606410,1479947082277)⟩,⟨(1177247325364,1274324460375),(2147595428028,2273500069494)⟩],⟨(154557443660834,155689434876015),(180080512317499,181473344901381)⟩⟩,⟨![⟨(7912680237081,7940377929995),(11746938280382,11775630015377)⟩,⟨(7912680237081,7940377929995),(11746938280382,11775630015377)⟩,⟨(10848976183236,10862378933554),(15187501822094,15283968576683)⟩],![⟨(9099676113054,9131528788385),(10654819301934,10680843551362)⟩,⟨(9099676113054,9131528788385),(10654819301934,10680843551362)⟩,⟨(10326211715156,10338968645858),(11789479184222,11864362651465)⟩],⟨(52852796953055,53087848922218),(99976617518618,100591993239369)⟩⟩]
  eps := ![![(1367/20000:ℚ),(1367/20000:ℚ),(2333/100000:ℚ)],![(1367/20000:ℚ),(2333/100000:ℚ),(1367/20000:ℚ)],![(793/2000:ℚ),(4023/100000:ℚ),(4023/100000:ℚ)],![(2333/100000:ℚ),(6241/100000:ℚ),(6241/100000:ℚ)],![(4023/100000:ℚ),(31609/100000:ℚ),(4023/100000:ℚ)],![(4023/100000:ℚ),(4023/100000:ℚ),(31609/100000:ℚ)],![(1711/25000:ℚ),(317/5000:ℚ),(317/5000:ℚ)]]

private def path84 : Fin 1 → TransverseBlockModel := ![path84_0]

private def cell84 : TransverseTaylorCell 1 where
  path := path84
  rounded := ![![8517643558,4010101157,2561209490,1078278362,2823106829,-296637034,1634867122],![4010101157,8517643558,1188239706,-1931504157,926342367,-556588761,-1634867123],![2561209490,1188239706,6268443780,408415661,3142657092,3277879152,6398130848],![1078278362,-1931504157,408415661,10458197606,5320054305,7910497815,8440306001],![2823106829,926342367,3142657092,5320054305,10668604644,2766401371,10798291711],![-296637034,-556588761,3277879152,7910497815,2766401371,10774008163,8756116558],![1634867122,-1634867123,6398130848,8440306001,10798291711,8756116558,17196422560]]

private theorem cell84_valid : (cell84).ShiftValid P K 123538410 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial84 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-279/400:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-279/400:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩],![⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(163/200:ℚ),(169/200:ℚ)⟩,⟨(-3/5:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial84_matches : ∀ a b, spatial84 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 84) M) D a b := by
  decide +kernel

private theorem cell84_path_matches : ∀ (j : Fin 1) (r : Fin 7) (l : Fin 3),
    ((cell84).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial84 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed84_slack : SeedSlack 84 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial84 a b).Contains (Y a b) := by
    rw [spatial84_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell84) (P:=P) (K:=K)
    (by norm_num) cell84_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell84_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((1:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((1:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

private def path85_0 : TransverseBlockModel where
  bounds := ![![⟨(-159/250:ℚ),(-29/50:ℚ)⟩,⟨(819/1000:ℚ),(419/500:ℚ)⟩,⟨(819/1000:ℚ),(419/500:ℚ)⟩],![⟨(819/1000:ℚ),(419/500:ℚ)⟩,⟨(-1233/2000:ℚ),(-569/1000:ℚ)⟩,⟨(4/5:ℚ),(41/50:ℚ)⟩],![⟨(183/1000:ℚ),(499/2000:ℚ)⟩,⟨(81/400:ℚ),(269/1000:ℚ)⟩,⟨(1619/1000:ℚ),(1657/1000:ℚ)⟩],![⟨(819/1000:ℚ),(419/500:ℚ)⟩,⟨(4/5:ℚ),(41/50:ℚ)⟩,⟨(-1233/2000:ℚ),(-569/1000:ℚ)⟩],![⟨(183/1000:ℚ),(499/2000:ℚ)⟩,⟨(1619/1000:ℚ),(1657/1000:ℚ)⟩,⟨(81/400:ℚ),(269/1000:ℚ)⟩],![⟨(819/500:ℚ),(419/250:ℚ)⟩,⟨(367/2000:ℚ),(1/4:ℚ)⟩,⟨(367/2000:ℚ),(1/4:ℚ)⟩],![⟨(501/500:ℚ),(87/80:ℚ)⟩,⟨(401/400:ℚ),(136/125:ℚ)⟩,⟨(401/400:ℚ),(136/125:ℚ)⟩]]
  powers := ![⟨![⟨(1612440799078,1656961351908),(2195742143132,2245993430594)⟩,⟨(5122725334410,5174124515384),(5531812641060,5580913116438)⟩,⟨(5122725334410,5174124515384),(5531812641060,5580913116438)⟩],![⟨(4793224729722,4925568822555),(5428340807160,5552572659787)⟩,⟨(7637184234639,7713812394256),(7877336995490,7947256390140)⟩,⟨(7637184234639,7713812394256),(7877336995490,7947256390140)⟩],⟨(13353294760329,13363590518154),(16448372707909,16470203259172)⟩⟩,⟨![⟨(5122725334410,5174124515384),(5531812641060,5580913116438)⟩,⟨(1512258702602,1555501660676),(1978225615490,2026651932120)⟩,⟨(4735343155294,4788472052853),(5143709173321,5195001925550)⟩],![⟨(7637184234639,7713812394256),(7877336995490,7947256390140)⟩,⟨(4670910648915,4804475093280),(5204867273239,5332280723256)⟩,⟨(7398973680148,7481987582582),(7649775689057,7726058782793)⟩],⟨(12434978153781,12442202887014),(15208271371939,15225274830748)⟩⟩,⟨![⟨(33822924065,36820407966),(95540243178,102407747762)⟩,⟨(47481435700,51428350007),(122933469301,131275150245)⟩,⟨(49035950829490,50231592088289),(52937603622523,54291320287264)⟩],![⟨(1009971156680,1099477678177),(1534776859205,1645097774879)⟩,⟨(1157907287346,1254158817392),(1698891243933,1814169929162)⟩,⟨(18707721818495,19163871310573),(19280543005505,19773583690875)⟩],⟨(148937240466567,150013258389533),(177819989872973,179189305370951)⟩⟩,⟨![⟨(5122725334410,5174124515384),(5531812641060,5580913116438)⟩,⟨(4735343155294,4788472052853),(5143709173321,5195001925550)⟩,⟨(1512258702602,1555501660676),(1978225615490,2026651932120)⟩],![⟨(7637184234639,7713812394256),(7877336995490,7947256390140)⟩,⟨(7398973680148,7481987582582),(7649775689057,7726058782793)⟩,⟨(4670910648915,4804475093280),(5204867273239,5332280723256)⟩],⟨(12434978153781,12442202887014),(15208271371939,15225274830748)⟩⟩,⟨![⟨(33822924065,36820407966),(95540243178,102407747762)⟩,⟨(49035950829490,50231592088289),(52937603622523,54291320287264)⟩,⟨(47481435700,51428350007),(122933469301,131275150245)⟩],![⟨(1009971156680,1099477678177),(1534776859205,1645097774879)⟩,⟨(18707721818495,19163871310573),(19280543005505,19773583690875)⟩,⟨(1157907287346,1254158817392),(1698891243933,1814169929162)⟩],⟨(148937240466567,150013258389533),(177819989872973,179189305370951)⟩⟩,⟨![⟨(50960755928513,52233792126500),(54967280037308,56405044720035)⟩,⟨(34133500570,37153439616),(96183157291,103086555531)⟩,⟨(34133500570,37153439616),(96183157291,103086555531)⟩],![⟨(18993634069553,19468108658115),(19568440612275,20080287165158)⟩,⟨(1013698240298,1103384526254),(1538930516680,1649384888468)⟩,⟨(1013698240298,1103384526254),(1538930516680,1649384888468)⟩],⟨(158907512379140,160083206035383),(189518985623974,191010825284142)⟩⟩,⟨![⟨(10066151931578,10067157591731),(13189142986503,13244575393371)⟩,⟨(10082737444500,10083996292455),(13209164682696,13264986107009)⟩,⟨(10082737444500,10083996292455),(13209164682696,13264986107009)⟩],![⟨(10026007796362,10027009445910),(11152135700042,11199006806391)⟩,⟨(10032512180397,10033764757637),(11158801804018,11205958473293)⟩,⟨(10032512180397,10033764757637),(11158801804018,11205958473293)⟩],⟨(65362497258076,65690366872734),(104114672465708,104766842701346)⟩⟩]
  eps := ![![(119/3125:ℚ),(119/3125:ℚ),(37/2500:ℚ)],![(1699/50000:ℚ),(48/3125:ℚ),(3493/100000:ℚ)],![(18011/100000:ℚ),(1483/50000:ℚ),(1477/50000:ℚ)],![(48/3125:ℚ),(1699/50000:ℚ),(3493/100000:ℚ)],![(1483/50000:ℚ),(18011/100000:ℚ),(1477/50000:ℚ)],![(2933/100000:ℚ),(2933/100000:ℚ),(4697/25000:ℚ)],![(1181/25000:ℚ),(1181/25000:ℚ),(4723/100000:ℚ)]]

private def path85_1 : TransverseBlockModel where
  bounds := ![![⟨(-657/1000:ℚ),(-1177/2000:ℚ)⟩,⟨(409/500:ℚ),(107/125:ℚ)⟩,⟨(409/500:ℚ),(107/125:ℚ)⟩],![⟨(409/500:ℚ),(107/125:ℚ)⟩,⟨(-309/500:ℚ),(-279/500:ℚ)⟩,⟨(39/50:ℚ),(819/1000:ℚ)⟩],![⟨(161/1000:ℚ),(259/1000:ℚ)⟩,⟨(1/5:ℚ),(149/500:ℚ)⟩,⟨(799/500:ℚ),(837/500:ℚ)⟩],![⟨(409/500:ℚ),(107/125:ℚ)⟩,⟨(39/50:ℚ),(819/1000:ℚ)⟩,⟨(-309/500:ℚ),(-279/500:ℚ)⟩],![⟨(161/1000:ℚ),(259/1000:ℚ)⟩,⟨(799/500:ℚ),(837/500:ℚ)⟩,⟨(1/5:ℚ),(149/500:ℚ)⟩],![⟨(409/250:ℚ),(214/125:ℚ)⟩,⟨(81/500:ℚ),(13/50:ℚ)⟩,⟨(81/500:ℚ),(13/50:ℚ)⟩],![⟨(979/1000:ℚ),(223/200:ℚ)⟩,⟨(49/50:ℚ),(279/250:ℚ)⟩,⟨(49/50:ℚ),(279/250:ℚ)⟩]]
  powers := ![⟨![⟨(1692975468097,1738454552726),(2448183620783,2500148008078)⟩,⟨(5101801619236,5153305653057),(5940009118524,5986368175406)⟩,⟨(5101801619236,5153305653057),(5940009118524,5986368175406)⟩],![⟨(4888298644142,5019614987413),(5671699971003,5792085717972)⟩,⟨(7624598160036,7701570490755),(8106615641274,8169884072034)⟩,⟨(7624598160036,7701570490755),(8106615641274,8169884072034)⟩],⟨(13427309142113,13437859933212),(18726522031344,18757860032264)⟩⟩,⟨![⟨(5101801619236,5153305653057),(5940009118524,5986368175406)⟩,⟨(1416526052638,1458454404920),(1994395986592,2042969898923)⟩,⟨(4350277078782,4404657955873),(5122725334410,5174124515384)⟩],![⟨(7624598160036,7701570490755),(8106615641274,8169884072034)⟩,⟨(4549421425209,4684081669427),(5221970828208,5349152970019)⟩,⟨(7150356802732,7239740229902),(7637184234639,7713812394256)⟩],⟨(11518232340068,11522572329439),(16025205448551,16045359716060)⟩⟩,⟨![⟨(22022503348,24128225936),(108281486621,115848181642)⟩,⟨(45546025553,49362709019),(173230550159,184040613135)⟩,⟨(46968139517130,48081963693160),(54751118669968,56179875153762)⟩],![⟨(849600839057,930837002225),(1614190107815,1726989484956)⟩,⟨(1138650638849,1234067725442),(1950706614115,2072436074201)⟩,⟨(18392882967417,18829060297980),(19538089278131,20047945011043)⟩],⟨(138385123785215,139357610031854),(188772801378385,190256766830667)⟩⟩,⟨![⟨(5101801619236,5153305653057),(5940009118524,5986368175406)⟩,⟨(4350277078782,4404657955873),(5122725334410,5174124515384)⟩,⟨(1416526052638,1458454404920),(1994395986592,2042969898923)⟩],![⟨(7624598160036,7701570490755),(8106615641274,8169884072034)⟩,⟨(7150356802732,7239740229902),(7637184234639,7713812394256)⟩,⟨(4549421425209,4684081669427),(5221970828208,5349152970019)⟩],⟨(11518232340068,11522572329439),(16025205448551,16045359716060)⟩⟩,⟨![⟨(22022503348,24128225936),(108281486621,115848181642)⟩,⟨(46968139517130,48081963693160),(54751118669968,56179875153762)⟩,⟨(45546025553,49362709019),(173230550159,184040613135)⟩],![⟨(849600839057,930837002225),(1614190107815,1726989484956)⟩,⟨(18392882967417,18829060297980),(19538089278131,20047945011043)⟩,⟨(1138650638849,1234067725442),(1950706614115,2072436074201)⟩],⟨(138385123785215,139357610031854),(188772801378385,190256766830667)⟩⟩,⟨![⟨(50755707720141,52020443778189),(58960669883002,60567213987124)⟩,⟨(22484089154,24626321674),(109688403567,117330804448)⟩,⟨(22484089154,24626321674),(109688403567,117330804448)⟩],![⟨(18963490967346,19436025227832),(20116614265915,20664746234362)⟩,⟨(856732554312,938360069831),(1622609520243,1735662787674)⟩,⟨(856732554312,938360069831),(1622609520243,1735662787674)⟩],⟨(157702702412580,158866259612926),(213935745084348,215689441205560)⟩⟩,⟨![⟨(9313695123501,9323583893434),(14322111892767,14400275659933)⟩,⟨(9345603543631,9355048637897),(14364543941873,14443586674128)⟩,⟨(9345603543631,9355048637897),(14364543941873,14443586674128)⟩],![⟨(9717546644500,9727864201796),(11520128611287,11583000390061)⟩,⟨(9730949129145,9740783671280),(11533561957927,11597026851312)⟩,⟨(9730949129145,9740783671280),(11533561957927,11597026851312)⟩],⟨(57404065080714,57672053632720),(120195170641964,120994375425050)⟩⟩]
  eps := ![![(2631/50000:ℚ),(2631/50000:ℚ),(2931/100000:ℚ)],![(4937/100000:ℚ),(3037/100000:ℚ),(1281/25000:ℚ)],![(13051/50000:ℚ),(4971/100000:ℚ),(2467/50000:ℚ)],![(3037/100000:ℚ),(4937/100000:ℚ),(1281/25000:ℚ)],![(4971/100000:ℚ),(13051/50000:ℚ),(2467/50000:ℚ)],![(2431/50000:ℚ),(2431/50000:ℚ),(14221/50000:ℚ)],![(937/12500:ℚ),(937/12500:ℚ),(1873/25000:ℚ)]]

private def path85_2 : TransverseBlockModel where
  bounds := ![![⟨(-339/500:ℚ),(-597/1000:ℚ)⟩,⟨(817/1000:ℚ),(437/500:ℚ)⟩,⟨(817/1000:ℚ),(437/500:ℚ)⟩],![⟨(817/1000:ℚ),(437/500:ℚ)⟩,⟨(-1239/2000:ℚ),(-547/1000:ℚ)⟩,⟨(19/25:ℚ),(409/500:ℚ)⟩],![⟨(139/1000:ℚ),(537/2000:ℚ)⟩,⟨(79/400:ℚ),(327/1000:ℚ)⟩,⟨(1577/1000:ℚ),(1691/1000:ℚ)⟩],![⟨(817/1000:ℚ),(437/500:ℚ)⟩,⟨(19/25:ℚ),(409/500:ℚ)⟩,⟨(-1239/2000:ℚ),(-547/1000:ℚ)⟩],![⟨(139/1000:ℚ),(537/2000:ℚ)⟩,⟨(1577/1000:ℚ),(1691/1000:ℚ)⟩,⟨(79/400:ℚ),(327/1000:ℚ)⟩],![⟨(817/500:ℚ),(437/250:ℚ)⟩,⟨(281/2000:ℚ),(27/100:ℚ)⟩,⟨(281/2000:ℚ),(27/100:ℚ)⟩],![⟨(239/250:ℚ),(457/400:ℚ)⟩,⟨(383/400:ℚ),(143/125:ℚ)⟩,⟨(383/400:ℚ),(143/125:ℚ)⟩]]
  powers := ![⟨![⟨(1776290566175,1822700416124),(2720316742573,2773690440716)⟩,⟨(5080937928714,5132545245652),(6368883419455,6411914575219)⟩,⟨(5080937928714,5132545245652),(6368883419455,6411914575219)⟩],![⟨(4983854409333,5114069555266),(5917797318536,6033906859311)⟩,⟨(7612017469522,7689333076128),(8337588063318,8393920708621)⟩,⟨(7612017469522,7689333076128),(8337588063318,8393920708621)⟩],⟨(13507059865767,13517886677093),(21262258842681,21305050121760)⟩⟩,⟨![⟨(5080937928714,5132545245652),(6368883419455,6411914575219)⟩,⟨(1325127122726,1365709017261),(2010658855136,2059379215902)⟩,⟨(3987728058751,4042824179898),(5101801619236,5153305653057)⟩],![⟨(7612017469522,7689333076128),(8337588063318,8393920708621)⟩,⟨(4428767592978,4564398187421),(5239088919081,5366037506883)⟩,⟨(6903961320554,6999349341928),(7624598160036,7701570490755)⟩],⟨(10677389482150,10679254866642),(16902203321262,16925863981062)⟩⟩,⟨![⟨(13461689862,14857606120),(122169661796,130471650730)⟩,⟨(43666640919,47355609416),(236447633335,250038902386)⟩,⟨(44961893024251,45997705956291),(56607490855271,58114042337691)⟩],![⟨(696738774551,768987429156),(1694629614099,1809787469923)⟩,⟨(1119478055967,1214051835659),(2211258249276,2338363796398)⟩,⟨(18079282932584,18495785748726),(19796421397893,20323283259338)⟩],⟨(128467507095025,129344659762338),(200341827739723,201948751302052)⟩⟩,⟨![⟨(5080937928714,5132545245652),(6368883419455,6411914575219)⟩,⟨(3987728058751,4042824179898),(5101801619236,5153305653057)⟩,⟨(1325127122726,1365709017261),(2010658855136,2059379215902)⟩],![⟨(7612017469522,7689333076128),(8337588063318,8393920708621)⟩,⟨(6903961320554,6999349341928),(7624598160036,7701570490755)⟩,⟨(4428767592978,4564398187421),(5239088919081,5366037506883)⟩],⟨(10677389482150,10679254866642),(16902203321262,16925863981062)⟩⟩,⟨![⟨(13461689862,14857606120),(122169661796,130471650730)⟩,⟨(44961893024251,45997705956291),(56607490855271,58114042337691)⟩,⟨(43666640919,47355609416),(236447633335,250038902386)⟩],![⟨(696738774551,768987429156),(1694629614099,1809787469923)⟩,⟨(18079282932584,18495785748726),(19796421397893,20323283259338)⟩,⟨(1119478055967,1214051835659),(2211258249276,2338363796398)⟩],⟨(128467507095025,129344659762338),(200341827739723,201948751302052)⟩⟩,⟨![⟨(50551235243382,51807707470348),(63151942464990,64940224371404)⟩,⟨(13954545182,15393304842),(124471123596,132892484760)⟩,⟨(13954545182,15393304842),(124471123596,132892484760)⟩],![⟨(18933358918042,19403955522245),(20668257172953,21253522944629)⟩,⟨(706908229789,779792801043),(1707422820272,1822942177762)⟩,⟨(706908229789,779792801043),(1707422820272,1822942177762)⟩],⟨(156537453870897,157689296701013),(240891468372042,242942956206260)⟩⟩,⟨![⟨(8600702767964,8620075000767),(15521206924549,15624937875991)⟩,⟨(8645993841386,8664788824968),(15588555757610,15693766329016)⟩,⟨(8645993841386,8664788824968),(15588555757610,15693766329016)⟩],![⟨(9410618213928,9431814701212),(11890854674563,11970323344419)⟩,⟨(9430557264838,9451057761624),(11911153783200,11991544764579)⟩,⟨(9430557264838,9451057761624),(11911153783200,11991544764579)⟩],⟨(50251514220090,50468208340482),(138269125744374,139240485622568)⟩⟩]
  eps := ![![(417/6250:ℚ),(417/6250:ℚ),(136/3125:ℚ)],![(1293/20000:ℚ),(227/5000:ℚ),(6793/100000:ℚ)],![(16951/50000:ℚ),(6987/100000:ℚ),(3453/50000:ℚ)],![(227/5000:ℚ),(1293/20000:ℚ),(6793/100000:ℚ)],![(6987/100000:ℚ),(16951/50000:ℚ),(3453/50000:ℚ)],![(3379/50000:ℚ),(3379/50000:ℚ),(38637/100000:ℚ)],![(2051/20000:ℚ),(2051/20000:ℚ),(1281/12500:ℚ)]]

private def path85_3 : TransverseBlockModel where
  bounds := ![![⟨(-699/1000:ℚ),(-1211/2000:ℚ)⟩,⟨(102/125:ℚ),(223/250:ℚ)⟩,⟨(102/125:ℚ),(223/250:ℚ)⟩],![⟨(102/125:ℚ),(223/250:ℚ)⟩,⟨(-621/1000:ℚ),(-67/125:ℚ)⟩,⟨(37/50:ℚ),(817/1000:ℚ)⟩],![⟨(117/1000:ℚ),(139/500:ℚ)⟩,⟨(39/200:ℚ),(89/250:ℚ)⟩,⟨(389/250:ℚ),(427/250:ℚ)⟩],![⟨(102/125:ℚ),(223/250:ℚ)⟩,⟨(37/50:ℚ),(817/1000:ℚ)⟩,⟨(-621/1000:ℚ),(-67/125:ℚ)⟩],![⟨(117/1000:ℚ),(139/500:ℚ)⟩,⟨(389/250:ℚ),(427/250:ℚ)⟩,⟨(39/200:ℚ),(89/250:ℚ)⟩],![⟨(204/125:ℚ),(223/125:ℚ)⟩,⟨(119/1000:ℚ),(7/25:ℚ)⟩,⟨(119/1000:ℚ),(7/25:ℚ)⟩],![⟨(933/1000:ℚ),(117/100:ℚ)⟩,⟨(187/200:ℚ),(293/250:ℚ)⟩,⟨(187/200:ℚ),(293/250:ℚ)⟩]]
  powers := ![⟨![⟨(1862440444085,1909750738676),(3012995886470,3067430135790)⟩,⟨(5060134163803,5111843200289),(6819024678061,6858103253636)⟩,⟨(5060134163803,5111843200289),(6819024678061,6858103253636)⟩],![⟨(5079887554521,5208928446780),(6166577404612,6277985791657)⟩,⟨(7599442167380,7677100154220),(8570231502320,8619345921941)⟩,⟨(7599442167380,7677100154220),(8570231502320,8619345921941)⟩],⟨(13592691551410,13603816139082),(24078245815236,24134703492091)⟩⟩,⟨![⟨(5060134163803,5111843200289),(6819024678061,6858103253636)⟩,⟨(1237946982210,1277155582348),(2027014524339,2075880171404)⟩,⟨(3646920205756,3702240906811),(5080937928714,5132545245652)⟩],![⟨(7599442167380,7677100154220),(8570231502320,8619345921941)⟩,⟨(4308960034985,4445434612202),(5256221522971,5382934313010)⟩,⟨(6659825065298,6760848989793),(7612017469522,7689333076128)⟩],⟨(9906600830192,9906847940229),(17843035495000,17870593054846)⟩⟩,⟨![⟨(7558274087,8414209942),(137261919012,146334870151)⟩,⟨(41842338452,45406101697),(314309489467,330967228576)⟩,⟨(43016161675170,43977661828105),(58507286831508,60094448274345)⟩],![⟨(552142164402,614669438261),(1776071619141,1893469154675)⟩,⟨(1100390228887,1194111813163),(2480033214468,2611469736889)⟩,⟨(17766933239259,18164060931772),(20055533826046,20599592040469)⟩],⟨(119151523834587,119941001328987),(212563501298245,214302273257393)⟩⟩,⟨![⟨(5060134163803,5111843200289),(6819024678061,6858103253636)⟩,⟨(3646920205756,3702240906811),(5080937928714,5132545245652)⟩,⟨(1237946982210,1277155582348),(2027014524339,2075880171404)⟩],![⟨(7599442167380,7677100154220),(8570231502320,8619345921941)⟩,⟨(6659825065298,6760848989793),(7612017469522,7689333076128)⟩,⟨(4308960034985,4445434612202),(5256221522971,5382934313010)⟩],⟨(9906600830192,9906847940229),(17843035495000,17870593054846)⟩⟩,⟨![⟨(7558274087,8414209942),(137261919012,146334870151)⟩,⟨(43016161675170,43977661828105),(58507286831508,60094448274345)⟩,⟨(41842338452,45406101697),(314309489467,330967228576)⟩],![⟨(552142164402,614669438261),(1776071619141,1893469154675)⟩,⟨(17766933239259,18164060931772),(20055533826046,20599592040469)⟩,⟨(1100390228887,1194111813163),(2480033214468,2611469736889)⟩],⟨(119151523834587,119941001328987),(212563501298245,214302273257393)⟩⟩,⟨![⟨(50347337583429,51595582193103),(67546524054831,69530082971021)⟩,⟨(7999858781,8898257569),(140598084846,149837839872)⟩,⟨(7999858781,8898257569),(140598084846,149837839872)⟩],![⟨(18903237931109,19371899552270),(21223319156965,21846559279741)⟩,⟨(564921882795,628363644320),(1793342918977,1911196937130)⟩,⟨(564921882795,628363644320),(1793342918977,1911196937130)⟩],⟨(155405731341185,156546219192728),(270589675053002,272978650041343)⟩⟩,⟨![⟨(7926902319251,7954436594028),(16788556004172,16920867973059)⟩,⟨(7983970000269,8010844762527),(16883446988573,17017960023666)⟩,⟨(7983970000269,8010844762527),(16883446988573,17017960023666)⟩],![⟨(9106263627973,9137894440973),(12264267663212,12360923349448)⟩,⟨(9132626040515,9163367282480),(12291528576754,12389457087201)⟩,⟨(9132626040515,9163367282480),(12291528576754,12389457087201)⟩],⟨(43850112409467,44023211413884),(158525977652687,159697825311758)⟩⟩]
  eps := ![![(4019/50000:ℚ),(4019/50000:ℚ),(359/6250:ℚ)],![(7983/100000:ℚ),(1209/20000:ℚ),(8499/100000:ℚ)],![(41407/100000:ℚ),(9011/100000:ℚ),(8873/100000:ℚ)],![(1209/20000:ℚ),(7983/100000:ℚ),(8499/100000:ℚ)],![(9011/100000:ℚ),(41407/100000:ℚ),(8873/100000:ℚ)],![(8621/100000:ℚ),(8621/100000:ℚ),(2471/5000:ℚ)],![(13001/100000:ℚ),(13001/100000:ℚ),(3247/25000:ℚ)]]

private def path85_4 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-307/500:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(102/125:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(102/125:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(307/200:ℚ),(69/40:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(163/100:ℚ),(91/50:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩],![⟨(91/100:ℚ),(479/400:ℚ)⟩,⟨(73/80:ℚ),(6/5:ℚ)⟩,⟨(73/80:ℚ),(6/5:ℚ)⟩]]
  powers := ![⟨![⟨(1951479724133,1999657538682),(3327084745096,3382184058556)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩],![⟨(5176393712754,5304187680190),(6417987548411,6524274804313)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩],⟨(13684353232272,13695798163619),(27198577724249,27271207419019)⟩⟩,⟨![⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(1154871506596,1192684846013),(2043463297672,2092473053985)⟩,⟨(3327084745096,3382184058556),(5060134163803,5111843200289)⟩],![⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(4190010001259,4327201255371),(5273368617082,5399843367646)⟩,⟨(6417987548411,6524274804313),(7599442167380,7677100154220)⟩],⟨(9199313815792,9201354817682),(18851674405928,18883557080728)⟩⟩,⟨![⟨(3761612696,4231437179),(153616120929,163495160437)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩,⟨(41129899979402,42020679639431),(60451074963387,62121721607144)⟩],![⟨(416799190812,468857304983),(1858493712580,1978013283157)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩,⟨(17455845676623,17833899410894),(20315421117709,20876865064364)⟩],⟨(110405813698496,111114765011851),(225476287342508,227356419292716)⟩⟩,⟨![⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(3327084745096,3382184058556),(5060134163803,5111843200289)⟩,⟨(1154871506596,1192684846013),(2043463297672,2092473053985)⟩],![⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(6417987548411,6524274804313),(7599442167380,7677100154220)⟩,⟨(4190010001259,4327201255371),(5273368617082,5399843367646)⟩],⟨(9199313815792,9201354817682),(18851674405928,18883557080728)⟩⟩,⟨![⟨(3761612696,4231437179),(153616120929,163495160437)⟩,⟨(41129899979402,42020679639431),(60451074963387,62121721607144)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩],![⟨(416799190812,468857304983),(1858493712580,1978013283157)⟩,⟨(17455845676623,17833899410894),(20315421117709,20876865064364)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩],⟨(110405813698496,111114765011851),(225476287342508,227356419292716)⟩⟩,⟨![⟨(50144013825807,51384066937011),(72149874557729,74342840345699)⟩,⟨(4103604170,4610151865),(158136926218,168233853596)⟩,⟨(4103604170,4610151865),(158136926218,168233853596)⟩],![⟨(18873128016035,19339857328847),(21781751768423,22443799162451)⟩,⟨(431674337532,484960090881),(1880343950292,2000402539770)⟩,⟨(431674337532,484960090881),(1880343950292,2000402539770)⟩],⟨(154301873455455,155431307276789),(303245540958184,306015742762274)⟩⟩,⟨![⟨(7291026290962,7325488563291),(18126302477630,18290391393840)⟩,⟨(7358344642081,7392111028827),(18251481054629,18418623661622)⟩,⟨(7358344642081,7392111028827),(18251481054629,18418623661622)⟩],![⟨(8804523959622,8846140035371),(12640323204749,12754750123188)⟩,⟨(8837193790453,8877746403545),(12674639621270,12790710876127)⟩,⟨(8837193790453,8877746403545),(12674639621270,12790710876127)⟩],⟨(38136368373701,38272668681925),(181167958438696,182572131425760)⟩⟩]
  eps := ![![(9363/100000:ℚ),(9363/100000:ℚ),(711/10000:ℚ)],![(949/10000:ℚ),(7553/100000:ℚ),(2561/25000:ℚ)],![(24309/50000:ℚ),(2209/20000:ℚ),(10833/100000:ℚ)],![(7553/100000:ℚ),(949/10000:ℚ),(2561/25000:ℚ)],![(2209/20000:ℚ),(24309/50000:ℚ),(10833/100000:ℚ)],![(10453/100000:ℚ),(10453/100000:ℚ),(30421/50000:ℚ)],![(15733/100000:ℚ),(15733/100000:ℚ),(3143/20000:ℚ)]]

private def path85 : Fin 5 → TransverseBlockModel := ![path85_0,path85_1,path85_2,path85_3,path85_4]

private def cell85 : TransverseTaylorCell 5 where
  path := path85
  rounded := ![![190145849247,93562899317,65054149106,43384625247,61324005012,2498824139,26412513996],![93562899317,187125798635,24168347997,-19170699720,37410315155,4997648278,-32412666877],![65054149106,24168347997,140482879390,7648596668,73455262355,80307276573,149275448546],![43384625247,-19170699720,7648596668,235224279395,123608099490,175048676579,193864011417],![61324005012,37410315155,73455262355,123608099490,243554301760,54639927517,247935619121],![2498824139,4997648278,80307276573,175048676579,54639927517,255355953153,200716025636],![26412513996,-32412666877,149275448546,193864011417,247935619121,200716025636,389630399879]]

private theorem path85_0_valid : path85_0.Valid P K := by
  decide +kernel

private theorem path85_1_valid : path85_1.Valid P K := by
  decide +kernel

private theorem path85_2_valid : path85_2.Valid P K := by
  decide +kernel

private theorem path85_3_valid : path85_3.Valid P K := by
  decide +kernel

private theorem path85_4_valid : path85_4.Valid P K := by
  decide +kernel

private theorem cell85_round0 : ∀ (b : Fin 7), 0≤b →
    |transverseScale*(cell85).matrix K 0 b-((cell85).rounded 0 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_round1 : ∀ (b : Fin 7), 1≤b →
    |transverseScale*(cell85).matrix K 1 b-((cell85).rounded 1 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_round2 : ∀ (b : Fin 7), 2≤b →
    |transverseScale*(cell85).matrix K 2 b-((cell85).rounded 2 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_round3 : ∀ (b : Fin 7), 3≤b →
    |transverseScale*(cell85).matrix K 3 b-((cell85).rounded 3 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_round4 : ∀ (b : Fin 7), 4≤b →
    |transverseScale*(cell85).matrix K 4 b-((cell85).rounded 4 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_round5 : ∀ (b : Fin 7), 5≤b →
    |transverseScale*(cell85).matrix K 5 b-((cell85).rounded 5 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_round6 : ∀ (b : Fin 7), 6≤b →
    |transverseScale*(cell85).matrix K 6 b-((cell85).rounded 6 b:ℚ)|≤1 := by
  decide +kernel

private theorem cell85_valid : (cell85).ShiftValid P K 3088460257 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact path85_0_valid
    · exact path85_1_valid
    · exact path85_2_valid
    · exact path85_3_valid
    · exact path85_4_valid
  · decide +kernel
  · decide +kernel
  · intro a
    fin_cases a
    · exact cell85_round0
    · exact cell85_round1
    · exact cell85_round2
    · exact cell85_round3
    · exact cell85_round4
    · exact cell85_round5
    · exact cell85_round6
  · decide +kernel

private def spatial85 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial85_matches : ∀ a b, spatial85 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 85) M) D a b := by
  decide +kernel

private theorem cell85_path_matches : ∀ (j : Fin 5) (r : Fin 7) (l : Fin 3),
    ((cell85).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial85 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed85_slack : SeedSlack 85 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial85 a b).Contains (Y a b) := by
    rw [spatial85_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell85) (P:=P) (K:=K)
    (by norm_num) cell85_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell85_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((5:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((5:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

private def path86_0 : TransverseBlockModel where
  bounds := ![![⟨(-13/20:ℚ),(-29/50:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-247/400:ℚ),(-337/600:ℚ)⟩,⟨(59/75:ℚ),(41/50:ℚ)⟩],![⟨(101/600:ℚ),(307/1200:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩,⟨(321/200:ℚ),(247/150:ℚ)⟩],![⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(491/600:ℚ),(17/20:ℚ)⟩,⟨(-247/400:ℚ),(-337/600:ℚ)⟩],![⟨(101/600:ℚ),(307/1200:ℚ)⟩,⟨(491/300:ℚ),(1007/600:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩],![⟨(491/300:ℚ),(1007/600:ℚ)⟩,⟨(241/1200:ℚ),(173/600:ℚ)⟩,⟨(203/1200:ℚ),(77/300:ℚ)⟩],![⟨(74/75:ℚ),(1301/1200:ℚ)⟩,⟨(1223/1200:ℚ),(67/60:ℚ)⟩,⟨(79/80:ℚ),(217/200:ℚ)⟩]]
  powers := ![⟨![⟨(1612440799078,1656961351908),(2361890420643,2413315359280)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩],![⟨(4793224729722,4925568822555),(5590273184955,5711989016045)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩],⟨(13300000079834,13310112877892),(17939597034814,17967562184220)⟩⟩,⟨![⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(1447949712899,1490320058041),(1988995600364,2037520440869)⟩,⟨(4476092024290,4530117526569),(5143709173321,5195001925550)⟩],![⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(4589825539046,4724134410749),(5216268026985,5343527521167)⟩,⟨(7232984095557,7320284713286),(7649775689057,7726058782793)⟩],⟨(11815093648925,11820347140342),(15774885374549,15794062079476)⟩⟩,⟨![⟨(25566419660,27948686822),(103909770013,111239371674)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩,⟨(47650517463433,48791185792711),(51855973395260,53165398758788)⟩],![⟨(902255766881,986327541954),(1587603781686,1699590395742)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩,⟨(18497692166586,18940493897658),(19124381671447,19607295187149)⟩],⟨(141830328723605,142836387079873),(171866322821718,173174072946274)⟩⟩,⟨![⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(5108769516663,5160238774253),(5801675059253,5849011225358)⟩,⟨(1447949712899,1490320058041),(1988995600364,2037520440869)⟩],![⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(7628792920217,7705650626682),(8030000082012,8095517266930)⟩,⟨(4589825539046,4724134410749),(5216268026985,5343527521167)⟩],⟨(12987700352829,12996752585489),(17136423848006,17161041834948)⟩⟩,⟨![⟨(25566419660,27948686822),(103909770013,111239371674)⟩,⟨(50823993107567,52091491839913),(55220219237639,56668541811575)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩],![⟨(902255766881,986327541954),(1587603781686,1699590395742)⟩,⟨(18973537440449,19446718180165),(19603864236885,20118036753814)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩],⟨(158203847576249,159372449981255),(191418212129481,192930129258063)⟩⟩,⟨![⟨(50823993107567,52091491839913),(55220219237639,56668541811575)⟩,⟨(46184890507,50044704425),(155112842560,165064246628)⟩,⟨(25992889032,28407879243),(105047984927,112439589786)⟩],![⟨(18973537440449,19446718180165),(19603864236885,20118036753814)⟩,⟨(1145060214730,1240756432733),(1865769765849,1985469904956)⟩,⟨(908290912390,992679902622),(1594589078022,1706790872092)⟩],⟨(158206097142421,159374722204245),(191425058592873,192937048190221)⟩⟩,⟨![⟨(9560289173513,9566707724981),(13056205187128,13109066580065)⟩,⟨(10646557310862,10656668513389),(14392880601502,14472511397660)⟩,⟨(9587365832577,9593397598525),(13089351670282,13142852167302)⟩],![⟨(9820421220053,9827014418009),(11107718516924,11152690962190)⟩,⟨(10249879842967,10259614314679),(11542519528939,11606380269899)⟩,⟨(9831620145569,9837805580927),(11118818977070,11164265257110)⟩],⟨(63765751258055,64081387063322),(108369103753663,109059564345664)⟩⟩]
  eps := ![![(1271/25000:ℚ),(1271/25000:ℚ),(49/2000:ℚ)],![(177/4000:ℚ),(1281/50000:ℚ),(4607/100000:ℚ)],![(23437/100000:ℚ),(1843/50000:ℚ),(1831/50000:ℚ)],![(49/2000:ℚ),(177/4000:ℚ),(177/4000:ℚ)],![(1809/50000:ℚ),(23437/100000:ℚ),(899/25000:ℚ)],![(899/25000:ℚ),(1809/50000:ℚ),(5849/25000:ℚ)],![(669/12500:ℚ),(2717/50000:ℚ),(107/2000:ℚ)]]

private def path86_1 : TransverseBlockModel where
  bounds := ![![⟨(-137/200:ℚ),(-713/1200:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-31/50:ℚ),(-163/300:ℚ)⟩,⟨(113/150:ℚ),(491/600:ℚ)⟩],![⟨(79/600:ℚ),(163/600:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩,⟨(157/100:ℚ),(124/75:ℚ)⟩],![⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(49/60:ℚ),(22/25:ℚ)⟩,⟨(-31/50:ℚ),(-163/300:ℚ)⟩],![⟨(79/600:ℚ),(163/600:ℚ)⟩,⟨(49/30:ℚ),(103/60:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩],![⟨(49/30:ℚ),(103/60:ℚ)⟩,⟨(59/300:ℚ),(101/300:ℚ)⟩,⟨(2/15:ℚ),(41/150:ℚ)⟩],![⟨(569/600:ℚ),(133/120:ℚ)⟩,⟨(76/75:ℚ),(88/75:ℚ)⟩,⟨(19/20:ℚ),(111/100:ℚ)⟩]]
  powers := ![⟨![⟨(1748206580879,1794309417524),(2815551104236,2869319342118)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩],![⟨(4951949226776,5082539575059),(6000428588070,6115018044898)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩],⟨(13426583719670,13437132005857),(22168622390333,22215709321599)⟩⟩,⟨![⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(1295603973977,1335730842058),(2016100418705,2064869338099)⟩,⟨(3871747867609,3926971131283),(5108769516663,5160238774253)⟩],![⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(4388737162032,4524663170805),(5244798175614,5371668413367)⟩,⟨(6822329628100,6919637438628),(7628792920217,7705650626682)⟩],⟨(10412997474337,10414120697975),(17237933305666,17262968859192)⟩⟩,⟨![⟨(11226491890,12424252672),(127063784393,135618822170)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩,⟨(44306643718675,45317280051860),(52552017301732,53889904371143)⟩],![⟨(647578445938,716668957102),(1721666693588,1837584251596)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩,⟨(17975026864649,18385037953614),(19225097380478,19714536426099)⟩],⟨(125296910410540,126144012852567),(176580939293026,177937397241980)⟩⟩,⟨![⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(5073996686898,5125638083779),(6516538293980,6558323242534)⟩,⟨(1295603973977,1335730842058),(2016100418705,2064869338099)⟩],![⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(7607825103222,7685254936111),(8414951309375,8468909145834)⟩,⟨(4388737162032,4524663170805),(5244798175614,5371668413367)⟩],⟨(12571262759979,12578932107317),(20308894911951,20347279545086)⟩⟩,⟨![⟨(11226491890,12424252672),(127063784393,135618822170)⟩,⟨(50483205533363,51736931202169),(59492704930151,61122064378818)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩],![⟨(647578445938,716668957102),(1721666693588,1837584251596)⟩,⟨(18923317359444,19393268672201),(20187928904565,20740826822863)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩],⟨(156318721122229,157468367606030),(218319217562993,220120745312166)⟩⟩,⟨![⟨(50483205533363,51736931202169),(59492704930151,61122064378818)⟩,⟨(43052466321,46699421197),(260687615050,275270957119)⟩,⟨(11709673008,12950836806),(129694094748,138383902028)⟩],![⟨(18923317359444,19393268672201),(20187928904565,20740826822863)⟩,⟨(1113105995131,1207396698538),(2299959352478,2428623286008)⟩,⟨(658669106769,728484570270),(1735941184927,1852253298991)⟩],⟨(156321257318507,157470929264124),(218335865973158,220137575841732)⟩⟩,⟨![⟨(8371810776179,8394046154422),(14041461167544,14113860577495)⟩,⟨(10446785686314,10453706480012),(16946914910868,17082904748610)⟩,⟨(8421201860086,8442827138335),(14111261175696,14185086189308)⟩],![⟨(9308878708135,9333602921883),(11430665431208,11489603274121)⟩,⟨(10173678927548,10180418793295),(12309710275521,12408489050999)⟩,⟨(9330971590123,9354933117268),(11453016131560,11512934168743)⟩],⟨(54768117010886,55016906525482),(130229449795115,131123393120252)⟩⟩]
  eps := ![![(7431/100000:ℚ),(7431/100000:ℚ),(4819/100000:ℚ)],![(1743/25000:ℚ),(5067/100000:ℚ),(1847/25000:ℚ)],![(36437/100000:ℚ),(6459/100000:ℚ),(797/12500:ℚ)],![(4819/100000:ℚ),(1743/25000:ℚ),(1743/25000:ℚ)],![(389/6250:ℚ),(36437/100000:ℚ),(6147/100000:ℚ)],![(6147/100000:ℚ),(3111/50000:ℚ),(36317/100000:ℚ)],![(8707/100000:ℚ),(561/6250:ℚ),(87/1000:ℚ)]]

private def path86_2 : TransverseBlockModel where
  bounds := ![![⟨(-18/25:ℚ),(-73/120:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(49/60:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(307/200:ℚ),(83/50:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩],![⟨(19/200:ℚ),(23/80:ℚ)⟩,⟨(163/100:ℚ),(351/200:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩],![⟨(163/100:ℚ),(351/200:ℚ)⟩,⟨(77/400:ℚ),(77/200:ℚ)⟩,⟨(39/400:ℚ),(29/100:ℚ)⟩],![⟨(91/100:ℚ),(453/400:ℚ)⟩,⟨(403/400:ℚ),(123/100:ℚ)⟩,⟨(73/80:ℚ),(227/200:ℚ)⟩]]
  powers := ![⟨![⟨(1891796454247,1939399710478),(3327084745096,3382184058556)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩],![⟨(5112003929663,5240637236041),(6417987548411,6524274804313)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩],⟨(13569346281823,13580389545019),(27198577724249,27271207419019)⟩⟩,⟨![⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(1154871506596,1192684846013),(2043463297672,2092473053985)⟩,⟨(3327084745096,3382184058556),(5073996686898,5125638083779)⟩],![⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(4190010001259,4327201255371),(5273368617082,5399843367646)⟩,⟨(6417987548411,6524274804313),(7607825103222,7685254936111)⟩],⟨(9199313815792,9201354817682),(18882057075211,18914072314065)⟩⟩,⟨![⟨(3761612696,4231437179),(153616120929,163495160437)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩,⟨(41129899979402,42020679639431),(53254546477813,54621307885159)⟩],![⟨(416799190812,468857304983),(1858493712580,1978013283157)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩,⟨(17455845676623,17833899410894),(19325934997028,19821929120758)⟩],⟨(110405813698496,111114765011851),(181646334355560,183055501646823)⟩⟩,⟨![⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(5039390225503,5091199424118),(7291026290962,7325488563291)⟩,⟨(1154871506596,1192684846013),(2043463297672,2092473053985)⟩],![⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(7586872257901,7664871728883),(8804523959622,8846140035371)⟩,⟨(4190010001259,4327201255371),(5273368617082,5399843367646)⟩],⟨(12182391317806,12188802607164),(23980492831292,24036460686654)⟩⟩,⟨![⟨(3761612696,4231437179),(153616120929,163495160437)⟩,⟨(50144013825807,51384066937011),(63990351924946,65815525718592)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩],![⟨(416799190812,468857304983),(1858493712580,1978013283157)⟩,⟨(18873128016035,19339857328847),(20775919651608,21368503735715)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩],⟨(154487926499358,155619221970030),(248472625620074,250609372272501)⟩⟩,⟨![⟨(50144013825807,51384066937011),(63990351924946,65815525718592)⟩,⟨(40072178973,43513239960),(408595372575,428568658249)⟩,⟨(4103604170,4610151865),(158136926218,168233853596)⟩],![⟨(18873128016035,19339857328847),(20775919651608,21368503735715)⟩,⟨(1081387862363,1174248337545),(2756588784459,2891338561293)⟩,⟨(431674337532,484960090881),(1880343950292,2000402539770)⟩],⟨(154489712930870,155621026279525),(248502714381259,250639800671218)⟩⟩,⟨![⟨(7291026290962,7325488563291),(15077387451234,15171481987059)⟩,⟨(10249641629131,10253471618250),(19800988327048,20007006964705)⟩,⟨(7358344642081,7392111028827),(15187501822094,15283968576683)⟩],![⟨(8804523959622,8846140035371),(11755731923051,11829096764418)⟩,⟨(10097609496155,10101382675345),(13088101214256,13224275870649)⟩,⟨(8837193790453,8877746403545),(11789479184222,11864362651465)⟩],⟨(47022862101975,47217275917711),(155925113000189,157070809249574)⟩⟩]
  eps := ![![(4829/50000:ℚ),(4829/50000:ℚ),(711/10000:ℚ)],![(949/10000:ℚ),(3789/50000:ℚ),(5137/50000:ℚ)],![(24309/50000:ℚ),(9291/100000:ℚ),(2277/25000:ℚ)],![(711/10000:ℚ),(949/10000:ℚ),(949/10000:ℚ)],![(2197/25000:ℚ),(24309/50000:ℚ),(4313/50000:ℚ)],![(4313/50000:ℚ),(549/6250:ℚ),(12099/25000:ℚ)],![(12001/100000:ℚ),(12563/100000:ℚ),(2997/25000:ℚ)]]

private def path86 : Fin 3 → TransverseBlockModel := ![path86_0,path86_1,path86_2]

private def cell86 : TransverseTaylorCell 3 where
  path := path86
  rounded := ![![66711776941,32566557706,22263169482,13237710381,22237035479,-260314878,12166544642],![32566557706,64376260317,9873453866,-8593137671,12968332218,-19757259,-9826719664],![22263169482,9873453866,43607674814,-700649870,21107853477,24171614079,47660026755],![13237710381,-8593137671,-700649870,81043127445,41095563214,60586117775,65753713571],![22237035479,12968332218,21107853477,41095563214,82080579190,17336340787,84906701317],![-260314878,-19757259,24171614079,60586117775,17336340787,87861443863,68104763795],![12166544642,-9826719664,47660026755,65753713571,84906701317,68104763795,135113541286]]

private theorem cell86_valid : (cell86).ShiftValid P K 1111845692 := by
  refine TransverseTaylorCell.shiftValid_of_upper_rounding ?_ ?_ ?_ ?_ ?_ <;> decide +kernel

private def spatial86 : Fin 3 → Fin 3 → RatInterval := ![![⟨(-18/25:ℚ),(-249/400:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩,⟨(18/25:ℚ),(163/200:ℚ)⟩],![⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(163/200:ℚ),(91/100:ℚ)⟩,⟨(-249/400:ℚ),(-21/40:ℚ)⟩]]

private theorem spatial86_matches : ∀ a b, spatial86 a b =
    transverseDiagMeanContractBox (transverseMeanContractBox (seedBox 86) M) D a b := by
  decide +kernel

private theorem cell86_path_matches : ∀ (j : Fin 3) (r : Fin 7) (l : Fin 3),
    ((cell86).path j).bounds r l =
      transverseCoupledDiagonalPathBlocks spatial86 D M (transverseMeshInterval j) r l := by
  decide +kernel

theorem seed86_slack : SeedSlack 86 := by
  intro p k hp hk Y hY hM hD hBox
  have hp₂ : 2<p := (by norm_num [P] : (2:ℝ)<P.lo).trans_le hp.1
  have hLeaf (a b : Fin 3) : (spatial86 a b).Contains (Y a b) := by
    rw [spatial86_matches]
    exact transverseDiagMeanContractBox_contains (transverseMeanContractBox_contains hY hM) hD a b
  apply TransverseTaylorCell.sound_shifted (c:=cell86) (P:=P) (K:=K)
    (by norm_num) cell86_valid hp hk hp₂ (by norm_num) (by norm_num) (by norm_num) hBox
  · exact (seamTransverseSquares_le_box hBox).trans (by norm_num : _≤((13227/160000:ℚ):ℝ))
  · norm_num [P,budget,transverseScale]
  · intro t ht r
    exact block_rows_not_zero (by norm_num) (by norm_num) (by norm_num) (orbit_line_mem_box hBox ht) r
  · intro j t ht r l
    rw [cell86_path_matches]
    have ht' : (transverseMeshInterval j).Contains t := by
      simpa [transverseMeshInterval,RatInterval.Contains,Rat.cast_div] using ht
    have left : (0:ℝ)≤(j.val:ℝ)/((3:ℕ):ℝ) := by positivity
    have right : ((j.val+1:ℕ):ℝ)/((3:ℕ):ℝ)≤1 := (div_le_one (by norm_num)).2
      (by exact_mod_cast Nat.succ_le_of_lt j.isLt)
    exact transverseCoupledDiagonalPathBlocks_contains hLeaf hM hD ht'
      (left.trans ht.1) (ht.2.trans right) r l

end HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band0Slice1
end
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.Threshold HlawkaSchatten.MiddlePrimal
open HlawkaSchatten.MiddlePrimal.HlawkaSeam330Band0Slice1

private theorem seamPublicOrbit (Y : Triple) : orbitAverage Y=(fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6) := by
  funext i j
  exact orbitAverage_apply Y i j

private theorem seamPublicSeed_iff (code : Fin 512) (Y : Triple) :
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if (code.val:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) ↔
    (∀ i j,(seamTransverseGridCell ((21/40:ℚ)) ((18/25:ℚ)) ((18/25:ℚ)) ((91/100:ℚ)) code i j).Contains (Y i j)) := by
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

theorem solution (r : Fin 5) (p k : ℝ) (Y : Fin 3 → Fin 3 → ℝ) :
    ((33/10:ℚ):ℝ)≤p → p≤((67/20:ℚ):ℝ) → ((1199/1000:ℚ):ℝ)≤k → k≤((6089/5000:ℚ):ℝ) →
    (∀ i j, if i=j then -((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤-((21/40:ℚ):ℝ)
      else ((18/25:ℚ):ℝ)≤Y i j ∧ Y i j≤((91/100:ℚ):ℝ)) → (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6=((41/50:ℚ):ℝ) →
    (((-123/200:ℚ):ℝ)≤(Y 0 0+Y 1 1+Y 2 2)/3 ∧ (Y 0 0+Y 1 1+Y 2 2)/3≤((-29/50:ℚ):ℝ)) →
    (∀ (i j : Fin 3),
      let lo : ℚ := if i=j then -(18/25:ℚ) else (18/25:ℚ)
      let hi : ℚ := if i=j then -(21/40:ℚ) else (91/100:ℚ)
      let mid := (lo+hi)/2
      if ((17006656871647 >>> (9*r.val)) % 512:ℕ).testBit (8-(i.val*3+j.val))
        then (mid:ℝ)≤Y i j ∧ Y i j≤(hi:ℝ)
        else (lo:ℝ)≤Y i j ∧ Y i j≤(mid:ℝ)) →
    tripleDeficit p k (fun i j => if j=i then (Y 0 0+Y 1 1+Y 2 2)/3 else (Y 0 1+Y 0 2+Y 1 0+Y 1 2+Y 2 0+Y 2 1)/6)-((3/2500:ℚ):ℝ)≤tripleDeficit p k Y := by
  intro hp0 hp1 hk0 hk1 hb hm hd hSeed
  have hp : P.Contains p := ⟨hp0,hp1⟩
  have hk : K.Contains k := ⟨hk0,hk1⟩
  have hmean : M.Contains (averageOffDiagonal Y) := ⟨le_of_eq hm.symm,le_of_eq hm⟩
  rw [←seamPublicOrbit Y]
  fin_cases r
  · have hs : ∀ a b,(seedBox 82 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 82) Y).mp hSeed
    exact seed82_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 83 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 83) Y).mp hSeed
    exact seed83_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 84 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 84) Y).mp hSeed
    exact seed84_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 85 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 85) Y).mp hSeed
    exact seed85_slack hp hk hs hmean hd hb
  · have hs : ∀ a b,(seedBox 86 a b).Contains (Y a b) :=
      (seamPublicSeed_iff (middleHessianRepresentative 86) Y).mp hSeed
    exact seed86_slack hp hk hs hmean hd hb

#print axioms solution
