-- Prove2me | Definitions.hex_11.hex_f1.Def_SLT_LeastSquares_L1Regression_L1CoveringBound
-- name    : SLT_LeastSquares_L1Regression_L1CoveringBound
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:54:46.562021+00:00
-- url     : https://prove2.me/theorems/11f15862-1a57-55ea-8d30-ac5a3aab7d2e
-- title:
--   L1 Covering Bound
-- statement:
--   Definitions and structural lemmas for L1 Covering Bound, from Yuanhe Zhang, Jason D. Lee, Fanghui Liu and contributors (YuanheZ/lean-stat-learning-theory; see pinned Apache-2.0 LICENSE and source headers)'s pinned Statistical learning theory in Lean 4 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/LeastSquares/L1Regression/L1CoveringBound.lean

import Definitions.hex_6a.hex_5a.Def_SLT_LeastSquares_L1Regression_L1LocalizedBall
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Theorems.hex_cd.hex_77.Thm_LeastSquares_EmpiricalSpace_ofFun_toFun
import Theorems.hex_33.hex_5c.Thm_LeastSquares_EmpiricalSpace_toFun_ofFun
import Theorems.hex_f3.hex_ad.Thm_LeastSquares_RegressionModel_response_apply
attribute [local simp] LeastSquares.EmpiricalSpace.ofFun_toFun
attribute [local simp] LeastSquares.EmpiricalSpace.toFun_ofFun
attribute [local simp] LeastSquares.RegressionModel.response_apply


set_option autoImplicit false
open MeasureTheory Finset BigOperators Real ProbabilityTheory Metric Set
open scoped NNReal ENNReal
namespace LeastSquares
variable {n d : ℕ}
noncomputable def empColumn (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    EmpiricalSpace n :=
  fun i => (x i) j
noncomputable def scaledSignedColumn (x : Fin n → EuclideanSpace ℝ (Fin d))
    (R : ℝ) (j : Fin d) (sign : Bool) : EmpiricalSpace n :=
  fun i => R * (if sign then 1 else -1) / Real.sqrt n * empColumn x j i
noncomputable def maureyVec (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    Option (Fin d × Bool) → EmpiricalSpace n
  | none => 0
  | some (j, b) => scaledSignedColumn x R j b
@[simp]
lemma maureyVec_none (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    maureyVec x R none = 0 := rfl
noncomputable def maureyAvg (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) (k : ℕ)
    (f : Fin k → Option (Fin d × Bool)) : EmpiricalSpace n :=
  fun i => (1 / k : ℝ) * ∑ l : Fin k, maureyVec x R (f l) i
noncomputable def maureyNet (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) (k : ℕ) :
    Finset (EmpiricalSpace n) := by
  classical
  exact Finset.univ.image (maureyAvg x R k)
def l1BallImage (x : Fin n → EuclideanSpace ℝ (Fin d)) (R : ℝ) : Set (EmpiricalSpace n) :=
  {v | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
       v = fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)}
instance instMeasurableSpaceOptionFinProdBool (d : ℕ) : MeasurableSpace (Option (Fin d × Bool)) := ⊤
instance instMeasurableSingletonClassOptionFinProdBool (d : ℕ) :
    MeasurableSingletonClass (Option (Fin d × Bool)) :=
  ⟨fun _ => trivial⟩
noncomputable def maureyPMF (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hθ : l1norm θ ≤ R) :
    PMF (Option (Fin d × Bool)) := by
  classical
  refine PMF.ofFintype (fun o : Option (Fin d × Bool) => ?_) ?_
  · cases o with
    | none => exact ENNReal.ofReal (1 - l1norm θ / R)
    | some jb =>
      let (j, b) := jb
      -- Only the correct sign gets the probability
      exact if b = decide (0 ≤ θ j) then ENNReal.ofReal (‖θ j‖ / R) else 0
  · -- sum to 1
    have hl1nonneg : 0 ≤ l1norm θ := Finset.sum_nonneg (fun i _ => norm_nonneg (θ i))
    have hR : 0 ≤ R := le_trans hl1nonneg hθ
    have hpos : 0 ≤ l1norm θ / R := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
        exact div_nonneg hl1nonneg (le_of_lt hRpos)
    have hle : l1norm θ / R ≤ 1 := by
      by_cases hR0 : R = 0
      · simp [hR0]
      · have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
        exact (div_le_one hRpos).2 hθ
    have hnonneg : 0 ≤ 1 - l1norm θ / R := by linarith
    -- Split sum: Option = none + some
    rw [Fintype.sum_option]
    by_cases hR0 : R = 0
    · -- R = 0 case: l1norm θ = 0
      have hl1zero : l1norm θ = 0 := by
        have : l1norm θ ≤ 0 := by simp only [hR0] at hθ; exact hθ
        linarith
      have hcoord_zero : ∀ j : Fin d, ‖θ j‖ = 0 := by
        intro j
        have hsum : ∑ i, ‖θ i‖ = 0 := hl1zero
        exact Finset.sum_eq_zero_iff_of_nonneg (fun i _ => norm_nonneg _) |>.1 hsum j (by simp)
      simp only [hR0, div_zero, sub_zero, ENNReal.ofReal_one]
      have hsum_zero' : ∑ jb : Fin d × Bool,
          (if jb.2 = decide (0 ≤ θ jb.1) then ENNReal.ofReal 0 else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro jb _
        simp only [ENNReal.ofReal_zero]
        split_ifs <;> rfl
      simp only [hsum_zero', add_zero]
    · -- R > 0 case
      have hRpos : 0 < R := lt_of_le_of_ne hR (fun h => hR0 h.symm)
      -- Sum over Option (Fin d × Bool) for some = sum over Fin d × Bool
      -- For each j, exactly one of (j, true) and (j, false) contributes |θ_j|/R
      have hsum_some : ∑ jb : Fin d × Bool,
          (if jb.2 = decide (0 ≤ θ jb.1) then ENNReal.ofReal (‖θ jb.1‖ / R) else 0) =
          ∑ j : Fin d, ENNReal.ofReal (‖θ j‖ / R) := by
        rw [Fintype.sum_prod_type]
        congr 1
        ext j
        simp only [Fintype.sum_bool, Bool.true_eq, Bool.false_eq]
        by_cases hj : 0 ≤ θ j
        · simp [hj]
        · simp [hj]
      rw [hsum_some]
      -- Convert to real calculation
      have hcoord_le : ∀ j : Fin d, ‖θ j‖ / R ≤ 1 := fun j => by
        have hjle : ‖θ j‖ ≤ l1norm θ := by
          simp only [l1norm]
          exact Finset.single_le_sum (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        exact (div_le_one hRpos).2 (le_trans hjle hθ)
      rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => div_nonneg (norm_nonneg _) (le_of_lt hRpos))]
      rw [← ENNReal.ofReal_add hnonneg (Finset.sum_nonneg (fun j _ =>
        div_nonneg (norm_nonneg _) (le_of_lt hRpos)))]
      have hsum_real : (1 - l1norm θ / R) + ∑ j, ‖θ j‖ / R = 1 := by
        have : ∑ j : Fin d, ‖θ j‖ / R = l1norm θ / R := by
          simp only [l1norm, Finset.sum_div]
        rw [this]
        ring
      rw [hsum_real, ENNReal.ofReal_one]
noncomputable def maureySign (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1
noncomputable def productPMFWeight (θ : EuclideanSpace ℝ (Fin d)) (R : ℝ) (hθ : l1norm θ ≤ R) (k : ℕ) :
    (Fin k → Option (Fin d × Bool)) → ℝ≥0∞ :=
  fun f => ∏ l : Fin k, (maureyPMF θ R hθ) (f l)
noncomputable def l1CoveringNumber (n d : ℕ) (R δ ε : ℝ) (θ_star : EuclideanSpace ℝ (Fin d))
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : WithTop ℕ :=
  coveringNumber ε (l1EmpiricalImage x '' (l1LocalizedBall d R δ θ_star x))
def l1LocalizedImage (x : Fin n → EuclideanSpace ℝ (Fin d)) (R δ : ℝ) :
    Set (EmpiricalSpace n) :=
  {v | ∃ θ : EuclideanSpace ℝ (Fin d), l1norm θ ≤ R ∧
       empiricalNorm n (fun i => @inner ℝ _ _ θ (x i)) ≤ δ ∧
       v = fun i => (1 / Real.sqrt n) * @inner ℝ _ _ θ (x i)}
end LeastSquares


