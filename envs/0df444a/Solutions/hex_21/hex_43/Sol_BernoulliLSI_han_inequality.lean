-- Prove2me | solution 1 for BernoulliLSI.han_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:30:05.554936+00:00
-- url     : https://prove2.me/submissions/0854491f-d149-4f59-a005-a64d3165444c

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
import Theorems.hex_ca.hex_51.Thm_BernoulliLSI_bernoulli_integral_succ_split
import Theorems.hex_b7.hex_aa.Thm_BernoulliLSI_twoPointEntropyCoord_nonneg
import Theorems.hex_28.hex_56.Thm_BernoulliLSI_entropy_chain_rule_succ
import Theorems.hex_34.hex_1d.Thm_BernoulliLSI_jensenGap_self
import Theorems.hex_d4.hex_f5.Thm_BernoulliLSI_avg_twoPointEntropyCoord_last
import Theorems.hex_9e.hex_77.Thm_BernoulliLSI_twoPointEntropyCoord_castSucc_eq_slice
import Theorems.hex_44.hex_26.Thm_BernoulliLSI_condMeanLast_eq_condMeanSqrt_sq
import Theorems.hex_b2.hex_12.Thm_BernoulliLSI_twoPointEntropyCoord_condMeanSqrt_le
import Theorems.hex_f9.hex_c2.Thm_GaussianPoincare_compactlySupportedSqMulLogToBCF_apply
import Theorems.hex_28.hex_7f.Thm_LogSobolev_entropy_const
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
attribute [local simp] GaussianPoincare.compactlySupportedSqMulLogToBCF_apply
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero


attribute [local simp] BernoulliLSI.jensenGap_self

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
namespace BernoulliLSI
theorem _root_.solution {n : ℕ} (h : (Fin n → Bool) → ℝ) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (h ε)^2) ≤
    ∑ j : Fin n, ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform n) := by
  -- Proof by induction on n
  induction n with
  | zero =>
    -- For n = 0, both sides are 0
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    -- LHS: entropy of constant function = 0
    have hconst : ∀ ε₁ ε₂ : Fin 0 → Bool, ε₁ = ε₂ := fun ε₁ ε₂ => by
      ext i; exact Fin.elim0 i
    have hval : ∃ c, ∀ ε, (h ε)^2 = c := ⟨(h default)^2, fun ε => by rw [hconst ε default]⟩
    obtain ⟨c, hc⟩ := hval
    simp only [hc]
    exact le_of_eq (LogSobolev.entropy_const (bernoulliUniform 0) c)
  | succ n ih =>
    -- For n+1, use chain rule decomposition
    -- Ent_{n+1}(h²) = E[twoPointEntropyLast (h²)] + Ent_n(condMeanLast (h²))

    -- Define the squared function
    set f := fun ε => (h ε)^2

    -- Step 1: Apply chain rule
    have hchain := entropy_chain_rule_succ f

    -- Step 2: Relate first term to twoPointEntropyCoord at last
    -- E[twoPointEntropyLast f] = E[twoPointEntropyCoord (last n) h]
    have hfirst : ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) =
        ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) := by
      rw [bernoulli_integral_succ_split]
      congr 1
      ext ε'
      rw [← avg_twoPointEntropyCoord_last h ε']

    -- Step 3: Relate condMeanLast f to (condMeanSqrt h)²
    have hcond_eq : condMeanLast f = fun ε' => (condMeanSqrt h ε')^2 := by
      ext ε'
      exact condMeanLast_eq_condMeanSqrt_sq h ε'

    -- Step 4: Apply IH to condMeanSqrt h (no nonnegativity hypothesis needed)
    have hih := ih (condMeanSqrt h)

    -- Step 5: Use convexity bound
    -- twoPointEntropyCoord j (condMeanSqrt h) ≤ (twoPointEntropyCoord j hT + ... hF)/2
    have hconv_bound : ∀ j : Fin n,
        ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n) ≤
        ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
      intro j
      -- Pointwise bound from joint convexity
      have hpw : ∀ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ≤
          (twoPointEntropyCoord j (sliceTrue h) ε' +
           twoPointEntropyCoord j (sliceFalse h) ε') / 2 :=
        twoPointEntropyCoord_condMeanSqrt_le j h
      -- Integrate
      calc ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n)
          ≤ ∫ ε', (twoPointEntropyCoord j (sliceTrue h) ε' +
                   twoPointEntropyCoord j (sliceFalse h) ε') / 2 ∂(bernoulliUniform n) := by
            apply integral_mono_of_nonneg
            · apply Eventually.of_forall; intro ε'
              exact twoPointEntropyCoord_nonneg j (condMeanSqrt h) ε'
            · exact Integrable.of_finite
            · exact Eventually.of_forall hpw
        _ = (∫ ε', twoPointEntropyCoord j (sliceTrue h) ε' ∂(bernoulliUniform n) +
             ∫ ε', twoPointEntropyCoord j (sliceFalse h) ε' ∂(bernoulliUniform n)) / 2 := by
            rw [integral_div, integral_add (Integrable.of_finite) (Integrable.of_finite)]
        _ = ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
            rw [bernoulli_integral_succ_split]
            -- Goal: (∫ sliceTrue + ∫ sliceFalse) / 2 = ∫ (castSucc true + castSucc false) / 2
            -- First simplify LHS
            have h_sliceTrue : ∫ ε', twoPointEntropyCoord j (sliceTrue h) ε' ∂(bernoulliUniform n) =
                ∫ ε', twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' true) ∂(bernoulliUniform n) := by
              apply integral_congr_ae
              filter_upwards with ε'
              rw [twoPointEntropyCoord_castSucc_eq_slice j h ε' true]
              simp only [ite_true]
            have h_sliceFalse : ∫ ε', twoPointEntropyCoord j (sliceFalse h) ε' ∂(bernoulliUniform n) =
                ∫ ε', twoPointEntropyCoord (Fin.castSucc j) h (Fin.snoc ε' false) ∂(bernoulliUniform n) := by
              apply integral_congr_ae
              filter_upwards with ε'
              rw [twoPointEntropyCoord_castSucc_eq_slice j h ε' false]
              simp only [Bool.false_eq_true, ↓reduceIte]
            rw [h_sliceTrue, h_sliceFalse]
            rw [← integral_add Integrable.of_finite Integrable.of_finite]
            rw [integral_div]

    -- Step 6: Sum over j < n
    have hsum_bound : ∑ j : Fin n, ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n) ≤
        ∑ j : Fin n, ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
      apply Finset.sum_le_sum
      intro j _
      exact hconv_bound j

    -- Step 7: Combine everything
    calc LogSobolev.entropy (bernoulliUniform (n + 1)) f
        = ∫ ε', twoPointEntropyLast f ε' ∂(bernoulliUniform n) +
          LogSobolev.entropy (bernoulliUniform n) (condMeanLast f) := hchain
      _ = ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) +
          LogSobolev.entropy (bernoulliUniform n) (fun ε' => (condMeanSqrt h ε')^2) := by
          rw [hfirst, hcond_eq]
      _ ≤ ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) +
          ∑ j : Fin n, ∫ ε', twoPointEntropyCoord j (condMeanSqrt h) ε' ∂(bernoulliUniform n) := by
          exact add_le_add_right hih _
      _ ≤ ∫ ε, twoPointEntropyCoord (Fin.last n) h ε ∂(bernoulliUniform (n+1)) +
          ∑ j : Fin n, ∫ ε, twoPointEntropyCoord (Fin.castSucc j) h ε ∂(bernoulliUniform (n+1)) := by
          exact add_le_add_right hsum_bound _
      _ = ∑ j : Fin (n+1), ∫ ε, twoPointEntropyCoord j h ε ∂(bernoulliUniform (n+1)) := by
          -- Split sum over Fin (n+1) into castSucc terms plus last term
          rw [Fin.sum_univ_castSucc]
          ring
end BernoulliLSI
