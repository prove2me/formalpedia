-- Prove2me | solution 1 for GlobalTheory.FGDepth.DepthAdd.derivAt0_mul_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:07:33.652491+00:00
-- url     : https://prove2.me/submissions/5b914630-297a-4317-987a-f5c094d6cf0e

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_c3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupExpTwoSidedInverseUnique
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_c0.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupDifferentialOperatorDepthEqIInfMonomiStatement
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Theorems.hex_14.hex_64.Thm_GlobalTheory_FGDepth_DepthAdd_mfact_add_of_disjoint
import Theorems.hex_ec.hex_8e.Thm_GlobalTheory_FGDepth_DepthAdd_derivAt0_monomial
import Theorems.hex_4f.hex_27.Thm_GlobalTheory_FGDepth_DepthAdd_derivAt0_sum
import Theorems.hex_b6.hex_73.Thm_GlobalTheory_FGDepth_DepthAdd_coeff_mul_split

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FGDepth
open GlobalTheory.FGDepth.DepthAdd
noncomputable section
variable {C : Type} [Field C] {σ : Type}
namespace GlobalTheory.FGDepth.DepthAdd
theorem _root_.solution {T : Set σ} (P Q : MvPolynomial σ C) (A B : MvPowerSeries σ C)
    (hP : ∀ α ∈ P.support, ∀ y ∈ α.support, y ∈ T)
    (hQ : ∀ α ∈ Q.support, ∀ y ∈ α.support, y ∉ T)
    (hA : SuppIn T A) (hB : SuppIn Tᶜ B) :
    derivAt0 (P * Q) (A * B) = derivAt0 P A * derivAt0 Q B := by
  classical
  have hPQ : P * Q = ∑ α₁ ∈ P.support, ∑ α₂ ∈ Q.support,
      MvPolynomial.monomial (α₁ + α₂) (P.coeff α₁ * Q.coeff α₂) := by
    conv_lhs => rw [P.as_sum, Q.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [MvPolynomial.monomial_mul]
  rw [hPQ, derivAt0_sum]
  simp_rw [derivAt0_sum, derivAt0_monomial]
  unfold derivAt0
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun α₁ h₁ => Finset.sum_congr rfl fun α₂ h₂ => ?_
  have hd : Disjoint α₁.support α₂.support :=
    Finset.disjoint_left.2 fun y y₁ y₂ => hQ α₂ h₂ y y₂ (hP α₁ h₁ y y₁)
  rw [mfact_add_of_disjoint hd, coeff_mul_split hA hB (hP α₁ h₁) (hQ α₂ h₂)]
  ring
end GlobalTheory.FGDepth.DepthAdd
