-- Prove2me | solution 1 for GlobalTheory.SW.UnAct.herm_lact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:21:19.280343+00:00
-- url     : https://prove2.me/submissions/0452f239-5802-4b03-9dda-50b5ede4d932

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiableOnDetHMat
import Definitions.hex_12.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HMatMulVecPerCrd
import Definitions.hex_2c.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_PeriodsLactSymplectic
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_12.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_EqOfSiegelThetaSeriesRationalEq
import Definitions.hex_68.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalSchwartzBruhatAlgebraIntegralLinearStatement
import Definitions.hex_1e.hex_29.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SymplecticSiegelActionMemUpperHalfSpaceAndCocyclStatement
import Definitions.hex_31.hex_63.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsWeilOfSymplecticStatement
import Definitions.hex_d8.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CanonicalThetaExponentSymplecticInvariantStatement
import Definitions.hex_be.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LactMulFrame
import Definitions.hex_b3.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionPreservesThetaAndInnerProduct
import Theorems.hex_41.hex_ad.Thm_GlobalTheory_SW_periods_lact_symplectic
import Theorems.hex_57.hex_6b.Thm_GlobalTheory_T_symplecticSiegelAction_mem_upperHalfSpace_and_cocycle
import Theorems.hex_d9.hex_d2.Thm_GlobalTheory_ThFr_imInv_eq
import Theorems.hex_dc.hex_31.Thm_GlobalTheory_ThFr_imInv_isSymm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.UnAct
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
namespace GlobalTheory.SW.UnAct
theorem _root_.solution (hs : IsSympl X bas) {γ : GL (Fin r) E} (hγ : IsUn X γ) {x : Frame X.Ψ r}
    (hx : x ∈ X.dom) (u v : Fin g → ℂ) :
    (hMat X bas idx (lact γ x) *ᵥ u) ⬝ᵥ imInv X bas idx (lact γ x) *ᵥ
        star (hMat X bas idx (lact γ x) *ᵥ v) =
      (hMat X bas idx x *ᵥ u) ⬝ᵥ imInv X bas idx x *ᵥ star (hMat X bas idx x *ᵥ v) := by
  obtain ⟨σ, hσ, h⟩ := periods_lact_symplectic E r X g bas idx 0 hs Even.zero γ hγ
  obtain ⟨hx', hτ, h1, h2⟩ := h x hx
  obtain ⟨hd, -, -, h3, -⟩ := GlobalTheory.T.symplecticSiegelAction_mem_upperHalfSpace_and_cocycle _ σ hσ _ hτ
  have h4 : imInv X bas idx x = (spDen σ (tauMat X bas idx x))⁻¹ * imInv X bas idx (lact γ x) *
      ((spDen σ (tauMat X bas idx x))⁻¹)ᴴ := by
    rw [← (imInv_isSymm idx hs hx).eq, ← (imInv_isSymm idx hs hx').eq, imInv_eq, imInv_eq, ← h3, h1,
      Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul, transpose_mul,
      ← transpose_nonsing_inv (spDen _ _), transpose_transpose, conjTranspose_nonsing_inv,
      transpose_nonsing_inv (Matrix.map (spDen _ _) _)]
    rfl
  rw [h4, h2, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, mulVec_transpose, star_vecMul,
    ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ (spDen _ _)⁻¹]
end GlobalTheory.SW.UnAct
