-- Prove2me | solution 1 for GlobalTheory.PositiveAmple.exists_sec_of_values
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:43:36.827604+00:00
-- url     : https://prove2.me/submissions/10177ff9-9e18-4837-842d-196d3221be0a

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_6c.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_UnimodularAndTangentOfIsAH
import Definitions.hex_29.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_EvalDivOfIsHomogeneous
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_a1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsThetaSeriesApplyNeZeroOfLargeForm
import Definitions.hex_99.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfLifting
import Definitions.hex_38.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HermFormSwapOfIsHermitian
import Definitions.hex_28.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIsMonHomOfComplementary
import Definitions.hex_59.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfHermFormPos
import Theorems.hex_b7.hex_09.Thm_GlobalTheory_PositiveAmple_ext_of_values
import Theorems.hex_54.hex_b3.Thm_GlobalTheory_PositiveAmple_exists_fn_of_values
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_top_le_preimage_inf
import Theorems.hex_5e.hex_d2.Thm_P2M_GlobalTheory_valAt__map_238ef0722272
import Theorems.hex_3f.hex_06.Thm_P2M_GlobalTheory_valAt__mul_dca2439ccec2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PositiveAmple
namespace GlobalTheory.PositiveAmple
theorem _root_.solution {X : Over (Sp ℂ)} [IsReduced X.left] [LocallyOfFiniteType X.hom] {M : LB X.left}
    {Z : Type} (ex : Z → (𝟙_ (Over (Sp ℂ)) ⟶ X)) (hex : Function.Surjective ex) (v : M.ι → Z → ℂ)
    (hv : ∀ i j z, ⊤ ≤ (ex z).left ⁻¹ᵁ (M.U i ⊓ M.U j) →
      v i z = valAt' (ex z).left (M.U i ⊓ M.U j) (M.g i j).val * v j z)
    (hreg : ∀ i z₀, ⊤ ≤ (ex z₀).left ⁻¹ᵁ M.U i → ∃ (W : X.left.Opens) (φ : Γ(X.left, W)), W ≤ M.U i ∧
      ⊤ ≤ (ex z₀).left ⁻¹ᵁ W ∧ ∀ z, ⊤ ≤ (ex z).left ⁻¹ᵁ W → valAt' (ex z).left W φ = v i z) :
    ∃ t : M.Sec, ∀ i z, ⊤ ≤ (ex z).left ⁻¹ᵁ M.U i → valAt' (ex z).left (M.U i) (t.f i) = v i z := by
  choose a ha using fun i => exists_fn_of_values ex hex (M.U i) (v i) (hreg i)
  refine ⟨⟨a, fun i j => ext_of_values ex hex _ _ _ fun z h => ?_⟩, ha⟩
  obtain ⟨hi, hj⟩ := (top_le_preimage_inf _ _ _).1 h
  rw [valAt'_mul, valAt'_map _ _ _ h, valAt'_map _ _ _ h, ha i z hi, ha j z hj]
  exact hv i j z h
end GlobalTheory.PositiveAmple
