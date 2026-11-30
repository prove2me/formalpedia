-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SecTheta.exists_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:34:22.936845+00:00
-- url     : https://prove2.me/submissions/f027d02a-bf89-4584-9732-7a2d5918690e

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_e6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowThetaFunctions
import Definitions.hex_5a.hex_70.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsThetaBasisOfFactor
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_05.hex_64.Thm_GlobalTheory_top_le_preimage_comp
import Theorems.hex_51.hex_a2.Thm_P2M_GlobalTheory_valAt__appLE_1af07a5a9e22


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SecTheta
variable {X Y : Scheme.{0}}
namespace GlobalTheory.CompanionTheory.Ar.SecTheta
theorem _root_.solution (m : Y ⟶ X) [IsOpenImmersion m] (W : Y.Opens) (f : Γ(Y, W)) :
    ∃ (U : X.Opens) (f' : Γ(X, U)), ∀ y : Sp ℂ ⟶ Y,
      (⊤ ≤ y ⁻¹ᵁ W ↔ ⊤ ≤ (y ≫ m) ⁻¹ᵁ U) ∧ (⊤ ≤ y ⁻¹ᵁ W → valAt' y W f = valAt' (y ≫ m) U f') := by
  have e : W ≤ m ⁻¹ᵁ (m ''ᵁ W) := by rw [Scheme.Hom.preimage_image_eq]
  refine ⟨m ''ᵁ W, (m.appIso W).inv.hom f, fun y => ⟨?_, fun h => ?_⟩⟩
  · rw [GlobalTheory.top_le_preimage_comp, Scheme.Hom.preimage_image_eq]
  · rw [← GlobalTheory.valAt'_appLE y m _ W e _ h]
    congr 1
    have := Scheme.Hom.appIso_inv_appLE m e
    change f = ((m.appIso W).inv ≫ m.appLE _ W e).hom f
    rw [this]
    have h2 : (homOfLE (le_refl W)).op = 𝟙 _ := rfl
    erw [h2]
    simp
end GlobalTheory.CompanionTheory.Ar.SecTheta
