-- Prove2me | solution 1 for GlobalTheory.T.translate_into_smaller_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:34:08.107364+00:00
-- url     : https://prove2.me/submissions/42ac7f40-c74f-4b2b-ab2c-b89d2406e195

import Mathlib
import Definitions.hex_4e.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslateIntoSmallerOpen
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_0c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TranslateIntoSmallerOpenStatement
import Theorems.hex_2a.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_BT_Transl_translates_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GroundTheory.PAdicHodge
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U U' : Γ.G.left.Opens), Γ.IsFinOpenSub U → Γ.IsFinOpenSub U' → U' ≤ U → ∀ g ∈ U, ∃ (σ : 𝟙_ (Over (Spec (CommRingCat.of R))) ⟶ Γ.G) (t : T), toUnit (genPt R) ≫ σ = Γ.pt t ∧ ((toUnit Γ.G ≫ σ) * 𝟙 Γ.G).left g ∈ U' := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.Transl.translates_cover | exact GlobalTheory.CompanionTheory.Ar.BT.Transl.translates_cover | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.Transl.translates_cover <;> assumption)
end _root_.GlobalTheory.T
