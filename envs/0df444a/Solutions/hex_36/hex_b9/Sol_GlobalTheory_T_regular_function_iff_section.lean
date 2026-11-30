-- Prove2me | solution 1 for GlobalTheory.T.regular_function_iff_section
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:55:53.847046+00:00
-- url     : https://prove2.me/submissions/dd59406f-9768-43d9-95a9-fd7f45ea2c29

import Mathlib
import Definitions.hex_d5.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSection
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_cb.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionIffSectionStatement
import Theorems.hex_8a.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_BT_regularAt_forall_iff_exists_section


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens) (f : T → FractionRing R), (∀ g ∈ U, Γ.RegularAt f g) ↔ ∃ s : Γ(Γ.G.left, U), ∀ (t : T) (h : ⊤ ≤ (Γ.pt t).left ⁻¹ᵁ U), valAt (Γ.pt t).left U h s = f t := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.regularAt_forall_iff_exists_section | exact GlobalTheory.CompanionTheory.Ar.BT.regularAt_forall_iff_exists_section | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.regularAt_forall_iff_exists_section <;> assumption)
end _root_.GlobalTheory.T
