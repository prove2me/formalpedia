-- Prove2me | solution 1 for GlobalTheory.T.btOrder_isHopfOrder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:23:03.371705+00:00
-- url     : https://prove2.me/submissions/ad7a3138-bbdf-42e5-8e1b-3c683dcb794a

import Mathlib
import Definitions.hex_bc.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrder
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_28.hex_0a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_Models
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_37.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BtOrderIsHopfOrderStatement
import Theorems.hex_20.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_BT_btOrder_isHopfOrder_of_finOpenSub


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (T : Type) [CommGroup T] [Finite T] (Γ : QFGroup R T) (U : Γ.G.left.Opens), Γ.IsFinOpenSub U → IsHopfOrder (Γ.btOrder U) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.btOrder_isHopfOrder_of_finOpenSub | exact GlobalTheory.CompanionTheory.Ar.BT.btOrder_isHopfOrder_of_finOpenSub | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.btOrder_isHopfOrder_of_finOpenSub <;> assumption)
end _root_.GlobalTheory.T
