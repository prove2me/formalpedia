-- Prove2me | solution 1 for GlobalTheory.Et.subsingleton_obj_of_isEmpty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:49:34.736734+00:00
-- url     : https://prove2.me/submissions/7b86a7fa-631a-4f54-9763-c0b65da244c1

import Mathlib
import Definitions.hex_d9.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsMatrixForm
import Definitions.hex_95.hex_55.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubsingletonObjOfIsEmpty

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open GlobalTheory GlobalTheory.Et
variable (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
namespace GlobalTheory.Et
theorem _root_.solution (G : Shv R) (U : Scheme.{0}) [IsEmpty U] :
    Subsingleton (G.val.obj (op U)) :=
  ModuleCat.isZero_iff_subsingleton.mp
    (Sheaf.isTerminalOfBotCover G U (Scheme.bot_mem_propQCTopology (P := @WeaklyEtale) U)).isZero
end GlobalTheory.Et
