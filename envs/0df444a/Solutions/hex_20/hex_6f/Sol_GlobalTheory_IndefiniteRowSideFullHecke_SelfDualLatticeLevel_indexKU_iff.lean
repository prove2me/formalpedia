-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel.indexKU_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:07:07.907195+00:00
-- url     : https://prove2.me/submissions/bdcc097e-1bde-4fbe-8548-99678b501ae4

import Mathlib
import Definitions.hex_4c.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualStabiliserIndex
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeIndex
import Definitions.hex_c8.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticeLevel
import Theorems.hex_31.hex_e8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeLevel_indexAt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.UG Formalism.MainNotions.StandardLattice
namespace GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel
theorem _root_.solution : SelfDualStabiliserIndex.IndexKU ↔ SelfDualLatticeIndex.StabiliserLevelIndexFormula :=
  forall_congr' fun D => forall_congr' fun Lv => forall_congr' fun u => indexAt_iff D Lv u
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeLevel
