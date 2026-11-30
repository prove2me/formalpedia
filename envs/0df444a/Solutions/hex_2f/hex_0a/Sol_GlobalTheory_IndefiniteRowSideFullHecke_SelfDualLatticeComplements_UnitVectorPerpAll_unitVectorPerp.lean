-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements.UnitVectorPerpAll.unitVectorPerp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:23:20.984749+00:00
-- url     : https://prove2.me/submissions/024590ed-0001-4122-99ce-41442cddc1ff

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_2a.hex_d3.Def_Formalism_HermitianLattices_StatementLat
import Definitions.hex_10.hex_ee.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SelfDualLatticeComplements
import Theorems.hex_f1.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SelfDualLatticeComplements_ForallPerpOver_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
open NumberField Formalism.BasicNotions
namespace GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
namespace UnitVectorPerpAll
theorem _root_.solution {D : D7} (h : UnitVectorPerpAll D) : UnitVectorPerp D :=
  @ForallPerpOver.exists D.host.E _ _ D.host.cmStar h
end UnitVectorPerpAll
end GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeComplements
