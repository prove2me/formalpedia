-- Prove2me | solution 1 for GlobalTheory.GoodLat.Road.norm_toLp_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:09:19.418344+00:00
-- url     : https://prove2.me/submissions/22f6af8b-c237-4e36-a61a-60e58e16a5de

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice
namespace GlobalTheory.GoodLat.Road
theorem _root_.solution {α : Type} [MeasurableSpace α] {μ ν : MeasureTheory.Measure α} (e : μ = ν) {φ : α → ℂ}
    (h : MeasureTheory.MemLp φ 2 μ) (h' : MeasureTheory.MemLp φ 2 ν) : ‖h.toLp φ‖ = ‖h'.toLp φ‖ := by
  subst e; rfl
end GlobalTheory.GoodLat.Road
