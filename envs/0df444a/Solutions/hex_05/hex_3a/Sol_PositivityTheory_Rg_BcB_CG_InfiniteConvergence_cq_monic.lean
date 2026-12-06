-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.InfiniteConvergence.cq_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:54:13.555007+00:00
-- url     : https://prove2.me/submissions/919e6f28-ba7e-40ce-9179-d0d9a8e8e74e

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_19.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_NatDegreeDefectGelf
import Definitions.hex_23.hex_95.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PInfConv
import Theorems.hex_17.hex_be.Thm_PositivityTheory_RgBcC_Bridge_monic_capQ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter Topology
open PositivityTheory.RgBcC.Bridge
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG
open PositivityTheory.Rg.BcB.CG.InfiniteConvergence
namespace PositivityTheory.Rg.BcB.CG.InfiniteConvergence
theorem _root_.solution (m : ℕ) (χ : Fin (m + 1) → ℂ) : (cq m χ).Monic := monic_capQ m χ
end PositivityTheory.Rg.BcB.CG.InfiniteConvergence
