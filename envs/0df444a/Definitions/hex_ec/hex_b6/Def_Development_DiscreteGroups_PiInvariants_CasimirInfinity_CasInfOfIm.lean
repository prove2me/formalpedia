-- Prove2me | Definitions.hex_ec.hex_b6.Def_Development_DiscreteGroups_PiInvariants_CasimirInfinity_CasInfOfIm
-- name    : Development_DiscreteGroups_PiInvariants_CasimirInfinity_CasInfOfIm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:02:01.287733+00:00
-- url     : https://prove2.me/theorems/ecb6cdf1-a09d-52e6-8a0b-18654ca787de
-- title:
--   Cas Inf Of Im
-- statement:
--   Definitions and structural lemmas for Cas Inf Of Im, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/PiInvariants/CasimirInfinity/CasInfOfIm.lean

import Definitions.hex_00.hex_7f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_IsMultZero
import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG
open PositivityTheory.RgTw (Mat G)
open scoped Classical
set_option synthInstance.maxHeartbeats 200000
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace PositivityTheory.Rg.BcB.F.F0
end PositivityTheory.Rg.BcB.F.F0
end


