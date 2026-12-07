-- Prove2me | Definitions.hex_ed.hex_d8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LeavesX
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LeavesX
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:34:49.096585+00:00
-- url     : https://prove2.me/theorems/edd82319-8bce-59c4-bc69-901a9ce9c78d
-- title:
--   Leaves X
-- statement:
--   Definitions and structural lemmas for Leaves X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/LeavesX.lean

import Definitions.hex_94.hex_7e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetNeHerm
import Definitions.hex_47.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace PositivityTheory.ThKF0.Chr
end PositivityTheory.ThKF0.Chr


