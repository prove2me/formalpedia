-- Prove2me | Definitions.hex_c2.hex_8a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsModel0
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsModel0
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T23:25:42.643039+00:00
-- url     : https://prove2.me/theorems/c28a15ad-ef7a-5f99-a7d2-a72db64465a0
-- title:
--   Exists Model0
-- statement:
--   Definitions and structural lemmas for Exists Model0, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ExistsModel0.lean

import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
end PositivityTheory.ThKF0


