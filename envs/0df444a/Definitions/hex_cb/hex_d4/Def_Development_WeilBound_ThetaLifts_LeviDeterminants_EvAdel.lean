-- Prove2me | Definitions.hex_cb.hex_d4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_EvAdel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:24:26.844148+00:00
-- url     : https://prove2.me/theorems/cbd4a591-f518-5a76-abe9-7cae567de8da
-- title:
--   Ev Adel
-- statement:
--   Definitions and structural lemmas for Ev Adel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvAdel.lean

import Definitions.hex_39.hex_97.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ModelChangeOf
import Definitions.hex_1b.hex_ac.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MapEqOfSmul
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
end PositivityTheory.ThKF0


