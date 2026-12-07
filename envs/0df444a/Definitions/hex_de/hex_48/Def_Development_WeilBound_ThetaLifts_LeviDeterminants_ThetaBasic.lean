-- Prove2me | Definitions.hex_de.hex_48.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasic
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:03:03.149507+00:00
-- url     : https://prove2.me/theorems/de486694-6aaa-59bd-8457-c9aebdc888b9
-- title:
--   Theta Basic
-- statement:
--   Definitions and structural lemmas for Theta Basic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/ThetaBasic.lean

import Definitions.hex_5c.hex_43.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ThetaBasicOf
import Definitions.hex_97.hex_50.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepresentationPointwiseArchimedeanDecayBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
namespace PositivityTheory.ThKF0
end PositivityTheory.ThKF0


