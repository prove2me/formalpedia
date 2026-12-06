-- Prove2me | Definitions.hex_97.hex_50.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepresentationPointwiseArchimedeanDecayBound
-- name    : Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepresentationPointwiseArchimedeanDecayBound
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T23:05:26.328308+00:00
-- url     : https://prove2.me/theorems/975083cb-a38a-5f96-a8a9-e36a3d6c7c0d
-- title:
--   Weil Representation Pointwise Archimedean Decay Bound
-- statement:
--   Definitions and structural lemmas for Weil Representation Pointwise Archimedean Decay Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepresentationPointwiseArchimedeanDecayBound.lean

import Definitions.hex_22.hex_e4.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFinal
import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Definitions.hex_bc.hex_dc.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowSob
import Definitions.hex_a3.hex_19.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowTr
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


