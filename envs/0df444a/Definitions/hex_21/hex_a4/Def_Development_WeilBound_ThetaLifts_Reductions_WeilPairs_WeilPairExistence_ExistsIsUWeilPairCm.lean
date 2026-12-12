-- Prove2me | Definitions.hex_21.hex_a4.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsIsUWeilPairCm
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsIsUWeilPairCm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:05:26.404823+00:00
-- url     : https://prove2.me/theorems/21a460e5-50e6-5875-a2fb-914a059edf35
-- title:
--   Exists Is UWeil Pair Cm
-- statement:
--   Definitions and structural lemmas for Exists Is UWeil Pair Cm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/WeilPairExistence/ExistsIsUWeilPairCm.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ad.hex_95.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumF
import Definitions.hex_86.hex_e8.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_Imports
import Definitions.hex_d7.hex_ea.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ExistsWeilTransportAdelicSchwartzCmExtensionImpo
import Definitions.hex_32.hex_9c.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_TransportedWeilDatumCMPreservesSchwartzHeisenber
import Definitions.hex_53.hex_c0.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_WeilDatumTransportCmPreservesAdmissibleFormsImpo
import Definitions.hex_70.hex_bd.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_IsUnitaryOnWeilDatumTransportAdelicSchwartz2
import Definitions.hex_cb.hex_8a.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ContinuousTransportWeilDatumCmExtensionImports
import Definitions.hex_8f.hex_35.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_TargetDoubling
import Definitions.hex_b2.hex_61.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_ExistsDblTarget
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


