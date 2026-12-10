-- Prove2me | Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWeilDatumTransportCmApplyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWeilDatumTransportCmApplyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T16:49:41.603762+00:00
-- url     : https://prove2.me/theorems/85e43dc3-eb3e-51a8-aed6-13e64ce4179e
-- title:
--   Continuous Weil Datum Transport Cm Apply Statement
-- statement:
--   Definitions and structural lemmas for Continuous Weil Datum Transport Cm Apply Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousWeilDatumTransportCmApplyStatement.lean

import Mathlib
import Definitions.hex_52.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWeilDatumTransportCmApply
import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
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
open scoped Classical


