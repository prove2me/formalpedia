-- Prove2me | Definitions.hex_c5.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousCharStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousCharStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-09T20:53:05.95809+00:00
-- url     : https://prove2.me/theorems/c5ca065f-ecab-55d6-b0cf-452fccf8e829
-- title:
--   Exists Open Subgroups Schroedinger Fix Continuous Char Statement
-- statement:
--   Definitions and structural lemmas for Exists Open Subgroups Schroedinger Fix Continuous Char Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsOpenSubgroupsSchroedingerFixContinuousCharStatement.lean

import Mathlib
import Definitions.hex_61.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupsSchroedingerFixContinuousChar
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


