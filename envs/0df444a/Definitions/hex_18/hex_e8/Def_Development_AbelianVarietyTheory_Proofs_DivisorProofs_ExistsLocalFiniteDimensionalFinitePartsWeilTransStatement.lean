-- Prove2me | Definitions.hex_18.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimensionalFinitePartsWeilTransStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimensionalFinitePartsWeilTransStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:11:27.724931+00:00
-- url     : https://prove2.me/theorems/18e84634-673b-5b27-8954-12bc537c3ef7
-- title:
--   Exists Local Finite Dimensional Finite Parts Weil Trans Statement
-- statement:
--   Definitions and structural lemmas for Exists Local Finite Dimensional Finite Parts Weil Trans Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalFiniteDimensionalFinitePartsWeilTransStatement.lean

import Mathlib
import Definitions.hex_8d.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimensionalFinitePartsWeilTrans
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


