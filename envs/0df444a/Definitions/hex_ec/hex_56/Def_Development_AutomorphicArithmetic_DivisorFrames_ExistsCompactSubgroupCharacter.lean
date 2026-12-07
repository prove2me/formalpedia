-- Prove2me | Definitions.hex_ec.hex_56.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsCompactSubgroupCharacter
-- name    : Development_AutomorphicArithmetic_DivisorFrames_ExistsCompactSubgroupCharacter
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:37:37.852389+00:00
-- url     : https://prove2.me/theorems/ec569afd-b7c6-55ad-ace9-a96ce86145cc
-- title:
--   Exists Compact Subgroup Character
-- statement:
--   Definitions and structural lemmas for Exists Compact Subgroup Character, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsCompactSubgroupCharacter.lean

import Mathlib
import Definitions.hex_1f.hex_0b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBumpB
import Definitions.hex_ea.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompact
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
open GlobalTheory.ConeBumpB
open scoped GlobalTheory.VacAny


