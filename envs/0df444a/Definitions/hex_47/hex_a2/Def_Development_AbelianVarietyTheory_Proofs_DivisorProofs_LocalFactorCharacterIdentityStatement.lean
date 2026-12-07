-- Prove2me | Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentityStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:47:20.566351+00:00
-- url     : https://prove2.me/theorems/47a2fade-b8f2-5895-ab37-aed735e536a7
-- title:
--   Local Factor Character Identity Statement
-- statement:
--   Definitions and structural lemmas for Local Factor Character Identity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalFactorCharacterIdentityStatement.lean

import Mathlib
import Definitions.hex_42.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFactorCharacterIdentity
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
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


