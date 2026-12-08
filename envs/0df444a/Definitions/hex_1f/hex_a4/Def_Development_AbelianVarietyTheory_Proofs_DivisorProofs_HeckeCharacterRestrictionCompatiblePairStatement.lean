-- Prove2me | Definitions.hex_1f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterRestrictionCompatiblePairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterRestrictionCompatiblePairStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T03:10:41.058484+00:00
-- url     : https://prove2.me/theorems/1fa4e117-80a8-5e25-963b-8f75c41ebbfe
-- title:
--   Hecke Character Restriction Compatible Pair Statement
-- statement:
--   Definitions and structural lemmas for Hecke Character Restriction Compatible Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterRestrictionCompatiblePairStatement.lean

import Mathlib
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterRestrictionCompatiblePair
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox


