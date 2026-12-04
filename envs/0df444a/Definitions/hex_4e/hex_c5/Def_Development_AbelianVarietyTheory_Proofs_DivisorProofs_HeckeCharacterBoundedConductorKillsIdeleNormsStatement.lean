-- Prove2me | Definitions.hex_4e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterBoundedConductorKillsIdeleNormsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterBoundedConductorKillsIdeleNormsStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T18:20:29.281095+00:00
-- url     : https://prove2.me/theorems/4ec59ddd-e69d-5bc4-abd1-89bd91f347fe
-- title:
--   Hecke Character Bounded Conductor Kills Idele Norms Statement
-- statement:
--   Definitions and structural lemmas for Hecke Character Bounded Conductor Kills Idele Norms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterBoundedConductorKillsIdeleNormsStatement.lean

import Mathlib
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterBoundedConductorKillsIdeleNorms
import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)


