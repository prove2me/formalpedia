-- Prove2me | Definitions.hex_93.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFieldDataAbelianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFieldDataAbelianStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T15:20:11.412557+00:00
-- url     : https://prove2.me/theorems/932b19e5-c8da-5784-93fd-21945be18789
-- title:
--   Toric Ratio Field Data Abelian Statement
-- statement:
--   Definitions and structural lemmas for Toric Ratio Field Data Abelian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFieldDataAbelianStatement.lean

import Mathlib
import Definitions.hex_55.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFieldDataAbelian
import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal


