-- Prove2me | Definitions.hex_c3.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFamilyEstimate
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricRatioFamilyEstimate
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:33:40.570697+00:00
-- url     : https://prove2.me/theorems/c3f1d1f5-37b7-5b16-9f94-969bc604217f
-- title:
--   Toric Ratio Family Estimate
-- statement:
--   Definitions and structural lemmas for Toric Ratio Family Estimate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToricRatioFamilyEstimate.lean

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_38.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FittedTiesBoundEventualStatement
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormNotMemPrimeAwayFromMuStatement
import Definitions.hex_f7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianFieldDataOfToricRatioStatement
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
noncomputable section
namespace GlobalTheory.ThmAUpper
end GlobalTheory.ThmAUpper


