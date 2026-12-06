-- Prove2me | Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBetaInvHeckeU
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBetaInvHeckeU
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:12:16.323501+00:00
-- url     : https://prove2.me/theorems/be3b43d7-122e-5964-8364-73a82a93e833
-- title:
--   Exists Beta Inv Hecke U
-- statement:
--   Definitions and structural lemmas for Exists Beta Inv Hecke U, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBetaInvHeckeU.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_3b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PhaseNeZero
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterIdeleCharacterMatchUnique
import Definitions.hex_11.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCongruenceHeckeCharacterBoundedLevelTriviaStatement
import Definitions.hex_29.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterNonInertBoundedLevelKillsUnitsStatement
import Definitions.hex_4e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterBoundedConductorKillsIdeleNormsStatement
import Definitions.hex_0f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedEtaCharacterKillsFiniteIdeleNormStatement
import Definitions.hex_f7.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotInertPlaceOfMemStatement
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
namespace GlobalTheory.FunObj.SqNum
open GlobalTheory.HeckeUOps
end GlobalTheory.FunObj.SqNum


