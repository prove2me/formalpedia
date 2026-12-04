-- Prove2me | Definitions.hex_3a.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOfTrivialNearOneStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOfTrivialNearOneStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T16:45:59.835673+00:00
-- url     : https://prove2.me/theorems/3ad7fb36-5e07-5137-9c67-b2b838ffe22d
-- title:
--   Smooth Character Of Trivial Near One Statement
-- statement:
--   Definitions and structural lemmas for Smooth Character Of Trivial Near One Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCharacterOfTrivialNearOneStatement.lean

import Mathlib
import Definitions.hex_b4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOfTrivialNearOne
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open Filter Topology


