-- Prove2me | Definitions.hex_94.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedCharacterGoodStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedCharacterGoodStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:49:15.039234+00:00
-- url     : https://prove2.me/theorems/94f21aae-fb78-5cf0-b32a-a5dce62cabb1
-- title:
--   Exists Unramified Character Good Statement
-- statement:
--   Definitions and structural lemmas for Exists Unramified Character Good Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnramifiedCharacterGoodStatement.lean

import Mathlib
import Definitions.hex_3b.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnramifiedCharacterGood
import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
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
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


