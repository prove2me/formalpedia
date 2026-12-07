-- Prove2me | Definitions.hex_16.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleUnipotentSplitPlaceHermitianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleUnipotentSplitPlaceHermitianStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:27:23.841476+00:00
-- url     : https://prove2.me/theorems/1637434c-72ef-5787-a701-a85c276af96b
-- title:
--   Exists Admissible Unipotent Split Place Hermitian Statement
-- statement:
--   Definitions and structural lemmas for Exists Admissible Unipotent Split Place Hermitian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsAdmissibleUnipotentSplitPlaceHermitianStatement.lean

import Mathlib
import Definitions.hex_78.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAdmissibleUnipotentSplitPlaceHermitian
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix


