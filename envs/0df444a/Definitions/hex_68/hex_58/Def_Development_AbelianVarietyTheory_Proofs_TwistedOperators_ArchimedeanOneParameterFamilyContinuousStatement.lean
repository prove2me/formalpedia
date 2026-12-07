-- Prove2me | Definitions.hex_68.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanOneParameterFamilyContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanOneParameterFamilyContinuousStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T12:15:38.059547+00:00
-- url     : https://prove2.me/theorems/6858eefe-d825-5115-8746-1ff15717b80a
-- title:
--   Archimedean One Parameter Family Continuous Statement
-- statement:
--   Definitions and structural lemmas for Archimedean One Parameter Family Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ArchimedeanOneParameterFamilyContinuousStatement.lean

import Mathlib
import Definitions.hex_91.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ArchimedeanOneParameterFamilyContinuous
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_b7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilActionUnitaryCompactStatement
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_4d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRealAdEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
open GlobalTheory.ArchUniq MeasureTheory
open scoped SchwartzMap Classical


