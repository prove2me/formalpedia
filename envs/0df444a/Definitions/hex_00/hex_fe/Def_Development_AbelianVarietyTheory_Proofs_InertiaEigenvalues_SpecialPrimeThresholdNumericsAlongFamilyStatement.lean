-- Prove2me | Definitions.hex_00.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimeThresholdNumericsAlongFamilyStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimeThresholdNumericsAlongFamilyStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T02:00:46.774367+00:00
-- url     : https://prove2.me/theorems/00fedfaa-c99c-535d-8220-bb377d92ae2d
-- title:
--   Special Prime Threshold Numerics Along Family Statement
-- statement:
--   Definitions and structural lemmas for Special Prime Threshold Numerics Along Family Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SpecialPrimeThresholdNumericsAlongFamilyStatement.lean

import Mathlib
import Definitions.hex_40.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpecialPrimeThresholdNumericsAlongFamily
import Definitions.hex_ca.hex_39.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoAndThreeForFamily
import Definitions.hex_6e.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GlobalCore
import Definitions.hex_85.hex_83.Def_Formalism_SharpRestriction_LevelLetterCocycles_IdempotentChoiceDepthZero
import Definitions.hex_33.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_TableLineDegreeTwo
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_44.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BaseSizes
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut


