-- Prove2me | Definitions.hex_58.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralModelRepCoeffRingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralModelRepCoeffRingStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T23:51:10.209596+00:00
-- url     : https://prove2.me/theorems/5826daf0-8185-5a82-9686-c170d75e56ed
-- title:
--   Exists Integral Model Rep Coeff Ring Statement
-- statement:
--   Definitions and structural lemmas for Exists Integral Model Rep Coeff Ring Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralModelRepCoeffRingStatement.lean

import Mathlib
import Definitions.hex_45.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralModelRepCoeffRing
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty


