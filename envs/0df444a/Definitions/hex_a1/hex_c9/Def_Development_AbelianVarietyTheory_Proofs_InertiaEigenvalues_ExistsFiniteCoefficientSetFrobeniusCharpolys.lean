-- Prove2me | Definitions.hex_a1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteCoefficientSetFrobeniusCharpolys
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFiniteCoefficientSetFrobeniusCharpolys
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T02:16:35.552089+00:00
-- url     : https://prove2.me/theorems/a1c99503-3fe6-5883-b40a-9be60f3acb5d
-- title:
--   Exists Finite Coefficient Set Frobenius Charpolys
-- statement:
--   Definitions and structural lemmas for Exists Finite Coefficient Set Frobenius Charpolys, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsFiniteCoefficientSetFrobeniusCharpolys.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_ea.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisRepEntriesMemOfFinsetStatement
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyEqOfEqOnDense
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.FrobSysCoef
end GlobalTheory.FrobSysCoef


