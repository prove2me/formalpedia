-- Prove2me | Definitions.hex_ce.hex_49.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxCompactUnitaryConjRelIndexEq
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxCompactUnitaryConjRelIndexEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T01:40:22.958775+00:00
-- url     : https://prove2.me/theorems/ce493136-e3a8-5f64-b51e-a94a5703f6fb
-- title:
--   Max Compact Unitary Conj Rel Index Eq
-- statement:
--   Definitions and structural lemmas for Max Compact Unitary Conj Rel Index Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MaxCompactUnitaryConjRelIndexEq.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_c6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteDcOfCover
import Definitions.hex_35.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompactStatement
import Definitions.hex_1e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DoubleCosetMassEqRelIndexMulMassStatement
import Definitions.hex_73.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinsetDoubleCosetsConjMaxCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty


