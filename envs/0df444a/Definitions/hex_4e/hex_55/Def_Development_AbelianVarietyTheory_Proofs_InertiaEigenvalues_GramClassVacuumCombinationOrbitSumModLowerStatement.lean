-- Prove2me | Definitions.hex_4e.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramClassVacuumCombinationOrbitSumModLowerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramClassVacuumCombinationOrbitSumModLowerStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T19:01:55.560171+00:00
-- url     : https://prove2.me/theorems/4e55e7be-a0e1-547d-820a-1de255cdedb4
-- title:
--   Gram Class Vacuum Combination Orbit Sum Mod Lower Statement
-- statement:
--   Definitions and structural lemmas for Gram Class Vacuum Combination Orbit Sum Mod Lower Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GramClassVacuumCombinationOrbitSumModLowerStatement.lean

import Mathlib
import Definitions.hex_58.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GramClassVacuumCombinationOrbitSumModLower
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


