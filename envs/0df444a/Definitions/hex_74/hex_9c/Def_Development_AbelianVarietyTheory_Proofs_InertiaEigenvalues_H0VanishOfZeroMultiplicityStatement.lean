-- Prove2me | Definitions.hex_74.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0VanishOfZeroMultiplicityStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0VanishOfZeroMultiplicityStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T01:45:58.308145+00:00
-- url     : https://prove2.me/theorems/749ca26d-243f-470c-9d9a-7e3c9f645d1a
-- title:
--   H0 Vanish Of Zero Multiplicity Statement
-- statement:
--   Definitions and structural lemmas for H0 Vanish Of Zero Multiplicity Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H0VanishOfZeroMultiplicityStatement.lean

import Mathlib
import Definitions.hex_43.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H0VanishOfZeroMultiplicity
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal


