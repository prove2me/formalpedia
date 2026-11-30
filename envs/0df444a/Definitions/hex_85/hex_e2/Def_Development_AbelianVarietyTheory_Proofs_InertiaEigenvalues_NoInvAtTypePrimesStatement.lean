-- Prove2me | Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimesStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T13:16:41.706247+00:00
-- url     : https://prove2.me/theorems/85e25437-18ff-56df-b736-168cfeb3f083
-- title:
--   No Inv At Type Primes Statement
-- statement:
--   Definitions and structural lemmas for No Inv At Type Primes Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NoInvAtTypePrimesStatement.lean

import Mathlib
import Definitions.hex_11.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NoInvAtTypePrimes
import Definitions.hex_ed.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TripleAtt
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_01.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OffRange
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TripleGal Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial


