-- Prove2me | Definitions.hex_d1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLarge
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DutiesOfLarge
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:24.7334+00:00
-- url     : https://prove2.me/theorems/d135adbd-9910-5bd3-a851-15aa491da163
-- title:
--   Duties Of Large
-- statement:
--   Definitions and structural lemmas for Duties Of Large, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DutiesOfLarge.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneOfCoefRingTakenAtLiveLocalisationsStatement
import Definitions.hex_d3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneTypePrimeOfCoefRingTakenAtLiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.CoefDuty
end GlobalTheory.CoefDuty


