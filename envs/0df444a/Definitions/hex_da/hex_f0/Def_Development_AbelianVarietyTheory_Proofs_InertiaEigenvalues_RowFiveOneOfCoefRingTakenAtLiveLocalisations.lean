-- Prove2me | Definitions.hex_da.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneOfCoefRingTakenAtLiveLocalisations
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowFiveOneOfCoefRingTakenAtLiveLocalisations
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:01:05.828547+00:00
-- url     : https://prove2.me/theorems/daf0f797-a8f4-5515-a5ba-6f73bf170a7d
-- title:
--   Row Five One Of Coef Ring Taken At Live Localisations
-- statement:
--   Definitions and structural lemmas for Row Five One Of Coef Ring Taken At Live Localisations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RowFiveOneOfCoefRingTakenAtLiveLocalisations.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_2f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsGlobalObjectsEveryFamilyWildStatement
import Definitions.hex_ea.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteIrreducibilitySpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.DesignFromSize
end GlobalTheory.DesignFromSize


