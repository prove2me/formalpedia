-- Prove2me | Definitions.hex_b0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGoodRowPointGood
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaLiftGoodRowPointGood
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:58:54.515387+00:00
-- url     : https://prove2.me/theorems/b0807bff-500c-5992-a33c-d03d6fc7b2e3
-- title:
--   Theta Lift Good Row Point Good
-- statement:
--   Definitions and structural lemmas for Theta Lift Good Row Point Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaLiftGoodRowPointGood.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_80.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LabCompat
import Definitions.hex_9e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AtMOfParamRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
namespace GlobalTheory.GoodLiftPoint
end GlobalTheory.GoodLiftPoint


