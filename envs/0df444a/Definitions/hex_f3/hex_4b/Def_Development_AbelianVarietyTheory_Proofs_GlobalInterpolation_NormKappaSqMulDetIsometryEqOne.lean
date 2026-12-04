-- Prove2me | Definitions.hex_f3.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormKappaSqMulDetIsometryEqOne
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormKappaSqMulDetIsometryEqOne
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T19:15:17.996662+00:00
-- url     : https://prove2.me/theorems/f34bc3b1-cae6-5a2a-8444-053bda5336e2
-- title:
--   Norm Kappa Sq Mul Det Isometry Eq One
-- statement:
--   Definitions and structural lemmas for Norm Kappa Sq Mul Det Isometry Eq One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormKappaSqMulDetIsometryEqOne.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_df.hex_85.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_BaseEx
import Definitions.hex_cc.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RelativeDeterminantIsometryNormOneStatement
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOverStatement
import Definitions.hex_4e.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjugateEmbeddingsInduceDifferentPrimesSplitStatement
import Definitions.hex_67.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ValuationOfGeneratorOfPowStatement
import Definitions.hex_48.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ComplexPadicNormKappaSplitPrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
namespace GlobalTheory.KapVal
open IsDedekindDomain
end GlobalTheory.KapVal
namespace GlobalTheory.KapVal
open IsDedekindDomain
variable {q : ℕ} [Fact q.Prime] {K : Type} [Field K] [NumberField K]
end GlobalTheory.KapVal
namespace GlobalTheory.KapVal
open IsDedekindDomain
end GlobalTheory.KapVal


