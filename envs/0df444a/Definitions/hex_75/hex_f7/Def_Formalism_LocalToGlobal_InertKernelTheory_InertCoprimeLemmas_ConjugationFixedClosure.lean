-- Prove2me | Definitions.hex_75.hex_f7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConjugationFixedClosure
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_ConjugationFixedClosure
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:56:11.000301+00:00
-- url     : https://prove2.me/theorems/75f7c866-2fc0-5bc0-8a18-2a7b2a47c7af
-- title:
--   Conjugation Fixed Closure
-- statement:
--   Definitions and structural lemmas for Conjugation Fixed Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/ConjugationFixedClosure.lean

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_c5.hex_c6.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_PowerSeriesEmbedding
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Definitions.hex_2e.hex_59.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_TransportFirstLevel
import Definitions.hex_9b.hex_ec.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TestVectorMemSchwartzBruhat
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
namespace FrFix
variable {p : ℕ} [Fact p.Prime]
end FrFix
end Formalism.L2.KerInert


