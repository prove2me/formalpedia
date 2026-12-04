-- Prove2me | Definitions.hex_93.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpec
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:32:22.075337+00:00
-- url     : https://prove2.me/theorems/939faf6e-eeb9-52c2-bc50-858010e3d572
-- title:
--   Conj Frame To Real Lie Algebra Spec
-- statement:
--   Definitions and structural lemmas for Conj Frame To Real Lie Algebra Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ConjFrameToRealLieAlgebraSpec.lean

import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.AdSpan.ConjHol.ToLie
end GlobalTheory.AdSpan.ConjHol.ToLie


