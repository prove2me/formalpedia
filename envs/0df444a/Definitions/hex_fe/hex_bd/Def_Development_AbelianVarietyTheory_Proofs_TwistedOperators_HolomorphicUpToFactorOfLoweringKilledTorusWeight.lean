-- Prove2me | Definitions.hex_fe.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicUpToFactorOfLoweringKilledTorusWeight
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HolomorphicUpToFactorOfLoweringKilledTorusWeight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:10:25.275406+00:00
-- url     : https://prove2.me/theorems/febd37d1-6335-58e0-96aa-efdbc109e5e5
-- title:
--   Holomorphic Up To Factor Of Lowering Killed Torus Weight
-- statement:
--   Definitions and structural lemmas for Holomorphic Up To Factor Of Lowering Killed Torus Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HolomorphicUpToFactorOfLoweringKilledTorusWeight.lean

import Mathlib
import Definitions.hex_34.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ApplyMulTorProd
import Definitions.hex_70.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExtensionTorusEquivariantOrthonormalFramesStatement
import Definitions.hex_f0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativStatement
import Definitions.hex_b1.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjugateModelUnitFramesEqMovedOrthonormalFramesStatement
import Definitions.hex_49.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompactTorusProductRealPlacesSpecStatement
import Definitions.hex_6e.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulNeZeroExpStatement
import Definitions.hex_cd.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealPlaceDeterminantPowerMulCompactTorusElementStatement
import Definitions.hex_95.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ConjFrameToRealLieAlgebraSpecStatement
import Definitions.hex_49.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FderivConjFrameToRealLieLoweringOperatorEqZeroStatement
import Definitions.hex_fb.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedTraceConjFrameToRealLieLoweringOperatorStatement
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
noncomputable section
namespace GlobalTheory.AdSpan.ConjHol
end GlobalTheory.AdSpan.ConjHol


