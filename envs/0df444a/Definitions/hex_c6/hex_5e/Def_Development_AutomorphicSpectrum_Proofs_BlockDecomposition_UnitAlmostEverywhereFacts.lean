-- Prove2me | Definitions.hex_c6.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFacts
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitAlmostEverywhereFacts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T20:13:55.388027+00:00
-- url     : https://prove2.me/theorems/c65e43e8-9c39-5d3a-8e5e-0779f0877877
-- title:
--   Unit Almost Everywhere Facts
-- statement:
--   Definitions and structural lemmas for Unit Almost Everywhere Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitAlmostEverywhereFacts.lean

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_d5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyBezoutSeparableDerivativeAdicIntegersStatement
import Definitions.hex_f0.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMaxCompactGLOfCommuteEtaleCharpolyBoundedStatement
import Definitions.hex_45.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralConjEtaleMemCentralizerMulIntegralGLStatement
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertIntegralTwistedConjugatesTwistedCentralizerStatement
import Definitions.hex_25.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyDefiniteUnitaryLocalPointMemMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT
open scoped Classical
namespace GlobalTheory.CompanionTheory.UnitAEPair
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.UnitAEPair
end


