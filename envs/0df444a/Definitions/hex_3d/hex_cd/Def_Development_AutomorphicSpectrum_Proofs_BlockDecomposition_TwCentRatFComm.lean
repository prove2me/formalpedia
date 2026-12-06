-- Prove2me | Definitions.hex_3d.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentRatFComm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentRatFComm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T20:10:17.809911+00:00
-- url     : https://prove2.me/theorems/3dcd46fc-5565-5d6f-bb7b-d5dc2c1a25ce
-- title:
--   Tw Cent Rat FComm
-- statement:
--   Definitions and structural lemmas for Tw Cent Rat FComm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TwCentRatFComm.lean

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_1a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedGLMassFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.RatCentComm
end GlobalTheory.CompanionTheory.RatCentComm


