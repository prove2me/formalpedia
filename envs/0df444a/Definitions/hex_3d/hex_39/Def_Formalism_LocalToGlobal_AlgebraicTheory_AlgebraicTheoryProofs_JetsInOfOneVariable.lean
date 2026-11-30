-- Prove2me | Definitions.hex_3d.hex_39.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_JetsInOfOneVariable
-- name    : Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_JetsInOfOneVariable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:42:49.045871+00:00
-- url     : https://prove2.me/theorems/3d39bb0a-ab2d-4483-a359-4ec4fe62c80f
-- title:
--   Jets In Of One Variable
-- statement:
--   Definitions and structural lemmas for Jets In Of One Variable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/JetsInOfOneVariable.lean

import Definitions.hex_96.hex_a6.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementA
import Definitions.hex_ce.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_JetsLin
import Definitions.hex_b7.hex_be.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThetaAdditiveHomogeneousHomothety
import Definitions.hex_a0.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_Hurwitz
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace Formalism.L2.AlgTh
open Formalism.L2.Th1.G (linSub JetsIn JetsIn1)
open Formalism.DworkPowerSeriesWeights (JetsIntegral mfact)
open Formalism.InvariantFactorPaths.G7 (at1)
namespace LinearSubstitutionJets
end LinearSubstitutionJets
open LinearSubstitutionJets
end Formalism.L2.AlgTh


