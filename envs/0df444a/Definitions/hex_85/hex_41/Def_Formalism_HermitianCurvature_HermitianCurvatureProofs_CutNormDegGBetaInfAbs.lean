-- Prove2me | Definitions.hex_85.hex_41.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGBetaInfAbs
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:14:27.187345+00:00
-- url     : https://prove2.me/theorems/8541998b-e85e-5a52-8afa-f52ed29eb2b4
-- title:
--   Cut Norm Deg GBeta Inf Abs
-- statement:
--   Definitions and structural lemmas for Cut Norm Deg GBeta Inf Abs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutNormDegGBetaInfAbs.lean

import Definitions.hex_16.hex_37.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNormDegGCut
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Definitions.hex_c6.hex_e3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DilationScalesHeisenbergMeasure
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG
open Formalism.FourierDecayAlt.B
section Gen
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
def bxi (la la' : X → ℝ) (τ : ℝ × ℝ) (p : X) : ℂ :=
  Complex.exp (Complex.I * ((τ.1 * la p - τ.2 * la' p : ℝ) : ℂ))
def bg (μ : Measure X) (la la' : X → ℝ) (Φ : X → ℂ) (τ : ℝ × ℝ) : ℂ := ∫ p, bxi la la' τ p * Φ p ∂μ
end Gen
section HidaSetting
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
end HidaSetting
end Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG


