-- Prove2me | Definitions.hex_a2.hex_18.Def_Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
-- name    : Development_WeilBound_CoreStatements_BetaInfinityCoefficients_MatrixCoefficientRankOneSchur
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T08:46:26.309197+00:00
-- url     : https://prove2.me/theorems/a2181a28-c339-4ea3-8fc5-2b87c0675827
-- title:
--   Matrix Coefficient Rank One Schur
-- statement:
--   Definitions and structural lemmas for Matrix Coefficient Rank One Schur, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BetaInfinityCoefficients/MatrixCoefficientRankOneSchur.lean

import Definitions.hex_25.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousMulMt
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace MainStatements.BetaInf
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.QuantumDeterminants MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
noncomputable section
variable {k r : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
section side
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
def sideF (z : Fin (2 * r + k + 1) → ℂ) (π : Mx k r → (Wp →L[ℂ] Wp)) (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) (a : Wp)
    (p : Mt k r × Mt k r) : ℂ :=
  ⟪w0, σ (Matrix.of p.2 * Matrix.of p.1) w0⟫_ℂ * star (psi k r z cStd (Matrix.of p.2)) * ⟪a, π (Matrix.of p.1)⁻¹ a⟫_ℂ
def skew (p : Mt k r × Mt k r) : Mt k r × Mt k r :=
  (p.1, P.B7.mulM (P.B7.mulM (P.B7.invM p.1) p.2) p.1)
end side
section both
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
def rk1 (c : ℝ) (σ : Mx k r → (H →L[ℂ] H)) (w0 : H) (a : Wp) (a' : Wq) (g : B.Mat k r) : Wq →L[ℂ] Wp :=
  (c : ℂ) • (innerSL ℂ a').smulRight (⟪w0, σ g w0⟫_ℂ • a)
end both
end
end MainStatements.BetaInf


