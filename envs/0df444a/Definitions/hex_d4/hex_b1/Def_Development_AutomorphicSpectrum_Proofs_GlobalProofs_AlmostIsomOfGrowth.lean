-- Prove2me | Definitions.hex_d4.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_AlmostIsomOfGrowth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:26:42.110675+00:00
-- url     : https://prove2.me/theorems/d4b1c296-98f8-5855-ab40-f054e8c281aa
-- title:
--   Almost Isom Of Growth
-- statement:
--   Definitions and structural lemmas for Almost Isom Of Growth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AlmostIsomOfGrowth.lean

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_c9.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_NormExpSubOneSubLe
import Definitions.hex_b7.hex_df.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_HsInnerSelfEqSumSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
open MeasureTheory GroundTheory.Heights₂.Theta.SecondKind
section Abstract
variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
def avgForm (μ : Measure G) (φ : G → ℝ) (ρ : G → (H →L[ℂ] H)) (x y : H) : ℂ :=
  ∫ g, (φ g : ℂ) * ⟪ρ g x, ρ g y⟫_ℂ ∂μ
variable {μ : Measure G} {φ B : G → ℝ} {ρ : G → (H →L[ℂ] H)}
variable (hφ : Continuous φ) (hφ0 : ∀ g, 0 < φ g) (hρ : ∀ v, Continuous fun g => ρ g v)
  (hB : Integrable B μ) (hb : ∀ g x y, φ g * (‖ρ g x‖ * ‖ρ g y‖) ≤ B g * (‖x‖ * ‖y‖))
include hφ hφ0 hρ hB hb
end Abstract
section Mat
variable {n : ℕ}
section L2
open scoped Matrix.Norms.L2Operator
end L2
end Mat
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.Growth
end


