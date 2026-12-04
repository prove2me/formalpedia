-- Prove2me | Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:39.764486+00:00
-- url     : https://prove2.me/theorems/7d83116b-925b-56c1-b52a-151e634182de
-- title:
--   Eig A
-- statement:
--   Definitions and structural lemmas for Eig A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/SchurEigenProjections/EigA.lean

import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods
open scoped InnerProductSpace
namespace PositivityTheory.RgHe.A
def EigA : Prop := ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] [CompleteSpace B] (σ : Γ → (A →L[ℂ] A)) (ρ : Γ → (B →L[ℂ] B)) (d : ℝ), IsU σ → IsU ρ →
    IsFd ν σ d → ∀ w₀ : A, ‖w₀‖ = 1 → Integrable (fun g => ⟪w₀, σ g w₀⟫_ℂ) ν → ∀ i : A →L[ℂ] B, IsIsoMap σ ρ i →
    ∀ v : B, Integrable (fun g => ⟪v, ρ g v⟫_ℂ) ν →
    ∃ (w : A) (c : ℝ), w ≠ 0 ∧ ‖ContinuousLinearMap.adjoint i v‖ ^ 2 / (2 * d) ≤ c ∧
      ∀ b : A, Integrable (fun g => star ⟪v, ρ g v⟫_ℂ * ⟪b, σ g w⟫_ℂ) ν ∧
        ∫ g, star ⟪v, ρ g v⟫_ℂ * ⟪b, σ g w⟫_ℂ ∂ν = c * ⟪b, w⟫_ℂ
def TMap : Prop := ∀ {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [CompleteSpace A] [NormedAddCommGroup B]
    [InnerProductSpace ℂ B] [CompleteSpace B] (σ : Γ → (A →L[ℂ] A)) (ρ : Γ → (B →L[ℂ] B)) (d : ℝ), IsU σ → IsU ρ →
    IsFd ν σ d → ∀ v : B, Integrable (fun g => ⟪v, ρ g v⟫_ℂ) ν → ∀ (w : A) (c : ℝ), c ≠ 0 →
    (∀ b : A, ∫ g, star ⟪v, ρ g v⟫_ℂ * ⟪b, σ g w⟫_ℂ ∂ν = c * ⟪b, w⟫_ℂ) →
    ∃ T : B →L[ℂ] A, IsMap ρ σ T ∧ T v = w
end PositivityTheory.RgHe.A


