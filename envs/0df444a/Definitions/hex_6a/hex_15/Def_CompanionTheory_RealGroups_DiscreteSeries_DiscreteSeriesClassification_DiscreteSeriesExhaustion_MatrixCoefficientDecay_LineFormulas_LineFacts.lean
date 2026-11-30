-- Prove2me | Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:45.219369+00:00
-- url     : https://prove2.me/theorems/6a1557ae-0f8c-58b3-b31c-5a1ed085e5a5
-- title:
--   Line Facts
-- statement:
--   Definitions and structural lemmas for Line Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/LineFormulas/LineFacts.lean

import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
import Definitions.hex_6a.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaIntegrationFormulaUpToConstantStatement
import Definitions.hex_04.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGaugeMeasuresIsotropicFlagParabolicStatement
import Definitions.hex_94.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagLeviConjHaarModulusStatement
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
namespace CompanionTheory.RgExh.Dec.N.S
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS GlobalTheory.FlagMeas Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin n → Bool}
def W (A : Matrix (Fin n) (Fin n) ℂ) : Fin 2 → Submodule ℂ (Fin n → ℂ) := ![⊥, Vm A]
def rk (A : Matrix (Fin n) (Fin n) ℂ) : ℕ := Module.finrank ℂ (Vm A)
def modA (A : Matrix (Fin n) (Fin n) ℂ) (m : Formalism.REAL.UJ ε) : ℝ≥0∞ :=
  ENNReal.ofReal (GlobalTheory.Count.layerProd n 1 (fun _ : Fin 1 => rk A) (locSize (fun _ : Fin 1 => rk A) (W A) (uMat m)) id)
def FlagFacts : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A →
    1 ≤ rk A ∧ IsIsoFlag ε (fun _ : Fin 1 => rk A) (W A) ∧ rhoA A = (rk A : ℝ) * ((n : ℝ) - rk A)
def PSubEq : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A → ∀ g : Formalism.REAL.UJ ε,
    g ∈ PSub ε A ↔ ∃ u ∈ flagN ε (W A), ∃ m ∈ flagM ε (W A), g = u * m
def LineFacts : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A →
    ∃ (a : ℝ → Formalism.REAL.UJ ε) (τ : Formalism.REAL.UJ ε → ℝ), Continuous a ∧ Measurable τ ∧
      (∀ t, uMat (a t) = NormedSpace.exp ((t : ℂ) • A)) ∧ (∀ s t, a (s + t) = a s * a t) ∧
      (∀ t, a t ∈ flagM ε (W A)) ∧ (∀ t, ∀ m ∈ flagM ε (W A), m * a t = a t * m) ∧
      (∀ m ∈ flagM ε (W A), ∀ t, modA A (m * a t) = modA A m * ENNReal.ofReal (Real.exp (2 * rhoA A * t))) ∧
      (∀ u ∈ flagN ε (W A), ∀ m ∈ flagM ε (W A), ∀ t, τ (u * m * a t) = τ m + t)
def Slab : Prop :=
  ∀ (G : Type) [Group G] [MeasurableSpace G] [MeasurableMul₂ G] (μN μM : Measure G) [SFinite μN] [SFinite μM]
    (S : Set G) (a : ℝ → G) (δ : G → ℝ≥0∞) (τ : G → ℝ) (c : ℝ), MeasurableSet S → μM Sᶜ = 0 → Measurable a →
    Measurable δ → Measurable τ → (∀ s t, a (s + t) = a s * a t) → (∀ m ∈ S, ∀ t, m * a t ∈ S) →
    (∀ t, μM.map (· * a t) = μM) → (∀ m ∈ S, ∀ t, δ (m * a t) = δ m * ENNReal.ofReal (Real.exp (2 * c * t))) →
    (∀ m ∈ S, ∀ t, τ (m * a t) = τ m + t) → (∀ m ∈ S, δ m ≠ 0) →
    ∀ F : G → ℝ≥0∞, Measurable F → (∫⁻ u, ∫⁻ m, δ m * F (u * m) ∂μM ∂μN) < ⊤ →
      ∀ᵐ p ∂(μN.prod μM), (∫⁻ t in Set.Ioi (0 : ℝ), F (p.1 * p.2 * a t) * ENNReal.ofReal (Real.exp (2 * c * t))) < ⊤
def Fub : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A →
    ∃ (μN μM : Measure (Formalism.REAL.UJ ε)), SFinite μN ∧ SFinite μM ∧ μM (flagM ε (W A))ᶜ = 0 ∧
      (∀ a : Formalism.REAL.UJ ε, a ∈ flagM ε (W A) → (∀ m ∈ flagM ε (W A), m * a = a * m) → μM.map (· * a) = μM) ∧
      (∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ ∀ F : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable F →
        (∀ g, ∀ k ∈ Formalism.REAL.KG ε, F (g * k) = F g) →
        ∫⁻ g, F g ∂(Formalism.REAL.muG ε) = κ * ∫⁻ u, ∫⁻ m, modA A m * F (u * m) ∂μM ∂μN) ∧
      ∀ μ, IsParHaar ε A μ → ∀ E : Set (Formalism.REAL.UJ ε), MeasurableSet E →
        (μN.prod μM) {p | p.1 * p.2 ∈ E} = 0 → μ E = 0
def KMaj : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D),
    CompanionTheory.D.LK.IsKMod ε σ D E → Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → Formalism.MainNotions.S.IsSqIntOn ε σ → ∀ (u : D) (ξ : H),
      ∃ F : Formalism.REAL.UJ ε → ℝ≥0∞, Measurable F ∧ (∀ g, ∀ k ∈ Formalism.REAL.KG ε, F (g * k) = F g) ∧
        (∫⁻ g, F g ∂(Formalism.REAL.muG ε)) < ⊤ ∧ ∀ g : Formalism.REAL.UJ ε, ‖⟪ξ, σ (uMat g) u⟫_ℂ‖ₑ ^ 2 ≤ F g
def StartOf : Prop := FlagFacts → PSubEq → LineFacts → Slab → Fub → KMaj → Start
end CompanionTheory.RgExh.Dec.N.S


