-- Prove2me | Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T06:45:13.180314+00:00
-- url     : https://prove2.me/theorems/02fc5066-94bb-45e5-8af9-1980b77ad8fa
-- title:
--   Sigma Finite Of Real Smul
-- statement:
--   Definitions and structural lemmas for Sigma Finite Of Real Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SigmaFiniteOfRealSmul.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open Formalism.REAL (Jm UJ inUJ hs muG Jm_mul_self Jm_conjTranspose)
noncomputable section
namespace GlobalTheory.LeviIso
def haarLoc (j : ℕ) : Measure (Fin j → Fin j → ℂ) :=
  (volume : Measure (Fin j → Fin j → ℂ)).withDensity
    fun x => ENNReal.ofReal ((‖(Matrix.of x).det‖ ^ 2)⁻¹ ^ j)
instance (j : ℕ) : SigmaFinite (haarLoc j) := by
  unfold haarLoc
  infer_instance
instance sigmaFinite_ofReal_smul {X : Type} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (c : ℝ) :
    SigmaFinite (ENNReal.ofReal c • μ) :=
  inferInstanceAs (SigmaFinite (c.toNNReal • μ))
def IsRadial {X : Type} [MeasurableSpace X] (μ : Measure X) (q : X → ℝ) (d : ℕ) : Prop :=
  Filter.Tendsto (fun r : ℝ => μ {x | Real.sqrt (q x) ≤ r} / ENNReal.ofReal (r ^ d))
    (nhdsWithin 0 (Set.Ioi 0)) (nhds (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)))
variable {n n₀ a : ℕ} {j : Fin a → ℕ}
def SpansFlag (B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)) : Prop :=
  ∀ k y, y ∈ W k ↔ ∃ u : ∀ i, Fin (j i) → ℂ, (∀ i : Fin a, ¬ i.castSucc < k → u i = 0) ∧ y = ∑ i, B i *ᵥ u i
def IsFrame (ε : Fin n → Bool) (ε₀ : Fin n₀ → Bool) (B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ)
    (B₀ : Matrix (Fin n) (Fin n₀) ℂ) : Prop :=
  (∀ i, (B i)ᴴ * B i = 1) ∧ (∀ i k, i ≠ k → (B i)ᴴ * B k = 0) ∧ (∀ i k, (B i)ᴴ * Jm ε * B k = 0) ∧
    (∀ i, (B i)ᴴ * B₀ = 0) ∧ B₀ᴴ * B₀ = 1 ∧ Jm ε * B₀ = B₀ * Jm ε₀ ∧
    ∑ i, B i * (B i)ᴴ + ∑ i, Jm ε * B i * (B i)ᴴ * Jm ε + B₀ * B₀ᴴ = 1
def lev (ε : Fin n → Bool) (B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (B₀ : Matrix (Fin n) (Fin n₀) ℂ)
    (x : ∀ i, Matrix (Fin (j i)) (Fin (j i)) ℂ) (g : Matrix (Fin n₀) (Fin n₀) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  ∑ i, B i * x i * (B i)ᴴ + ∑ i, Jm ε * B i * (x i)⁻¹ᴴ * (B i)ᴴ * Jm ε + B₀ * g * B₀ᴴ
variable {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool} {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ}
  {B₀ : Matrix (Fin n) (Fin n₀) ℂ}
variable (x x' : ∀ i, Matrix (Fin (j i)) (Fin (j i)) ℂ) (g g' : Matrix (Fin n₀) (Fin n₀) ℂ)
def IsLeviChart (ε : Fin n → Bool) (ε₀ : Fin n₀ → Bool) (W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ))
    (A : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ) (A₀ : Matrix (Fin n) (Fin n₀) ℂ) (τ τ₀ : ℂ →+* ℂ)
    (θ : (∀ i, Fin (j i) → Fin (j i) → ℂ) × UJ ε₀ → UJ ε) : Prop :=
  Measurable θ ∧
  (∀ m, m ∈ flagM ε W ↔ ∃ z, (∀ i, (Matrix.of (z.1 i)).det ≠ 0) ∧ θ z = m) ∧
  (∀ z z' : (∀ i, Fin (j i) → Fin (j i) → ℂ) × UJ ε₀, (∀ i, (Matrix.of (z.1 i)).det ≠ 0) →
    (∀ i, (Matrix.of (z'.1 i)).det ≠ 0) →
    θ z * θ z' = θ (fun i r s => (Matrix.of (z.1 i) * Matrix.of (z'.1 i)) r s, z.2 * z'.2) ∧
      (θ z = θ z' → z = z')) ∧
  (∀ z : (∀ i, Fin (j i) → Fin (j i) → ℂ) × UJ ε₀, (∀ i, (Matrix.of (z.1 i)).det ≠ 0) →
    (∀ i, locSize j W (uMat (θ z)) i = ‖(Matrix.of (z.1 i)).det‖ ^ (-(1 : ℝ) / j i)) ∧
    ∀ g : UJ ε, (∀ i, uMat g * A i = A i * (Matrix.of (z.1 i)).map τ) → uMat g * A₀ = A₀ * (uMat z.2).map τ₀ →
      g * (θ z)⁻¹ ∈ flagN ε W) ∧
  ∀ (μ : Measure (UJ ε)) (c : ℝ), IsGaugeSub (flagM ε W) (n₀ ^ 2 + 2 * ∑ i, j i ^ 2) μ → IsGauge ε₀ c →
    μ = ((Measure.pi fun i => ENNReal.ofReal (2 ^ (j i ^ 2)) • haarLoc (j i)).prod
      (ENNReal.ofReal c • muG ε₀)).map θ
end GlobalTheory.LeviIso


