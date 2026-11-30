-- Prove2me | Definitions.hex_d2.hex_6e.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_ContinuousHs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T16:03:31.334149+00:00
-- url     : https://prove2.me/theorems/d26ec89b-b47d-56b1-aa72-7190c097f105
-- title:
--   Continuous Hs
-- statement:
--   Definitions and structural lemmas for Continuous Hs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HilbertSchmidtNorms/ContinuousHs.lean

import Definitions.hex_40.hex_f0.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HilbertSchmidtNorms_HsConjTranspose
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
open scoped ENNReal
namespace CompanionTheory.RgExh.Dec.L.AB
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
structure Hyp {n : ℕ} (ε : Fin n → Bool) (S : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ → ℂ)) (m : ℕ)
    (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (ν : ∀ j, Measure (PSub ε (A j))) (τ : Fin m → S7.UJ ε → ℝ)
    (r : Fin m → ℝ) (Z : Fin m → Finset ℂ) (M c₁ R₀ C : ℝ) : Prop where
  c1pos : 0 < c₁
  formula : ∀ j, ∃ κ : ℝ≥0∞, κ ≠ 0 ∧ κ ≠ ⊤ ∧ ∀ F : Matrix (Fin n) (Fin n) ℂ → ℝ≥0∞, Measurable (fun g : S7.UJ ε => F (S7.toM g)) → (∀ (g : S7.UJ ε) (k : S7.KG ε), F (S7.toM g * S7.toMK k) = F (S7.toM g)) →
      ∫⁻ g : S7.UJ ε, F (S7.toM g) ∂Measure.haar = κ * ∫⁻ x in {x : PSub ε (A j) | τ j x ∈ Set.Ico 0 1},
        (∫⁻ t : ℝ, F (S7.toM (x : S7.UJ ε) * aT (A j) t) * ENNReal.ofReal (Real.exp (2 * r j * t))) ∂(ν j)
  tauCont : ∀ j, Continuous (τ j)
  tauInv : ∀ j (x y : PSub ε (A j)) (k : S7.KG ε), S7.toM (y : S7.UJ ε) = S7.toM (x : S7.UJ ε) * S7.toMK k → τ j y = τ j x
  lines : ∀ j (x : PSub ε (A j)) (t : ℝ), ∃ y : PSub ε (A j), S7.toM (y : S7.UJ ε) = S7.toM (x : S7.UJ ε) * aT (A j) t ∧
      τ j y = τ j x + t
  cover : ∃ U : Fin m → Set (S7.UJ ε), (∀ j, MeasurableSet (U j)) ∧ (∀ j g (k : S7.KG ε), g ∈ U j → g * (k : S7.UJ ε) ∈ U j) ∧
      (∀ g : S7.UJ ε, R₀ < Formalism.REAL.hs (S7.toM g) → ∃ j, g ∈ U j) ∧
      ∀ j (x : PSub ε (A j)), (x : S7.UJ ε) ∈ U j → c₁ * Real.log (Formalism.REAL.hs (S7.toM (x : S7.UJ ε))) ≤ τ j x
  hsLine : ∀ j (x : PSub ε (A j)) (t : ℝ), 0 ≤ τ j x → 0 ≤ t →
      C⁻¹ * Real.exp (2 * t) * Formalism.REAL.hs (S7.toM (x : S7.UJ ε)) ≤ Formalism.REAL.hs (S7.toM (x : S7.UJ ε) * aT (A j) t) ∧
        Formalism.REAL.hs (S7.toM (x : S7.UJ ε) * aT (A j) t) ≤ C * Real.exp (2 * t) * Formalism.REAL.hs (S7.toM (x : S7.UJ ε))
  cont : ∀ f ∈ S, Continuous fun g : S7.UJ ε => f (S7.toM g)
  dom : ∀ f ∈ S, ∃ (T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ)) (Cf : ℝ), (∀ h ∈ T, h ∈ S) ∧
      ∀ (g : S7.UJ ε) (k k' : S7.KG ε), ‖f (S7.toMK k * S7.toM g * S7.toMK k')‖ ^ 2 ≤ Cf * ∑ h ∈ T, ‖h (S7.toM g)‖ ^ 2
  chain : ∀ f ∈ S, ∀ j, ∃ (f₀ : Matrix (Fin n) (Fin n) ℂ → ℂ) (T : Finset (Matrix (Fin n) (Fin n) ℂ → ℂ)), Chain ε S (A j) (Z j) f f₀ ∧ (∀ h ∈ T, h ∈ S) ∧
      ∀ x : PSub ε (A j), 0 ≤ τ j x →
        ‖f₀ (S7.toM (x : S7.UJ ε))‖ ≤ Real.exp (-τ j x) * ∑ h ∈ T, ‖h (S7.toM (x : S7.UJ ε))‖
  qual : ∀ f ∈ S, ∀ j, ∀ᵐ (x : PSub ε (A j)) ∂(ν j), (∫⁻ t in Set.Ioi (0 : ℝ),
      ‖f (S7.toM (x : S7.UJ ε) * aT (A j) t)‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * (r j + 1) * t))) < ⊤
  level : ∀ f ∈ S, LevelF ε f (-M)
variable {n : ℕ}
def PsiK (ε : Fin n → Bool) (q : Matrix (Fin n) (Fin n) ℂ → ℂ) (w : ℝ) (X : Matrix (Fin n) (Fin n) ℂ) : ℝ≥0∞ :=
  (⨆ k : S7.KG ε, ‖q (X * S7.toMK k)‖ₑ ^ 2) * ENNReal.ofReal (Formalism.REAL.hs X ^ w)
variable {ε : Fin n → Bool}
end CompanionTheory.RgExh.Dec.L.AB


