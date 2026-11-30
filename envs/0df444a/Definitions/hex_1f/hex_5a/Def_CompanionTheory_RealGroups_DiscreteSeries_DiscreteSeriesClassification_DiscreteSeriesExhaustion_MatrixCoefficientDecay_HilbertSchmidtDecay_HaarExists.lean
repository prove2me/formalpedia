-- Prove2me | Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-30T15:54:32.941343+00:00
-- url     : https://prove2.me/theorems/1f5a9884-8497-5d7f-b3b3-0854f2a1248d
-- title:
--   Haar Exists
-- statement:
--   Definitions and structural lemmas for Haar Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/HilbertSchmidtDecay/HaarExists.lean

import Definitions.hex_36.hex_5f.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_AbsoluteL2Bound
import Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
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
open scoped ENNReal InnerProductSpace
namespace CompanionTheory.RgExh.Dec.L
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
def HaarExists : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A → ∃ ν : Measure (PSub ε A), ν.IsHaarMeasure
def KRight : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
    ∀ (i : D × List (Fin n)) (u : (path ⟨D, E, hK.gl⟩ χ ss).V),
      (Continuous fun g : S7.UJ ε => famP σ D E hK.gl χ ss i u (S7.toM g)) ∧
      ∃ (T : Finset ((D × List (Fin n)) × (path ⟨D, E, hK.gl⟩ χ ss).V)) (Cf : ℝ),
        ∀ (g : S7.UJ ε) (k k' : S7.KG ε), ‖famP σ D E hK.gl χ ss i u (S7.toMK k * S7.toM g * S7.toMK k')‖ ^ 2 ≤
          Cf * ∑ p ∈ T, ‖famP σ D E hK.gl χ ss p.1 p.2 (S7.toM g)‖ ^ 2
def Growth : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ → Formalism.MainNotions.S.IsSqIntOn ε σ →
    ∃ M : ℝ, ∀ (i : D × List (Fin n)) (u : (path ⟨D, E, hK.gl⟩ χ ss).V), LevelF ε (famP σ D E hK.gl χ ss i u) (-M)
def Pack : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
    (∀ (i : D × List (Fin n)) (u : (path ⟨D, E, hK.gl⟩ χ ss).V), LevelF ε (famP σ D E hK.gl χ ss i u) 0) →
      L2Embedding ε (path ⟨D, E, hK.gl⟩ χ ss)
def LineChain : Prop :=
  ∀ (m : ℕ) (z : Fin m → ℂ) (R R' : ℝ), R ≤ R' → (∀ k, (z k).re ≠ -R) → ∃ C : ℝ, 0 < C ∧
    ∀ F : Fin (m + 1) → ℝ → ℂ, (∀ (k : Fin m) (t : ℝ), 0 ≤ t →
      HasDerivAt (F k.succ) (z k * F k.succ t + F k.castSucc t) t) → (∀ k, Continuous (F k)) →
      (∀ k, ∫⁻ t in Set.Ioi (0 : ℝ), ‖F k t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * R' * t)) < ⊤) →
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖F (Fin.last m) t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * R * t)) ≤
        ENNReal.ofReal C * (∑ k, ∫⁻ t in Set.Ioc (0 : ℝ) 1, ‖F k t‖ₑ ^ 2 +
          ∫⁻ t in Set.Ioi (0 : ℝ), ‖F 0 t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * R * t)))
def Assembly : Prop :=
  StepChar → AbsoluteL2Bound → Geo → LineFormula → HaarExists → PolyNilPath → N.RightRule → N.LeftRule → KRight → Growth → Pack → Back
end CompanionTheory.RgExh.Dec.L


