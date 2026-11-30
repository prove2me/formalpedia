-- Prove2me | Definitions.hex_0f.hex_bf.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_RightRule
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-30T15:53:06.255192+00:00
-- url     : https://prove2.me/theorems/0fbf2a9c-7f6a-52d2-98a1-a2bf3a47f2bb
-- title:
--   Right Rule
-- statement:
--   Definitions and structural lemmas for Right Rule, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/LineFormulas/RightRule.lean

import Definitions.hex_df.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_KeepsMul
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
namespace CompanionTheory.RgExh.Dec.N
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec ReciprocityTheory.ChartRestriction.DS
def OdeA : Prop :=
  ∀ (z : ℂ) (s : ℝ), z.re < s → ∀ f g : ℝ → ℂ, (∀ t, 0 ≤ t → HasDerivAt f (z * f t + g t) t) → Continuous g →
    (∫⁻ t in Set.Ioi (0 : ℝ), ‖g t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s * t))) < ⊤ →
    (∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s * t))) < ⊤
def OdeB : Prop :=
  ∀ (z : ℂ) (s s' : ℝ), s < z.re → s' ≤ z.re → ∀ f g : ℝ → ℂ, (∀ t, 0 ≤ t → HasDerivAt f (z * f t + g t) t) →
    Continuous g →
    (∫⁻ t in Set.Ioi (0 : ℝ), ‖g t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s * t))) < ⊤ →
    (∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s' * t))) < ⊤ →
    (∫⁻ t in Set.Ioi (0 : ℝ), ‖f t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-2 * s * t))) < ⊤
def RightRule : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
    ∀ (i : D × List (Fin n)) (u : (path ⟨D, E, hK.gl⟩ χ ss).V) (X : Matrix (Fin n) (Fin n) ℂ), Formalism.REAL.inG ε X →
      ∀ g, Formalism.REAL.inUJ ε g →
        HasDerivAt (fun t : ℝ => (famP σ D E hK.gl χ ss i u) (g * NormedSpace.exp ((t : ℂ) • X)))
          ((famP σ D E hK.gl χ ss i (∑ a, ∑ b, X a b • (path ⟨D, E, hK.gl⟩ χ ss).E a b u)) g) 0
def LeftRule : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E) (χ : Fin n → ℂ) (ss : List (Fin n)),
    Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
    ∀ i : D × List (Fin n), ∃ l : Fin n → Fin n → (D × List (Fin n)) →₀ ℂ,
      ∀ (a b : Fin n) (u : (path ⟨D, E, hK.gl⟩ χ ss).V) (g : Matrix (Fin n) (Fin n) ℂ), Formalism.REAL.inUJ ε g →
        (famP σ D E hK.gl χ ss i ((path ⟨D, E, hK.gl⟩ χ ss).E a b u)) g =
          ∑ c, ∑ d, (g * Matrix.single a b (1 : ℂ) * g⁻¹ : Matrix (Fin n) (Fin n) ℂ) c d *
            (l c d).sum fun i' r => r * (famP σ D E hK.gl χ ss i' u) g
end CompanionTheory.RgExh.Dec.N


