-- Prove2me | solution 1 for Noba2021.Bridges.finiteCashDisintegrationToReal
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T17:22:19.659272+00:00
-- url     : https://prove2.me/submissions/0bfa1931-265f-4068-82b3-c7ca41775397

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → ℝ) (J : Ω → ℝ≥0∞) (V : ℝ≥0∞)
    (hb : Measurable b) (hJ : Measurable J)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hJf : ∀ ω, J ω < ⊤)
    (hV : V < ⊤) (h : V = ∫⁻ ω, ENNReal.ofReal (b ω)*J ω ∂P) :
    Integrable (fun ω => b ω*(J ω).toReal) P ∧
      V.toReal = ∫ ω, b ω*(J ω).toReal ∂P := by
  let f (ω : Ω) := b ω*(J ω).toReal
  have hf : Measurable f := hb.mul hJ.ennreal_toReal
  have hp (ω : Ω) : 0 ≤ f ω := mul_nonneg (hb₀ ω) ENNReal.toReal_nonneg
  have hh (ω : Ω) : ENNReal.ofReal (f ω)=ENNReal.ofReal (b ω)*J ω := by
    unfold f
    rw [ENNReal.ofReal_mul (hb₀ ω),ENNReal.ofReal_toReal (hJf ω).ne]
  have hL : (∫⁻ ω, ENNReal.ofReal (f ω) ∂P)=V := by simp_rw [hh,← h]
  have hI : Integrable f P := ⟨hf.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hp)).mpr (hL.trans_lt hV)⟩
  refine ⟨hI,?_⟩
  rw [← hL,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hp) hf.aestronglyMeasurable]
