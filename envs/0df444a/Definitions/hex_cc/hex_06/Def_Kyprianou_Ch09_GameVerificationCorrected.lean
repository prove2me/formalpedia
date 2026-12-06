-- Prove2me | Definitions.hex_cc.hex_06.Def_Kyprianou_Ch09_GameVerificationCorrected
-- name    : Kyprianou_Ch09_GameVerificationCorrected
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T19:18:50.46667+00:00
-- url     : https://prove2.me/theorems/cc06cb48-3c40-5573-bcca-813a65c40998
-- title:
--   Corrected source Dynkin game verification with both terminal conditions
-- statement:
--   The six source verification conditions imply the genuine saddle if the discounted upper reward has an integrable time-uniform envelope and the relevant lower and candidate-value limits equal the terminal payoff on the two candidate-infinity events.
-- source:
--   Kyprianou (2006), Chapter 9, Lemma 9.13.

import Definitions.hex_d3.hex_d2.Def_Kyprianou_Ch09_SourceVerification

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open Kyprianou.Ch09.B1
open scoped NNReal

namespace Kyprianou.Ch09

/-- Corrected Lemma 9.13 with a genuine integrable upper envelope and the
two candidate-specific double-infinity terminal conditions. Finite ties
continue to use the lower payoff. -/
noncomputable def gameSaddleVerificationV2 : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (q : ℝ) (G H V : ℝ → ℝ)
    (τs σs : ℝ → Ω → WithTop ℝ≥0) (termG termH : ℝ → Ω → ℝ)
    (hX : SourceModel P X F) (hq : 0 ≤ q) (hGH : GamePayoffDomain G H)
    (hEnvelope : ∀ x : ℝ, ∃ M : Ω → ℝ, Integrable M P ∧
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, Real.exp (-q*(t:ℝ)) * H (x + X t w) ≤ M w)
    (hTermG : ∀ x, ∀ᵐ w ∂P, σs x w = ⊤ →
      Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * G (x + X t w)) atTop (𝓝 (termG x w)))
    (hTermV : ∀ x, ∀ᵐ w ∂P, τs x w = ⊤ →
      Tendsto (fun t : ℝ≥0 => Real.exp (-q*(t:ℝ)) * V (x + X t w)) atTop (𝓝 (termG x w)))
    (hτs : ∀ x, AdmissibleStop F (τs x)) (hσs : ∀ x, AdmissibleStop F (σs x))
    (hLo : ∀ x : ℝ, G x ≤ V x) (hHi : ∀ x : ℝ, V x ≤ H x)
    (hMG : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, τs x w = ↑t → V (x + X t w) = G (x + X t w))
    (hMH : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, σs x w = ↑t → V (x + X t w) = H (x + X t w))
    (hSub : ∀ x, Submartingale (stoppedDiscountedValue X V q x (τs x)) F P)
    (hSuper : ∀ x, Supermartingale (stoppedDiscountedValue X V q x (σs x)) F P)
    (hRτ : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => stoppedDiscountedValue X V q x (τs x) s w) (Ici t) t)
    (hRσ : ∀ x, ∀ᵐ w ∂P, ∀ t : ℝ≥0, ContinuousWithinAt
      (fun s : ℝ≥0 => stoppedDiscountedValue X V q x (σs x) s w) (Ici t) t),
    ∀ x : ℝ,
      genericGameValue P F X G H q x (termG x) (termH x) = V x ∧
      (∀ τ σ : Ω → WithTop ℝ≥0, AdmissibleStop F τ → AdmissibleStop F σ →
        (∫ w, gameGain X G H q x (termG x) (termH x) τ (σs x) w ∂P) ≤
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) (σs x) w ∂P) ∧
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) (σs x) w ∂P) ≤
        (∫ w, gameGain X G H q x (termG x) (termH x) (τs x) σ w ∂P))

end Kyprianou.Ch09


