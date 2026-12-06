-- Prove2me | Definitions.hex_1f.hex_bf.Def_Kyprianou_Ch09_GameRegimesExplicitTerminal
-- name    : Kyprianou_Ch09_GameRegimesExplicitTerminal
-- status  : Definition
-- author  : @WillR
-- created : 2026-12-05T21:22:27.127643+00:00
-- url     : https://prove2.me/theorems/1fbfe8a2-6d23-5461-a494-157f7e06f880
-- title:
--   Separate terminal-payoff conventions for the two McKean game regimes
-- statement:
--   High penalty: both players never stopping pays zero, and the ordinary perpetual put remains the value. Low penalty: both players never stopping pays the penalty δ, as in the published repair. The finite payoffs and holder-priority ties are unchanged.
-- source:
--   Kyprianou (2006), Chapter 9, Theorem 9.14; Baurdoux and Kyprianou (2008), §10.

import Definitions.hex_c7.hex_90.Def_Kyprianou_Ch09_SourceGame

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch09.B1

/-- The lower payoff at both infinite stopping times is explicit. The
upper gain cannot be selected at an infinite σ, since σ < τ excludes it. -/
noncomputable def penalisedPutGameWithTerminal {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K δ x terminal : ℝ) : ℝ :=
  putGameValue P F X K δ x (fun _ => terminal) (fun _ => δ)

def PutGameSaddleWithTerminal {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω)
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (K δ x terminal : ℝ)
    (τstar σstar : Ω → WithTop ℝ≥0) : Prop :=
  AdmissibleStop F τstar ∧ AdmissibleStop F σstar ∧
    (∀ τ : Ω → WithTop ℝ≥0, AdmissibleStop F τ →
      (∫ ω, gameGain X (putGain K) (fun z => putGain K z + δ)
        0 x (fun _ => terminal) (fun _ => δ) τ σstar ω ∂P) ≤
      (∫ ω, gameGain X (putGain K) (fun z => putGain K z + δ)
        0 x (fun _ => terminal) (fun _ => δ) τstar σstar ω ∂P)) ∧
    (∀ σ : Ω → WithTop ℝ≥0, AdmissibleStop F σ →
      (∫ ω, gameGain X (putGain K) (fun z => putGain K z + δ)
        0 x (fun _ => terminal) (fun _ => δ) τstar σstar ω ∂P) ≤
      (∫ ω, gameGain X (putGain K) (fun z => putGain K z + δ)
        0 x (fun _ => terminal) (fun _ => δ) τstar σ ω ∂P))

end Kyprianou.Ch09.B1

namespace Kyprianou.Ch09

/-- The high and low penalty results refer to explicitly different
terminal-payoff conventions. In the high regime neither stopping pays
zero, so the ordinary American put remains the value. The published
low-penalty repair pays δ when both players never stop; all finite
contract payments, including exercise precedence in a tie, stay fixed.
This is not a single payoff rule for all δ. -/
noncomputable def gameTwoPenaltyRegimesWithExplicitConventions : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ)
    (d : ℝ) (S : ℝ≥0 → Ω → ℝ) (jumpMeasure : Measure ℝ)
    (K δ : ℝ) (W : ℝ → ℝ)
    (hX : B1.SourceModel P X F)
    (hBV : B1.IsBVNegativeLevy P X ψ d S jumpMeasure)
    (hJump : jumpMeasure ≠ 0)
    (hMean : Integrable (fun ω => S 1 ω) P)
    (hDrift : 0 < (∫ ω, S 1 ω ∂P) ∧
      (∫ ω, S 1 ω ∂P) < d)
    (hPsi : 0 < ψ 1) (hK : 0 < K) (hδ : 0 < δ)
    (hW : B1.IsScale ψ 0 W),
    let ψprime := d - (∫ ω, S 1 ω ∂P)
    let zMcKean := B1.gameLowerBarrier K ψprime (ψ 1)
    let critical := B1.gameCriticalPenalty K ψprime (ψ 1) W
    (0 ≤ critical) ∧
    (critical ≤ δ →
      ∀ x : ℝ,
        B1.penalisedPutGame P F X K δ x =
          B1.putGameCandidate K (ψ 1) zMcKean x W ∧
        B1.PutGameSaddle P F X K δ x
          (fun ω => B1.firstStrictBelow
            (fun t ξ => x + X t ξ) zMcKean ω)
          (fun _ => ⊤)) ∧
    (0 < δ ∧ δ < critical →
      ∃! z : ℝ,
        zMcKean < z ∧ z < Real.log K ∧
        B1.gamePenaltyAt K (ψ 1) z W = δ ∧
        (∀ x : ℝ,
          B1.penalisedPutGameWithTerminal P F X K δ x δ =
            B1.putLowPenaltyValue K (ψ 1) z δ x W ∧
          B1.PutGameSaddleWithTerminal P F X K δ x δ
            (fun ω => B1.firstStrictBelow
              (fun t ξ => x + X t ξ) z ω)
            (fun ω => B1.firstStrictAbove
              (fun t ξ => x + X t ξ) (Real.log K) ω)))

end Kyprianou.Ch09


