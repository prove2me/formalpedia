-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.p2m810_lower_restart_finite_truncation
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:42:33.606848+00:00
-- url     : https://prove2.me/submissions/52239a3c-c417-4798-b2a6-ea278a5d8e53

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_9e.hex_f5.Thm_Kyprianou_Ch08_StageB_sourceSNModelCompletionV1
import Theorems.hex_6e.hex_26.Thm_Kyprianou_Ch08_StageB_sourceLowerRestartFiniteOnCompleteV1
import Theorems.hex_bd.hex_0c.Thm_Kyprianou_Ch08_StageB_realIntegralDescendsFromCompletionV1

open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (q x a ε b : ℝ) (n : ℕ)
    (hq : 0 ≤ q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x ≤ a)
    (hε : 0 < ε) (hb : 0 < b) (hxb : x ≤ b) :
    let u := fun ω => tauPlus (shifted D.X (x+ε)) (b+ε) ω
    let v := fun ω => tauMinus (shifted D.X (x+ε)) 0 ω
    let r : Ω → ℝ≥0 := fun ω => match v ω with
      | ⊤ => 0
      | (s : ℝ≥0) => s
    let lowerN := fun ω =>
      if v ω < u ω ∧ v ω ≤ n then
        discountedAt q (v ω) *
          discountedAt q (reflectedInfExit
            (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω)
      else 0
    let weightN := fun ω =>
      if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
    Integrable lowerN P ∧
      (∫ ω, lowerN ω ∂P) =
        (∫ ω, weightN ω ∂P) *
          (∫ ω, discountedAt q (reflectedInfExit D.X 0 a ω) ∂P) := by
  letI : IsProbabilityMeasure P.completion := ⟨by
    change P (Set.univ : Set Ω) = 1
    exact measure_univ⟩
  obtain ⟨Dc, hX, _, _⟩ := sourceSNModelCompletionV1 Ω P D
  let u := tauPlus (shifted D.X (x+ε)) (b+ε)
  let v := tauMinus (shifted D.X (x+ε)) 0
  let r : Ω → ℝ≥0 := fun ω => match v ω with
    | ⊤ => 0
    | (s : ℝ≥0) => s
  let L : Ω → ℝ := fun ω => if v ω < u ω ∧ v ω ≤ n then
    discountedAt q (v ω) *
      discountedAt q (reflectedInfExit (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω)
    else 0
  let W : Ω → ℝ := fun ω => if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
  let Q : Ω → ℝ := fun ω => discountedAt q (reflectedInfExit D.X 0 a ω)
  have hC : Integrable L P.completion ∧ Integrable W P.completion ∧
      Integrable Q P.completion ∧
      (∫ ω, L ω ∂P.completion) =
        (∫ ω, W ω ∂P.completion) * (∫ ω, Q ω ∂P.completion) := by
    have hh := sourceLowerRestartFiniteOnCompleteV1
      (NullMeasurableSpace Ω P) P.completion Dc q x a ε b n hq ha
    rw [hX] at hh
    convert hh using 1 <;> (dsimp [L, W, Q, u, v, r]; congr! 10)
  obtain ⟨hL, hW, hQ, hProd⟩ := hC
  have hL' := realIntegralDescendsFromCompletionV1 P L hL
  have hW' := realIntegralDescendsFromCompletionV1 P W hW
  have hQ' := realIntegralDescendsFromCompletionV1 P Q hQ
  change Integrable L P ∧ (∫ ω, L ω ∂P) = (∫ ω, W ω ∂P) * (∫ ω, Q ω ∂P)
  exact ⟨hL'.1, by simpa only [hL'.2, hW'.2, hQ'.2] using hProd⟩
