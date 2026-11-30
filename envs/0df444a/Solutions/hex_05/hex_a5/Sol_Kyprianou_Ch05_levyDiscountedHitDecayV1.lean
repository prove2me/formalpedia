-- Prove2me | solution 1 for Kyprianou.Ch05.levyDiscountedHitDecayV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T10:31:03.025725+00:00
-- url     : https://prove2.me/submissions/1796c3f9-e931-41a5-bc67-792c884338cf

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_bd.hex_bf.Thm_Kyprianou_Ch05_discountedHitPayoffHorizonBoundV1
import Mathlib.Tactic.Positivity
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Tightness of each compact-time range and the finite-horizon payoff estimate imply that the discounted hitting mean tends to zero at spatial infinity. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (H : ℝ → ℝ≥0∞)
    (hH : ∀ x, H x = ∫⁻ w, ⨆ t : Ioi (0 : ℝ≥0),
      if X t w = x then ENNReal.ofReal (Real.exp (-((t : ℝ≥0) : ℝ))) else 0 ∂P)
    (hTight : ∀ (T : ℝ≥0) (ε : ℝ≥0∞), 0 < ε →
      ∃ (R : ℝ) (B : Set Ω), 0 ≤ R ∧ MeasurableSet B ∧ P B < ε ∧
        (∀ᵐ w ∂P, w ∉ B → ∀ t ∈ Icc 0 T, |X t w| ≤ R)) :
    ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : ℝ, R < |x| → H x < ENNReal.ofReal a := by
  intro a ha
  have ha2 : 0 < a / 2 := div_pos ha zero_lt_two
  have hev := (tendsto_order.1 Real.tendsto_exp_neg_atTop_nhds_zero).2 (a / 2) ha2
  obtain ⟨T, hT, hT0⟩ := (hev.and (eventually_ge_atTop (0 : ℝ))).exists
  let S : ℝ≥0 := ⟨T, hT0⟩
  obtain ⟨R, B, hR, hB, hprob, hbound⟩ :=
    hTight S (ENNReal.ofReal (a / 2)) (ENNReal.ofReal_pos.mpr ha2)
  refine ⟨R, ?_⟩
  intro x hx
  have hc : ∀ᵐ w ∂P, ∀ t ∈ Icc (0 : ℝ≥0) S, X t w = x → w ∈ B := by
    filter_upwards [hbound] with w hw t ht he
    by_contra hnot
    exact (not_le_of_gt hx) (he ▸ hw hnot t ht)
  rw [hH x]
  refine (Kyprianou.Ch05.discountedHitPayoffHorizonBoundV1 P X x S B hB hc).trans_lt ?_
  have hh : ENNReal.ofReal (Real.exp (-(S : ℝ))) ≤ ENNReal.ofReal (a / 2) :=
    ENNReal.ofReal_le_ofReal hT.le
  calc
    P B + ENNReal.ofReal (Real.exp (-(S : ℝ))) ≤ P B + ENNReal.ofReal (a / 2) :=
      add_le_add (le_refl (P B)) hh
    _ < ENNReal.ofReal (a / 2) + ENNReal.ofReal (a / 2) :=
      ENNReal.add_lt_add_right ENNReal.ofReal_ne_top hprob
    _ = ENNReal.ofReal a := by
      rw [← ENNReal.ofReal_add ha2.le ha2.le, add_halves]

