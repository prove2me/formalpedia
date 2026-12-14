-- Prove2me | solution 1 for HumanAIComp.Bound.eq_6
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:58:43.809211+00:00
-- url     : https://prove2.me/submissions/a25ebac3-9972-41b5-92e1-2d35dad83815

import Mathlib
import Definitions.hex_59.hex_50.Def_MongeKantorovichYao_Defs
import Definitions.hex_59.hex_69.Def_HumanAIComp_Bound_MakarovBound

open MeasureTheory ProbabilityTheory

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (a b : Ω → ℝ) (ha : Measurable a) (hb : Measurable b) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∀ t : ℝ,
      (1 - cdf (P.map b) (t + δ)) + cdf (P.map a) t - 1 ≤ P.real {ω | t + δ < b ω ∧ a ω ≤ t} ∧
      (1 - cdf (P.map b) (t + δ)) + cdf (P.map a) t - 1 = cdf (P.map a) t - cdf (P.map b) (t + δ) := by
  intro t
  have h : (1 - cdf (P.map b) (t + δ)) + cdf (P.map a) t - 1 =
      cdf (P.map a) t - cdf (P.map b) (t + δ) := by ring
  refine ⟨h.trans_le ?_, h⟩
  have hpa : IsProbabilityMeasure (P.map a) := Measure.isProbabilityMeasure_map ha.aemeasurable
  have hpb : IsProbabilityMeasure (P.map b) := Measure.isProbabilityMeasure_map hb.aemeasurable
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply ha measurableSet_Iic,
    map_measureReal_apply hb measurableSet_Iic, sub_le_iff_le_add]
  refine le_trans ?_ (measureReal_union_le _ _)
  refine measureReal_mono ?_
  intro ω hω
  rcases lt_or_ge (t + δ) (b ω) with hlt | hle
  · exact Or.inl ⟨hlt, hω⟩
  · exact Or.inr hle
