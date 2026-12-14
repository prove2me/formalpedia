-- Prove2me | solution 1 for HumanAIComp.Bound.eps_one_case
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:03.736249+00:00
-- url     : https://prove2.me/submissions/4d0d75fc-00eb-4df4-978a-50dbaf1e4638

import Mathlib
import Definitions.hex_59.hex_50.Def_MongeKantorovichYao_Defs
import Definitions.hex_59.hex_69.Def_HumanAIComp_Bound_MakarovBound

open MeasureTheory ProbabilityTheory HumanAIComp.Bound

theorem solution (μa μb : Measure ℝ) [IsProbabilityMeasure μa] [IsProbabilityMeasure μb]
    (δ : ℝ) (hδ : 0 ≤ δ) (hε : makarovBound δ μa μb = 1) :
    ∀ π ∈ MongeKantorovichYao.transferencePlans μa μb, ∀ᵐ p ∂π, δ < p.2 - p.1 := by
  rintro π ⟨hπ, ha, hb⟩
  let E := {p : ℝ × ℝ | δ < p.2 - p.1}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (measurable_snd.sub measurable_fst)
  have hbound : makarovBound δ μa μb ≤ π.real E := by
    unfold makarovBound
    apply ciSup_le
    intro t
    rw [cdf_eq_real, cdf_eq_real, ← ha, ← hb,
      map_measureReal_apply measurable_fst measurableSet_Iic,
      map_measureReal_apply measurable_snd measurableSet_Iic, sub_le_iff_le_add]
    refine le_trans ?_ (measureReal_union_le _ _)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro p hp
    change p.1 ≤ t at hp
    change δ < p.2 - p.1 ∨ p.2 ≤ t + δ
    exact or_iff_not_imp_right.mpr fun h =>
      lt_sub_iff_add_lt'.mpr ((add_le_add_left hp δ).trans_lt (lt_of_not_ge h))
  rw [hε] at hbound
  exact (mem_ae_iff_prob_eq_one hE).mpr
    ((ENNReal.toReal_eq_one_iff _).mp (le_antisymm measureReal_le_one hbound))
