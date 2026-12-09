-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.positiveDiscountScaleExists
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:54:20.848267+00:00
-- url     : https://prove2.me/submissions/c4eb28ba-7912-4fb3-89d1-e1d88aede65d

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_e9.hex_1b.Thm_Noba2018_Periodic_Bridges_positive_root_and_scale_transform_domain
import Theorems.hex_bb.hex_ca.Thm_Kyprianou_Ch10_Exercise102Repair_chapter_eight_source_model_of_avram
import Theorems.hex_45.hex_2a.Thm_Kyprianou_Ch10_Exercise102Repair_avram_source_is_levy_process
import Theorems.hex_14.hex_1a.Thm_LoeffenRenaud2010_Bridges_canonical_real_path_law
import Theorems.hex_3e.hex_c7.Thm_LoeffenRenaud2010_Bridges_positive_exponent_not_antitone
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_f9.hex_71.Thm_AvramDividend_Classical_p2m81_bv_driftpos_eventual_psi_above_no_standing_public
import Theorems.hex_f0.hex_6e.Thm_AvramDividend_Classical_chat04_psi_eventually_gt_of_unbounded_variation
import Mathlib.Tactic
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : UsualRiskModel L)
    (q : ℝ) (hq : 0 < q) :
    ∃ W : ℝ → ℝ, IsScaleFunction L q W ∧ Measurable W := by
  classical
  have H : ∃ t : ℝ, 0 ≤ t ∧ ∀ θ : ℝ, t ≤ θ → q < L.ψ θ := by
    by_cases h : L.BoundedVariation
    · have hd : 0 < L.drift := lt_of_not_ge (fun hl => hL.1 ⟨h,Or.inl hl⟩)
      exact p2m81_bv_driftpos_eventual_psi_above_no_standing_public L q hq hd h
    · exact chat04_psi_eventually_gt_of_unbounded_variation L q hq h
  obtain ⟨t,ht,hT⟩ := H
  obtain ⟨S,mS,κ,hκ,F,Y,hpath,hc,hσ,hν⟩ := LoeffenRenaud2010.Bridges.canonical_real_path_law L
  letI : MeasurableSpace S := mS
  let Q : Measure S := P.map κ
  letI : IsProbabilityMeasure Q := Y.isProbability
  have hψ (r : ℝ) : L.ψ r = Y.ψ r := by
    unfold SpectrallyNegativeLevy.ψ
    rw [hc,hσ,hν]
  have hNA := LoeffenRenaud2010.Bridges.positive_exponent_not_antitone Y t ht
    (by rw [← hψ]; exact hq.trans (hT t le_rfl))
  have hYm (u : ℝ≥0) : Measurable (Y.X u) := (Y.adapted u).mono (F.le u) le_rfl
  have hJ : Measurable (fun z : ℝ≥0 × S => Y.X z.1 z.2) :=
    rightContinuous_measurable_sections_joint_evaluation Y.X hYm (fun w u => Y.rightCont w u)
  have hLev := Kyprianou.Ch10.Exercise102Repair.avram_source_is_levy_process Q F Y
  obtain ⟨D,hDY,hD⟩ :=
    Kyprianou.Ch10.Exercise102Repair.chapter_eight_source_model_of_avram
      Q F Y hLev hJ hNA L.ψ (fun r _ => hψ r)
  obtain ⟨ψ,U,hLap,hU,_,_,_,_⟩ := source_result8_1_v2 S Q D
  have hIdent (s : ℝ) (hs : 0 ≤ s) : L.ψ s = ψ s :=
    ((hD s 1 hs (by norm_num)).2).trans ((hLap s 1 hs (by norm_num)).2).symm
  have hN : Noba2018.Periodic.RiskModel L := by
    refine ⟨hL.1, ⟨?_⟩, hL.2.2⟩
    intro t
    rw [Filtration.rightCont_eq_of_neBot_nhdsGT, hL.2.1 t, iInf_subtype]
    exact le_rfl
  have H := Noba2018.Periodic.Bridges.positive_root_and_scale_transform_domain L hN q hq
  have hUq := hU q hq.le
  have hΦ : Phi ψ q = phi L q := by
    unfold Phi RightRootSet phi
    congr 1
    ext z
    constructor
    · rintro ⟨hz,he⟩
      exact ⟨hz,(hIdent z hz).trans he⟩
    · rintro ⟨hz,he⟩
      exact ⟨hz,(hIdent z hz).symm.trans he⟩
  refine ⟨U q,⟨hUq.2.1,fun y _ => hUq.2.2.1 y,hUq.2.2.2.1,hUq.2.2.2.2.1,?_⟩,?_⟩
  · intro s hs hp
    have hh : Phi ψ q < s := by rw [hΦ]; exact (H.2.2 s hs).2 hp
    have hu := hUq.2.2.2.2.2 s hs hh
    simpa only [neg_mul,← hIdent s hs] using hu
  · have hh : U q = (Ici (0 : ℝ)).piecewise (U q) (fun _ => 0) := by
      funext y
      by_cases hy : y ∈ Ici (0:ℝ)
      · simp [Set.piecewise,hy]
      · simp [Set.piecewise,hy,hUq.2.1 y (lt_of_not_ge hy)]
    rw [hh]
    exact hUq.2.2.2.1.measurable_piecewise continuousOn_const measurableSet_Ici
