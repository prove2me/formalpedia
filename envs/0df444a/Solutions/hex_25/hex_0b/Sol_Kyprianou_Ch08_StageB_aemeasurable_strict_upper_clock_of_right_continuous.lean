-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.aemeasurable_strict_upper_clock_of_right_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:48:43.202069+00:00
-- url     : https://prove2.me/submissions/af4ebddb-3405-49c1-be22-6d57fd0e7e44

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Bases

open MeasureTheory Set Filter Topology Kyprianou.Ch08
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) (a : ℝ)
    (hM : ∀ t, Measurable (X t))
    (hR : ∀ᵐ w ∂P, ∀ t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    AEMeasurable (tauPlus X a) P := by
  classical
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense (ℝ≥0)
  letI : Countable S := hSc.to_subtype
  let T := fun w : Ω => ⨅ (s : S), if 0 < (s : ℝ≥0) ∧ a < X s w
      then ((s : ℝ≥0) : WithTop ℝ≥0) else ⊤
  have hT : Measurable T := by
    apply Measurable.iInf
    intro s
    apply Measurable.ite _ measurable_const measurable_const
    by_cases hs : 0 < (s : ℝ≥0)
    · simp only [hs,true_and]
      change MeasurableSet ((X s) ⁻¹' Ioi a)
      exact hM s (measurableSet_Ioi (a := a))
    · simp [hs]
  refine ⟨T,hT,?_⟩
  filter_upwards [hR] with w hw
  change tauPlus X a w = T w
  apply le_antisymm
  · apply le_iInf
    intro s
    split
    · next h => exact sInf_le ⟨s,h.1,rfl,h.2⟩
    · exact le_top
  · apply le_sInf
    rintro _ ⟨u,hu,rfl,huX⟩
    by_contra! hbad
    have hB : ∃ b : ℝ≥0, u < b ∧ (b : WithTop ℝ≥0) ≤ T w := by
      by_cases hb : T w = ⊤
      · exact ⟨u+1,lt_add_of_pos_right u zero_lt_one, hb.symm ▸ le_top⟩
      · obtain ⟨b,hb'⟩ := WithTop.ne_top_iff_exists.mp hb
        exact ⟨b,WithTop.coe_lt_coe.mp (hb' ▸ hbad), hb'.le⟩
    obtain ⟨b,hub,hbT⟩ := hB
    have hN : {v : ℝ≥0 | a < X v w} ∈ 𝓝[Ici u] u := hw u (Ioi_mem_nhds huX)
    have hN' : {v : ℝ≥0 | a < X v w} ∈ 𝓝[>] u :=
      nhdsWithin_mono u Ioi_subset_Ici_self hN
    obtain ⟨v,huv,hV⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hN'
    have hn : (Ioo u (min b v)).Nonempty := nonempty_Ioo.mpr (lt_min hub huv)
    obtain ⟨r,hrI,hrS⟩ := (dense_iff_inter_open.mp hSd) _ isOpen_Ioo hn
    have hr0 : 0 < r := hu.trans hrI.1
    have hrb : r < b := hrI.2.trans_le (min_le_left _ _)
    have hrV : r < v := hrI.2.trans_le (min_le_right _ _)
    have hrX : a < X r w := hV ⟨hrI.1,hrV⟩
    have hrT : T w ≤ (r : WithTop ℝ≥0) := by
      have h := iInf_le (fun s : S => if 0 < (s : ℝ≥0) ∧ a < X s w
        then ((s : ℝ≥0) : WithTop ℝ≥0) else ⊤) ⟨r,hrS⟩
      exact h.trans_eq (if_pos ⟨hr0,hrX⟩)
    exact (lt_irrefl (T w)) (hrT.trans_lt ((WithTop.coe_lt_coe.mpr hrb).trans_le hbT))
