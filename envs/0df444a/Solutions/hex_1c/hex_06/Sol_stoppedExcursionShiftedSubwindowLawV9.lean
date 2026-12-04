-- Prove2me | solution 1 for stoppedExcursionShiftedSubwindowLawV9
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T10:43:12.977783+00:00
-- url     : https://prove2.me/submissions/b3504c97-625f-4d3f-8919-2afdc21928f5

import Theorems.hex_9c.hex_ce.Thm_stoppedExcursionNormalizedAdjacentProductLawV9
import Theorems.hex_15.hex_57.Thm_stoppedExcursionNormalizedWindowConsistencyV8
import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set Function Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config) (s u H : NNReal) (hH : s+u ≤ H) :
    let E := NNReal × ExcursionMarkV2
    let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
    let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
    let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
    let next (w : Ω) := (((config w).restrict {a : E | s < a.1}).map
        (fun a => (a.1-s,a.2))).restrict {a : E | a.1 ≤ u}
    Measure.map next (Q H) = Measure.map (pre u) (Q u) := by
  dsimp only
  let E := NNReal × ExcursionMarkV2
  let alive (t : NNReal) : Set Ω := {w | (t : WithTop NNReal) < life w}
  let Q (t : NNReal) := (P (alive t))⁻¹ • P.restrict (alive t)
  let pre (t : NNReal) (w : Ω) := (config w).restrict {a : E | a.1 ≤ t}
  let g (a : E) := (a.1-s,a.2)
  let R : Set E := {a | a.1 ≤ u}
  let L : Set E := {a | s < a.1}
  let K : Set E := {a | a.1 ≤ s+u}
  let shift (μ : Measure E) := ((μ.restrict L).map g).restrict R
  let next (w : Ω) := shift (config w)
  have hR : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hL : MeasurableSet L := measurableSet_lt measurable_const measurable_fst
  have hK : MeasurableSet K := measurableSet_le measurable_fst measurable_const
  have hg : Measurable g := (measurable_fst.sub_const s).prodMk measurable_snd
  have hShift : Measurable shift := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [shift,Function.comp_def,Measure.restrict_apply hD,
      Measure.map_apply hg (hD.inter hR),Measure.restrict_apply (hg (hD.inter hR))] using
      Measure.measurable_coe ((hg (hD.inter hR)).inter hL)
  have hPre (t : NNReal) : Measurable (pre t) := by
    apply Measure.measurable_of_measurable_coe
    intro D hD
    simpa only [pre,Function.comp_def,Measure.restrict_apply hD] using
      (Measure.measurable_coe (hD.inter (measurableSet_le measurable_fst measurable_const))).comp hConfig
  have hEq : next = shift ∘ pre (s+u) := by
    funext w
    ext D hD
    have he (μ : Measure E) : shift μ D = μ (g ⁻¹' (D ∩ R) ∩ L) := by
      rw [show shift μ D = (((μ.restrict L).map g).restrict R) D from rfl,
        Measure.restrict_apply hD,Measure.map_apply hg (hD.inter hR),
        Measure.restrict_apply (hg (hD.inter hR))]
    change shift (config w) D = shift ((config w).restrict K) D
    rw [he,he,Measure.restrict_apply ((hg (hD.inter hR)).inter hL)]
    have hSub : g ⁻¹' (D ∩ R) ∩ L ⊆ K := by
      rintro a ⟨⟨_,hu⟩,_⟩
      change a.1-s ≤ u at hu
      change a.1 ≤ s+u
      exact (tsub_le_iff_right.mp hu).trans_eq (add_comm _ _)
    rw [Set.inter_eq_left.mpr hSub]
  have hc : Measure.map (pre (s+u)) (Q H) = Measure.map (pre (s+u)) (Q (s+u)) := by
    have hr := stoppedExcursionNormalizedWindowConsistencyV8 P life term config hLife hConfig q hSurv hReg
      (s+u) (H-(s+u))
    simpa only [Q,Measure.map_smul,add_tsub_cancel_of_le hH] using hr
  have hs : Measure.map next (Q H) = Measure.map next (Q (s+u)) := by
    rw [hEq,← Measure.map_map hShift (hPre _),← Measure.map_map hShift (hPre _),hc]
  have hQ (t : NNReal) : IsProbabilityMeasure (Q t) := by
    constructor
    change (((P (alive t))⁻¹ • P.restrict (alive t)) : Measure Ω) Set.univ = 1
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,
      Set.univ_inter,ENNReal.inv_mul_cancel
        ((hSurv t).trans_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne') (measure_ne_top _ _)]
  letI := hQ s
  letI := hQ u
  letI : IsProbabilityMeasure (Measure.map (pre s) (Q s)) :=
    Measure.isProbabilityMeasure_map (hPre s).aemeasurable
  letI : IsProbabilityMeasure (Measure.map (pre u) (Q u)) :=
    Measure.isProbabilityMeasure_map (hPre u).aemeasurable
  have hAdj : Measure.map (fun w => (pre s w,next w)) (Q (s+u)) =
      (Measure.map (pre s) (Q s)).prod (Measure.map (pre u) (Q u)) :=
    stoppedExcursionNormalizedAdjacentProductLawV9 P life term config hLife hConfig q hSurv hReg s u
  have hh := congrArg (Measure.map Prod.snd) hAdj
  have hNext : Measurable next := hShift.comp hConfig
  rw [Measure.map_map measurable_snd ((hPre s).prodMk hNext),
    Measure.map_snd_prod] at hh
  change Measure.map next (Q (s+u)) = _ at hh
  rw [measure_univ,one_smul] at hh
  exact hs.trans hh
