-- Prove2me | solution 1 for stoppedExcursionNormalizedWindowConsistencyV8
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T08:06:09.415745+00:00
-- url     : https://prove2.me/submissions/e6203185-67aa-4267-8204-36235a817e9e

import Definitions.hex_f8.hex_fd.Def_StrictTailRegeneration
import Definitions.hex_c2.hex_31.Def_SurvivalLaw
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem stoppedExcursionSurvivingPrefixConsistencyV8
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (s u : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    P {w | ((s+u : NNReal) : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} =
    P {w | (s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} *
      ENNReal.ofReal (Real.exp (-q*(u : ℝ))) := by
  let E := NNReal × ExcursionMarkV2
  let B : Set (WithTop NNReal × Option ExcursionMarkV2 × Measure E) :=
    {z | (u : WithTop NNReal) < z.1}
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_fst
  have h := hReg s A B hA hB
  have he (x : WithTop NNReal) :
      ((u : WithTop NNReal) < (if x = ⊤ then ⊤ else ((x.untopD 0-s : NNReal) : WithTop NNReal))) ↔
       ((s+u : NNReal) : WithTop NNReal) < x := by
    by_cases ht : x = ⊤
    · simp only [ht,if_true,WithTop.coe_lt_top]
    · obtain ⟨v,hv⟩ := WithTop.ne_top_iff_exists.mp ht
      rw [← hv,if_neg WithTop.coe_ne_top,WithTop.untopD_coe,WithTop.coe_lt_coe,WithTop.coe_lt_coe,
        lt_tsub_iff_right, add_comm]
  convert h using 1
  · congr 1
    ext w
    change _ ↔ ((s : WithTop NNReal) < life w ∧
      (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A ∧
      (u : WithTop NNReal) < (if life w = ⊤ then ⊤ else (((life w).untopD 0-s : NNReal) : WithTop NNReal)))
    rw [he]
    constructor
    · rintro ⟨hLive,hA'⟩
      exact ⟨(WithTop.coe_le_coe.mpr le_self_add).trans_lt hLive,hA',hLive⟩
    · rintro ⟨_,hA',hLive⟩
      exact ⟨hLive,hA'⟩
  · rw [← hSurv u]
    rfl

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (life : Ω → WithTop NNReal) (term : Ω → Option ExcursionMarkV2)
    (config : Ω → Measure (NNReal × ExcursionMarkV2))
    (hLife : Measurable life) (hConfig : Measurable config)
    (q : ℝ) (hSurv : SurvivalLaw P life q)
    (hReg : StrictTailRegeneration P life term config)
    (s u : NNReal) :
    let pre (w : Ω) := (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}
    let alive (r : NNReal) : Set Ω := {w | (r : WithTop NNReal) < life w}
    (P (alive (s+u)))⁻¹ • Measure.map pre (P.restrict (alive (s+u))) =
      (P (alive s))⁻¹ • Measure.map pre (P.restrict (alive s)) := by
  dsimp only
  let R : Set (NNReal × ExcursionMarkV2) := {a | a.1 ≤ s}
  let pre (w : Ω) := (config w).restrict R
  let alive (r : NNReal) : Set Ω := {w | (r : WithTop NNReal) < life w}
  have hRm : MeasurableSet R := measurableSet_le measurable_fst measurable_const
  have hpre : Measurable pre := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    simpa only [pre,Measure.restrict_apply hA,Function.comp_def] using
      (Measure.measurable_coe (hA.inter hRm)).comp hConfig
  have hAlive (r : NNReal) : MeasurableSet (alive r) :=
    measurableSet_lt measurable_const hLife
  change (P (alive (s+u)))⁻¹ • Measure.map pre (P.restrict (alive (s+u))) =
      (P (alive s))⁻¹ • Measure.map pre (P.restrict (alive s))
  let c := ENNReal.ofReal (Real.exp (-q*(u:ℝ)))
  have hc₀ : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hcT : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hTimes : P (alive (s+u)) = P (alive s) * c := by
    have hh := stoppedExcursionSurvivingPrefixConsistencyV8 P life term config q hSurv hReg s u
      Set.univ MeasurableSet.univ
    simpa only [Set.mem_univ,true_and,and_true] using hh
  ext A hA
  rw [Measure.smul_apply,Measure.smul_apply,Measure.map_apply hpre hA,Measure.map_apply hpre hA,
    Measure.restrict_apply (hpre hA),Measure.restrict_apply (hpre hA)]
  have hBoth : P (pre ⁻¹' A ∩ alive (s+u)) = P (pre ⁻¹' A ∩ alive s) * c := by
    have hh := stoppedExcursionSurvivingPrefixConsistencyV8 P life term config q hSurv hReg s u A hA
    simpa only [pre, R, alive, Set.preimage, Set.setOf_and, Set.inter_comm] using hh
  have hi : (P (alive s) * c)⁻¹ = (P (alive s))⁻¹ * c⁻¹ :=
    ENNReal.mul_inv (Or.inr hcT) (Or.inl (measure_ne_top _ _))
  rw [hBoth,hTimes,smul_eq_mul,smul_eq_mul,hi]
  calc
    _ = ((P (alive s))⁻¹ * P (pre ⁻¹' A ∩ alive s)) * (c⁻¹*c) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hc₀ hcT,mul_one]

