-- Prove2me | solution 1 for Mata2024.Bridges.exitOccupationBoundedByConstant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:54:22.980494+00:00
-- url     : https://prove2.me/submissions/9c8df13e-79eb-492a-82e4-2528813e3db9

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_68.hex_eb.Thm_Mata2024_Bridges_rightContinuousProcessJointVersion
import Theorems.hex_f2.hex_18.Thm_Mata2024_Bridges_shiftedFirstPassagesMeasurable
import Theorems.hex_89.hex_86.Thm_Mata2024_Bridges_occupationOuterIntegrable
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (α b x C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (f : ℝ→ℝ) (hf : Measurable f) (hB : ∀ y, ‖f y‖ ≤ C) :
    |exitOccupation M α b x f| ≤ C * exitOccupation M α b x (fun _ => 1) := by
  classical
  let R (t : ℝ≥0) (ω : Ω) := x+M.X t ω
  let T (ω : Ω) := min (firstAbove R b ω) (firstBelow R 0 ω)
  let c (ω : Ω) (t : ℝ) := if (t.toNNReal:WithTop ℝ≥0)<T ω then Real.exp (-α*t) else 0
  let O (f : ℝ→ℝ) (ω : Ω) := ∫ t in Ici (0:ℝ),c ω t*f (R t.toNNReal ω)
  obtain ⟨V,hmV,hV⟩ := Mata2024.Bridges.rightContinuousProcessJointVersion P M.X
    (fun t => (M.adapted t).mono (F.le t) le_rfl) (M.levy.cadlag_ae.mono (fun _ h t => (h t).1))
  let Y (p : Ω×ℝ) := x+V p
  have hmY : Measurable Y := measurable_const.add hmV
  obtain ⟨hU,hD⟩ := Mata2024.Bridges.shiftedFirstPassagesMeasurable M b x
  have hmT : Measurable (fun ω => (T ω : ℝ≥0∞)) := hU.min hD
  have he : ∀ᵐ ω ∂P, (∀ t : ℝ, R t.toNNReal ω=Y (ω,t)) ∧ T ω=T ω :=
    hV.mono (fun ω ho => ⟨fun t => congrArg (fun y => x+y) (ho t).symm,rfl⟩)
  have I (u : ℝ→ℝ) (A : ℝ) (hA : 0≤A) (hm : Measurable u) (hB : ∀ y,‖u y‖≤A) :
      Integrable (O u) P := by
    have H := Mata2024.Bridges.occupationOuterIntegrable P α hα R Y T T u A hA hm hB hmY hmT he
    convert H using 1
    funext ω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    change (if (t.toNNReal:WithTop ℝ≥0)<T ω then Real.exp (-α*t) else 0)*_ = _
    split_ifs <;> simp_all
  have hIf := I f C hC hf hB
  have hIc := I (fun _ => 1) 1 zero_le_one measurable_const (fun _ => by simp)
  have eq (g : ℝ→ℝ) : exitOccupation M α b x g=∫ ω,O g ω ∂P := by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro ω
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    change (if (t.toNNReal:WithTop ℝ≥0)<T ω then Real.exp (-α*t)*g (R t.toNNReal ω) else 0)=_
    unfold c
    split_ifs <;> simp_all
  have leC : ∀ᵐ ω ∂P, -C*O (fun _ => 1) ω ≤ O f ω ∧ O f ω ≤ C*O (fun _ => 1) ω := by
    filter_upwards [hV] with ω hω
    let μ : Measure ℝ := volume.restrict (Ici (0:ℝ))
    have hc (t : ℝ) : 0≤c ω t := by unfold c; split_ifs <;> positivity
    have hcm : Measurable (c ω) := by
      let k (t : ℝ) := if (t.toNNReal:ℝ≥0∞)<(T ω:ℝ≥0∞) then Real.exp (-α*t) else 0
      have hk : Measurable k := Measurable.ite
        (measurableSet_lt (measurable_coe_nnreal_ennreal.comp measurable_real_toNNReal) measurable_const)
        (by fun_prop) measurable_const
      have hEq : c ω=k := by
        funext t
        have h : (t.toNNReal:WithTop ℝ≥0)<T ω ↔ (t.toNNReal:ℝ≥0∞)<(T ω:ℝ≥0∞) := Iff.rfl
        by_cases H : (t.toNNReal:WithTop ℝ≥0)<T ω
        · simp only [c,k,if_pos H,if_pos (h.mp H)]
        · simp only [c,k,if_neg H,if_neg (h.not.mp H)]
      rwa [hEq]
    have hcI : Integrable (c ω) μ := by
      refine ((integrableOn_Ici_iff_integrableOn_Ioi).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hα) 0)).mono' hcm.aestronglyMeasurable ?_
      apply Eventually.of_forall
      intro t
      rw [Real.norm_eq_abs,abs_of_nonneg (hc t)]
      unfold c
      split_ifs
      · exact le_rfl
      · exact (Real.exp_pos _).le
    have hmR : Measurable (fun t : ℝ => R t.toNNReal ω) := by
      have H : Measurable (fun t : ℝ => Y (ω,t)) := hmY.comp (measurable_const.prodMk measurable_id)
      rw [show (fun t : ℝ => R t.toNNReal ω) = (fun t : ℝ => Y (ω,t)) from
        funext (fun t => (congrArg (fun y => x+y) (hω t)).symm)]
      exact H
    have hU : Integrable (fun t => c ω t*f (R t.toNNReal ω)) μ := by
      refine (hcI.const_mul C).mono' (hcm.mul (hf.comp hmR)).aestronglyMeasurable ?_
      exact Eventually.of_forall fun t => by
        rw [norm_mul,Real.norm_eq_abs (c ω t),abs_of_nonneg (hc t),mul_comm]
        exact mul_le_mul_of_nonneg_right (hB _) (hc t)
    have hL (t : ℝ) : -C*c ω t ≤ c ω t*f (R t.toNNReal ω) := by
      rw [mul_comm (c ω t)]
      exact mul_le_mul_of_nonneg_right ((abs_le.mp (by simpa only [Real.norm_eq_abs] using hB (R t.toNNReal ω))).1) (hc t)
    have hR (t : ℝ) : c ω t*f (R t.toNNReal ω) ≤ C*c ω t := by
      rw [mul_comm (c ω t)]
      exact mul_le_mul_of_nonneg_right ((abs_le.mp (by simpa only [Real.norm_eq_abs] using hB (R t.toNNReal ω))).2) (hc t)
    have H := integral_mono (hcI.const_mul (-C)) hU hL
    have J := integral_mono hU (hcI.const_mul C) hR
    rw [integral_const_mul] at H J
    simpa only [O,mul_one] using And.intro H J
  rw [eq f,eq (fun _ => 1),← integral_const_mul]
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← integral_neg]
    apply integral_mono_ae (hIc.const_mul C).neg hIf
    filter_upwards [leC] with ω ho
    change -(C*O (fun _ => 1) ω)≤O f ω
    rw [← neg_mul]
    exact ho.1
  · exact integral_mono_ae hIf (hIc.const_mul C) (leC.mono (fun _ h => h.2))
