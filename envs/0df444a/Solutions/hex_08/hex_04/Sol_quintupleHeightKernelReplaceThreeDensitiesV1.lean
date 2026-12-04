-- Prove2me | solution 1 for quintupleHeightKernelReplaceThreeDensitiesV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T22:10:01.771765+00:00
-- url     : https://prove2.me/submissions/07724d53-fdc4-4737-95a5-4fd446516ca5

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    (Pi : Measure ℝ) [SFinite Pi] (x : ℝ) (Au Av Ay : Set ℝ)
    (hu : MeasurableSet Au) (hv : MeasurableSet Av) (hy : MeasurableSet Ay)
    (p q j : ℝ → ENNReal) (hp : Measurable p) (hq : Measurable q) (hj : Measurable j)
    (hPi : Pi.restrict (Ioi 0) = (volume.restrict (Ioi (0:ℝ))).withDensity j) :
    let U := (volume.restrict (Ioi (0:ℝ))).withDensity p
    let D := (volume.restrict (Ioi (0:ℝ))).withDensity q
    (∫⁻ h : ℝ in Icc 0 x, (∫⁻ d : ℝ in Ici 0,
      (if x-h ∈ Ay ∧ x-h+d ∈ Av then
        Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0) ∂D) ∂U) =
    ∫⁻ h : ℝ in {h | x-h ∈ Ay}∩Icc 0 x,
      (∫⁻ d : ℝ in {d | x-h+d ∈ Av}∩Ici 0,
        (∫⁻ z : ℝ in {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d),
          p h * q d * j z ∂volume) ∂volume) ∂volume := by
  let U := (volume.restrict (Ioi (0:ℝ))).withDensity p
  let D := (volume.restrict (Ioi (0:ℝ))).withDensity q
  let S : Set ℝ := {h | x-h ∈ Ay}
  let T (h : ℝ) : Set ℝ := {d | x-h+d ∈ Av}
  let R (h d : ℝ) : Set ℝ := {z | z-(x-h+d) ∈ Au} ∩ Ioi (x-h+d)
  let K (h d : ℝ) := Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au}
  have hS : MeasurableSet S := hy.preimage (by fun_prop)
  have hT (h : ℝ) : MeasurableSet (T h) := hv.preimage (by fun_prop)
  have hR (h d : ℝ) : MeasurableSet (R h d) := (hu.preimage (by fun_prop)).inter measurableSet_Ioi
  have hCurried : Measurable (Function.uncurry K) := by
    let z (p : (ℝ × ℝ) × ℝ) := p.2-(x-p.1.1+p.1.2)
    have hz : Measurable z := by unfold z; fun_prop
    let E : Set ((ℝ × ℝ) × ℝ) := {p | 0 < z p ∧ z p ∈ Au}
    have he : MeasurableSet E := (measurableSet_lt measurable_const hz).inter (hz hu)
    exact measurable_measure_prodMk_left (ν := Pi) he
  let H (h : ℝ) := ∫⁻ d : ℝ in Ici 0, (T h).indicator (K h) d ∂D
  have hH : Measurable H := by
    let E : Set (ℝ × ℝ) := {w | x-w.1+w.2 ∈ Av}
    have he : MeasurableSet E := hv.preimage (by fun_prop)
    have heq : H =
        (fun h : ℝ => ∫⁻ d in Ici 0, E.indicator (Function.uncurry K) (h,d) ∂D) := by
      funext h
      apply lintegral_congr
      intro d
      rfl
    rw [heq]
    exact (hCurried.indicator he).lintegral_prod_right'
  have hE (h : ℝ) :
      (∫⁻ d : ℝ in Ici 0,
        (if x-h ∈ Ay ∧ x-h+d ∈ Av then
          Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0) ∂D) = S.indicator H h := by
    by_cases hh : h ∈ S
    · have hY : x-h ∈ Ay := hh
      rw [Set.indicator_of_mem hh]
      apply lintegral_congr
      intro d
      simp [K,Set.indicator_apply,T,hY]
    · have hY : x-h ∉ Ay := hh
      simp [Set.indicator_of_notMem hh,hY]
  have hMove (W : Set ℝ) (hW : MeasurableSet W) (B : Set ℝ) (hB : MeasurableSet B)
      (hb : B ⊆ Ici 0) :
      ((volume : Measure ℝ).restrict (Ioi 0)).restrict (W∩B) = volume.restrict (W∩B) := by
    rw [restrict_Ioi_eq_restrict_Ici,Measure.restrict_restrict (hW.inter hB),
      inter_eq_left.mpr (fun _ hw => hb hw.2)]
  change (∫⁻ h : ℝ in Icc 0 x, (∫⁻ d : ℝ in Ici 0,
      (if x-h ∈ Ay ∧ x-h+d ∈ Av then
        Pi {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} else 0) ∂D) ∂U) = _
  simp_rw [hE]
  rw [lintegral_indicator hS,Measure.restrict_restrict hS]
  rw [show U = (volume.restrict (Ioi (0:ℝ))).withDensity p from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp hH (hS.inter measurableSet_Icc),
    hMove S hS (Icc 0 x) measurableSet_Icc (fun _ hh => hh.1)]
  apply setLIntegral_congr_fun (hS.inter measurableSet_Icc)
  intro h hh
  have hx0 : 0 ≤ x-h := sub_nonneg.mpr hh.2.2
  have hK (d : ℝ) (hd : 0 ≤ d) : K h d = ∫⁻ z in R h d, j z ∂volume := by
    have hb : R h d ⊆ Ioi 0 := by
      intro z hz
      exact lt_of_le_of_lt (add_nonneg hx0 hd) hz.2
    have hRR : {z : ℝ | 0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au} = R h d := by
      ext z
      change (0 < z-(x-h+d) ∧ z-(x-h+d) ∈ Au) ↔
        (z-(x-h+d) ∈ Au ∧ x-h+d < z)
      exact ⟨fun h => ⟨h.2,sub_pos.mp h.1⟩,fun h => ⟨sub_pos.mpr h.2,h.1⟩⟩
    unfold K
    rw [hRR]
    calc
      Pi (R h d) = (Pi.restrict (Ioi 0)) (R h d) := by
        rw [Measure.restrict_apply (hR h d),inter_eq_left.mpr hb]
      _ = _ := by
        rw [hPi,withDensity_apply _ (hR h d),Measure.restrict_restrict (hR h d),inter_eq_left.mpr hb]
  have hm : Measurable (K h) := hCurried.comp (measurable_const.prodMk measurable_id)
  change p h * H h = _
  unfold H
  rw [lintegral_indicator (hT h),Measure.restrict_restrict (hT h)]
  rw [show D = (volume.restrict (Ioi (0:ℝ))).withDensity q from rfl,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hq hm ((hT h).inter measurableSet_Ici),
    hMove (T h) (hT h) (Ici 0) measurableSet_Ici Subset.rfl,
    ← lintegral_const_mul _ (hq.mul hm)]
  apply setLIntegral_congr_fun ((hT h).inter measurableSet_Ici)
  intro d hd
  change p h * (q d * K h d) = ∫⁻ z in R h d, p h * q d * j z ∂volume
  rw [hK d hd.2,lintegral_const_mul _ hj,mul_assoc]
