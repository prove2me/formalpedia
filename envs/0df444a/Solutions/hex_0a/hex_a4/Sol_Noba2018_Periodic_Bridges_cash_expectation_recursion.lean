-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.cash_expectation_recursion
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:00:22.25513+00:00
-- url     : https://prove2.me/submissions/e7ce95b9-b3c8-4499-acf2-e6bba9f20cbe

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic
import Definitions.hex_cb.hex_35.Def_Noba2018_Periodic_PathRestart
import Theorems.hex_c6.hex_10.Thm_Noba2018_Periodic_PathRestart_pathwise_splice
open MeasureTheory Set Filter Noba2018.Periodic.PathRestart
open scoped NNReal ENNReal _root_.Classical
set_option autoImplicit false
noncomputable section
open MeasureTheory Set

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (K : Measure ℝ) (q x b : ℝ)
    (X : ℝ≥0 → Ω → ℝ) (T : ℕ → Ω → ℝ≥0)
    (ht : ∀ w, StrictMono (fun j => T j w))
    (hdiv : ∀ w, Tendsto (fun j => T j w) atTop atTop)
    (hp : Measurable (fun w => ((fun t => X t w),(fun n => T n w))))
    (H : Ω → ℝ≥0 × ℝ × Bool) (hmH : Measurable H)
    (hH : ∀ w, H w = (T 0 w,x+X (T 0 w) w,if ∀ t < T 0 w, 0 ≤ x+X t w then true else false))
    (Y : Ω → (ℝ≥0 → ℝ) × (ℕ → ℝ≥0)) (hmY : Measurable Y)
    (hY : ∀ w, Y w = ((fun t => X (T 0 w+t) w-X (T 0 w) w), (fun n => T (n+1) w-T 0 w)))
    (hP : P.map (fun w => (H w,Y w)) =
      (P.map H).prod (P.map (fun w => ((fun t => X t w),(fun n => T n w)))))
    (hK : ∀ F : ℝ → ℝ≥0∞, Measurable F →
      (∫⁻ y, F y ∂K) = ∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
        F (H w).2.1 ∂P)
    (G : ℕ → (ℝ × ((ℝ≥0 → ℝ) × (ℕ → ℝ≥0))) → ℝ≥0∞)
    (hmG : ∀ n, Measurable (G n))
    (hG₀ : ∀ n z w, G n (z,(fun t => X t w),(fun j => T j w)) =
      pathBarrierEarned (fun t => X t w) (fun j => T j w) q z b n)
    (hG₁ : ∀ n z w, G n (z,Y w) = pathBarrierEarned (Y w).1 (Y w).2 q z b n) :
    let E := fun n z => ∫⁻ w, pathBarrierEarned (fun t => X t w) (fun j => T j w) q z b n ∂P
    (∀ n, Measurable (E n)) ∧
    E 0 x = ∫⁻ y, ENNReal.ofReal (max 0 (y-b)) ∂K ∧
    (∀ n, E (n+1) x = ∫⁻ y, E n (min b y) ∂K) := by
  let Z := (ℝ≥0 → ℝ) × (ℕ → ℝ≥0)
  have hIntegrate
      (P : Measure Ω) (ν : Measure Z) [SFinite ν] (K : Measure ℝ)
      (H : Ω → ℝ≥0 × ℝ × Bool) (Y : Ω → Z) (hmH : Measurable H) (hmY : Measurable Y)
      (hP : P.map (fun w => (H w,Y w)) = (P.map H).prod ν)
      (q b : ℝ)
      (hK : ∀ F : ℝ → ℝ≥0∞, Measurable F →
        (∫⁻ y, F y ∂K) = ∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
          F (H w).2.1 ∂P)
      (G : ℝ × Z → ℝ≥0∞) (hmG : Measurable G) :
      (∫⁻ w, (if (H w).2.2 then ENNReal.ofReal (Real.exp (-q*((H w).1 : ℝ))) else 0) *
          G (min b (H w).2.1,Y w) ∂P) =
        ∫⁻ y, (∫⁻ z, G (min b y,z) ∂ν) ∂K := by
    let I := ℝ≥0 × ℝ × Bool
    let W (h : I) := if h.2.2 then ENNReal.ofReal (Real.exp (-q*(h.1 : ℝ))) else 0
    let f (z : I × Z) := W z.1 * G (min b z.1.2.1,z.2)
    let F (y : ℝ) := ∫⁻ z, G (min b y,z) ∂ν
    have hw : Measurable W := by
      refine Measurable.ite ?_ ?_ measurable_const
      · exact (measurable_snd.comp measurable_snd) (measurableSet_singleton true)
      · exact (measurable_const.mul (measurable_subtype_coe.comp measurable_fst)).exp.ennreal_ofReal
    have hf : Measurable f := (hw.comp measurable_fst).mul (hmG.comp
      ((measurable_const.min (measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk measurable_snd))
    have hFm : Measurable F := (hmG.comp
      ((measurable_const.min measurable_fst).prodMk measurable_snd)).lintegral_prod_right'
    have hu (h : I) : Measurable (fun z => G (min b h.2.1,z)) :=
      hmG.comp (measurable_const.prodMk measurable_id)
    have hFI : ∀ h : I, (∫⁻ z, f (h,z) ∂ν) = W h * F h.2.1 :=
      fun h => lintegral_const_mul (μ := ν) (W h) (hu h)
    calc
      _ = ∫⁻ z, f z ∂(P.map H).prod ν := by
        rw [← hP,lintegral_map hf (hmH.prodMk hmY)]
      _ = ∫⁻ h, W h*F h.2.1 ∂P.map H := by rw [lintegral_prod _ hf.aemeasurable]; simp_rw [hFI]; rfl
      _ = ∫⁻ w, W (H w)*F (H w).2.1 ∂P := by
        have h : Measurable (fun h : I => W h*F h.2.1) :=
          hw.mul (hFm.comp (measurable_fst.comp measurable_snd))
        exact lintegral_map h hmH
      _ = _ := (hK F hFm).symm
  let p (w : Ω) := ((fun t => X t w),(fun n => T n w))
  let ν := P.map p
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hp.aemeasurable
  let E (n : ℕ) (z : ℝ) :=
    ∫⁻ w, pathBarrierEarned (p w).1 (p w).2 q z b n ∂P
  change (∀ n, Measurable (E n)) ∧ E 0 x = _ ∧ ∀ n, E (n+1) x = _
  have hRead (n : ℕ) (z : ℝ) : E n z = ∫⁻ v, G n (z,v) ∂ν := by
    have H : Measurable (fun v => G n (z,v)) := (hmG n).comp (measurable_const.prodMk measurable_id)
    rw [show ν = P.map p from rfl,lintegral_map H hp]
    exact lintegral_congr (fun w => (hG₀ n z w).symm)
  refine ⟨?_,?_,?_⟩
  · intro n
    have he : E n = fun z => ∫⁻ v, G n (z,v) ∂ν := funext (hRead n)
    rw [he]
    exact (hmG n).lintegral_prod_right' (ν := ν)
  · let f (y : ℝ) := ENNReal.ofReal (max 0 (y-b))
    have hm : Measurable f := (measurable_const.max (measurable_id.sub_const b)).ennreal_ofReal
    change E 0 x = ∫⁻ y, f y ∂K
    rw [hK f hm]
    apply lintegral_congr
    intro w
    have hs := (pathwise_splice (p w).1 (p w).2 (ht w) (hdiv w) q x b).1
    rw [hH w]
    dsimp only [p] at hs
    change pathBarrierEarned _ _ _ _ _ _ = _
    rw [hs]
    dsimp only [f]
    by_cases h : ∀ t < T 0 w, 0 ≤ x+X t w <;>
      simp [h,ENNReal.ofReal_mul (Real.exp_nonneg _)]
  · intro n
    let F (v : ℝ) := ∫⁻ z, G n (min b v,z) ∂ν
    have H := hIntegrate
      P ν K H Y hmH hmY hP q b hK (G n) (hmG n)
    refine Eq.trans ?_ (H.trans (lintegral_congr (fun y => (hRead n (min b y)).symm)))
    apply lintegral_congr
    intro w
    rw [hG₁,hH w,hY w]
    have hs := (pathwise_splice (p w).1 (p w).2 (ht w) (hdiv w) q x b).2 n
    dsimp only [p] at hs
    change pathBarrierEarned _ _ _ _ _ _ = _
    rw [hs]
    by_cases h : ∀ t < T 0 w, 0 ≤ x+X t w <;> simp [h]
