-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_restored_path_joint_law
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:24:10.773473+00:00
-- url     : https://prove2.me/submissions/e7a03583-5c27-4afc-a06e-3efecb0f809b

import Theorems.hex_eb.hex_da.Thm_Kyprianou_Ch10_LampertiRepair_killing_seam_restore_path
import Theorems.hex_a1.hex_d1.Thm_Kyprianou_Ch10_LampertiRepair_restored_path_retains_independent_killing
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.Order.LeftRightNhds
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {D F : Type} [MeasurableSpace D] [MeasurableSpace F]
    (P : Measure D) (Q : Measure F) (E : Measure Mass)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure E]
    (X : Time → D → ℝ) (Z : Time × F → ℝ)
    (hX : ∀ t, Measurable (X t)) (hZ : Measurable Z)
    (hZero : ∀ᵐ c ∂E, c ≠ 0)
    (L : (Time → ℝ × ℝ) → Mass) (hLm : Measurable L)
    (hRay : ∀ (p : Time → ℝ × ℝ) (l : Mass),
      (∀ t : Time, (p t).2 ≠ 0 ↔ l ≤ (t : Mass)) → L p = l)
    (seam : (Time → ℝ × ℝ) → ℝ) (hSeam : Measurable seam)
    (hSeamExact : ∀ (f : Time → ℝ) (s : Time) (v : ℝ), 0 < s →
      Tendsto f (𝓝[<] s) (𝓝 v) →
      let p (t : Time) : ℝ × ℝ := if t < s then (f t,0) else (0,1)
      L p = (s : Mass) → seam p = v)
    (hNoJump : ∀ a : Time, 0 < a → ∀ᵐ w ∂P,
      Tendsto (fun t => X t w) (𝓝[<] a) (𝓝 (X a w)))
    (hPast : ∀ a : Time, IndepFun (fun w t => X (min t a) w)
      (fun w t => X (a+t) w - X a w) P)
    (hFuture : ∀ a : Time, P.map (fun w t => X (a+t) w - X a w) =
      Q.map (fun w t => Z (t,w))) :
    let V (p : D × Mass) (t : Time) : ℝ × ℝ :=
      if (t : Mass) < p.2 then (X t p.1,0) else (0,1)
    let restore (u : (Time → ℝ × ℝ) × F) (t : Time) : ℝ :=
      if (t : Mass) < L u.1 then (u.1 t).1 else
        seam u.1 + Z (t - (L u.1).toNNReal,u.2)
    (E.prod (P.prod Q)).map (fun p => (L (V (p.2.1,p.1)),restore (V (p.2.1,p.1),p.2.2))) =
      E.prod (P.map (fun w t => X t w)) := by
  let V (p : D × Mass) (t : Time) : ℝ × ℝ :=
    if (t : Mass) < p.2 then (X t p.1,0) else (0,1)
  let restore (u : (Time → ℝ × ℝ) × F) (t : Time) : ℝ :=
    if (t : Mass) < L u.1 then (u.1 t).1 else seam u.1 + Z (t - (L u.1).toNNReal,u.2)
  let mk (p : Mass × (D × F)) := restore (V (p.2.1,p.1),p.2.2)
  obtain ⟨hRest,hRestFin,hRestInf⟩ := Kyprianou.Ch10.LampertiRepair.killing_seam_restore_path L hLm seam hSeam Z hZ
  have hRestM : Measurable restore := by
    exact measurable_fst.comp hRest
  have hVm : Measurable V := by
    apply measurable_pi_lambda
    intro t
    exact (((hX t).comp measurable_fst).prodMk measurable_const).piecewise
      (measurableSet_lt measurable_const measurable_snd) measurable_const
  have hMk : Measurable mk :=
    hRestM.comp ((hVm.comp ((measurable_fst.comp measurable_snd).prodMk measurable_fst)).prodMk
      (measurable_snd.comp measurable_snd))
  have hLv (p : D × Mass) : L (V p) = p.2 := by
    apply hRay
    intro t
    by_cases h : (t : Mass) < p.2
    · simp [V,h,not_le_of_gt h]
    · simp [V,h,le_of_not_gt h]
  have hFin (s : Time) (hs : 0 < s) : ∀ᵐ p ∂P.prod Q,
      mk ((s : Mass),p) = fun t => if t < s then X t p.1 else X s p.1 + Z (t-s,p.2) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hNoJump s hs)] with p hp
    let f (t : Time) := X t p.1
    let v := X s p.1
    have H (t : Time) : V (p.1,(s : Mass)) t = if t < s then (f t,0) else (0,1) := by
      by_cases h : t < s
      · simp [V,f,h,ENNReal.coe_lt_coe.mpr h]
      · simp [V,f,h,fun hh : (t : Mass) < (s : Mass) => h (ENNReal.coe_lt_coe.mp hh)]
    have He : V (p.1,(s : Mass)) = fun t => if t < s then (f t,0) else (0,1) := funext H
    exact hRestFin f s v p.2 (He ▸ hLv (p.1,(s : Mass)))
      (hSeamExact f s v hs hp (He ▸ hLv (p.1,(s : Mass)))) |> fun hh => by
        simpa only [mk,He] using hh
  have hInf : ∀ᵐ p ∂P.prod Q, mk (⊤,p) = fun t => X t p.1 := by
    refine Eventually.of_forall fun p => ?_
    have He : V (p.1,⊤) = fun t => (X t p.1,(0 : ℝ)) := by
      funext t
      simp [V]
    simpa only [mk,He] using hRestInf (fun t => X t p.1) p.2 (He ▸ hLv (p.1,⊤))
  have H := Kyprianou.Ch10.LampertiRepair.restored_path_retains_independent_killing P Q E X Z hX hZ hZero hPast hFuture mk hMk hFin hInf
  change (E.prod (P.prod Q)).map (fun p => (L (V (p.2.1,p.1)),mk p)) = _
  simp_rw [hLv]
  exact H
