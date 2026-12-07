-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_zero_start_driver_lift_to_all_starts
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T15:48:29.131919+00:00
-- url     : https://prove2.me/submissions/60f2623c-c297-4520-a229-e34b1aa8e60a

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_c5.hex_3d.Thm_Kyprianou_Ch10_LampertiRepair_indep_fun_of_marginal_pullback

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (X Xleft : Time → Ω → ℝ)
    (hX : ∀ t, Measurable (X t))
    (hInit0 : ∀ᵐ w ∂Q, X 0 w = 0)
    (hRC : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hLeft : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 (Xleft t w)))
    (hJump : ∀ w t, 0 < t → Xleft t w ≤ X t w)
    (hInc : ∀ s t : Time, Q.map (fun w => X (s+t) w - X s w) = Q.map (X t))
    (hInd : ∀ s t : Time, IndepFun (fun w (r : {r : Time // r ≤ s}) => X r.1 w)
      (fun w => X (s+t) w - X s w) Q) :
    ∃ Z : Levy.PositiveJumpPaths (ℝ × Ω),
      (∀ x, Z.law x = (Measure.dirac x).prod (Q)) ∧
      (∀ t p, Z.path t p = p.1 + X t p.2) ∧
      Levy.HasLevyLaw Z ∧
      (∀ t, (Z.law 0).map (Z.path t) = (Q).map (X t)) ∧
      ∀ x : ℝ, (∀ᵐ w ∂Q, Monotone (fun t => X t w)) →
        ∀ᵐ p ∂Z.law x, Monotone (fun t => Z.path t p) := by
  let P (x : ℝ) := (Measure.dirac x).prod Q
  have Pprob (x : ℝ) : IsProbabilityMeasure (P x) := inferInstance
  have hP (x : ℝ) : (P x).map Prod.snd = Q := by simp [P, Measure.map_snd_prod]
  have hF (x : ℝ) : ∀ᵐ p ∂P x, p.1 = x := by
    have H : ∀ᵐ y ∂Measure.dirac x, y = x := by simp [ae_dirac_eq]
    exact Measure.quasiMeasurePreserving_fst.ae H
  let W (t : Time) (p : ℝ × Ω) := p.1 + X t p.2
  have hW (t : Time) : Measurable (W t) :=
    measurable_fst.add ((hX t).comp measurable_snd)
  have hInit (x : ℝ) : P x {p | W 0 p = x} = 1 := by
    letI := Pprob x
    apply (mem_ae_iff_prob_eq_one (hW 0 (measurableSet_singleton x))).mp
    filter_upwards [hF x,Measure.quasiMeasurePreserving_snd.ae hInit0] with p hp hzero
    simp [W,hp,hzero]
  let Z : Levy.PositiveJumpPaths (ℝ × Ω) :=
    ⟨W,fun t p => p.1 + Xleft t p.2,P,Pprob,hW,hInit,
      fun p t ht => tendsto_const_nhds.add (hLeft p.2 t ht),
      fun p t ht => add_le_add_right (hJump p.2 t ht) _⟩
  have hMap (x : ℝ) {S : Type} [MeasurableSpace S] (f : Ω → S) (hf : Measurable f) :
      (P x).map (f ∘ Prod.snd) = Q.map f := by
    rw [← Measure.map_map hf measurable_snd,hP]
  have hEq0 (t : Time) : (P 0).map (W t) = Q.map (X t) := by
    have e : W t =ᵐ[P 0] X t ∘ Prod.snd := by
      filter_upwards [hF 0] with p hp
      simp [W,hp]
    exact (Measure.map_congr e).trans (hMap _ _ (hX t))
  refine ⟨Z,fun _ => rfl,fun _ _ => rfl,⟨?_,?_,?_⟩,hEq0,?_⟩
  · intro p t
    exact continuousWithinAt_const.add (hRC p.2 t)
  · intro x s t
    change (P x).map (fun p => W (s+t) p - W s p) = (P 0).map (W t)
    let g (w : Ω) := X (s+t) w - X s w
    have e : (fun p => W (s+t) p - W s p) = g ∘ Prod.snd := by
      funext p
      simp [W,g]
    have hg : Measurable g := (hX _).sub (hX _)
    rw [e,hMap x g hg,hEq0]
    exact hInc s t
  · intro x s t
    letI := Pprob x
    let f (w : Ω) (r : {r : Time // r ≤ s}) := X r.1 w
    let g (w : Ω) := X (s+t) w - X s w
    let shift (p : {r : Time // r ≤ s} → ℝ) (r : {r : Time // r ≤ s}) := x+p r
    have hf : Measurable f := measurable_pi_lambda _ (fun r => hX r.1)
    have hg : Measurable g := (hX _).sub (hX _)
    have hShift : Measurable shift :=
      measurable_pi_lambda _ (fun r => measurable_const.add (measurable_pi_apply r))
    have hInd' : IndepFun f g Q := hInd s t
    have hi := Kyprianou.Ch10.LampertiRepair.indep_fun_of_marginal_pullback (P x) Q Prod.snd measurable_snd (hP x)
      (shift ∘ f) g (hShift.comp hf) hg (hInd'.comp hShift measurable_id)
    change IndepFun (fun p (r : {r : Time // r ≤ s}) => W r.1 p)
      (fun p => W (s+t) p - W s p) (P x)
    refine hi.congr ?_ ?_
    · filter_upwards [hF x] with p hp
      funext r
      simp [W,shift,f,hp]
    · apply Eventually.of_forall
      intro p
      simp [W,g]
  · intro x hM
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hM] with p hp
    intro s t hst
    exact add_le_add_right (hp hst) _
