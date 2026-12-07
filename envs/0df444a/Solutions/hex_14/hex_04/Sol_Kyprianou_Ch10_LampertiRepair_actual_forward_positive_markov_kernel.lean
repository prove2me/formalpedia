-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_forward_positive_markov_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:52:14.995693+00:00
-- url     : https://prove2.me/submissions/4bab00f6-61b8-4762-a99c-95f9cb0e61d9

import Theorems.hex_45.hex_8e.Thm_Kyprianou_Ch10_LampertiRepair_forward_decoder_gives_actual_transition
import Theorems.hex_c9.hex_f8.Thm_Kyprianou_Ch10_LampertiRepair_original_centred_right_path_and_kill_common_law
import Theorems.hex_a2.hex_f5.Thm_Kyprianou_Ch10_LampertiRepair_decode_stopped_product_law_as_conditional_kernel
import Theorems.hex_9c.hex_71.Thm_Kyprianou_Ch10_LampertiRepair_actual_positive_forward_restart_uses_decoder
import Theorems.hex_14.hex_de.Thm_Kyprianou_Ch10_LampertiRepair_generic_forward_lamperti_measurable
import Theorems.hex_1b.hex_c2.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_live_future_kernel_product
import Theorems.hex_fc.hex_e0.Thm_Kyprianou_Ch10_LampertiRepair_actual_forward_alive_raw_history
import Theorems.hex_97.hex_73.Thm_Kyprianou_Ch10_LampertiRepair_forward_population_decoder_on_right_continuous_paths
import Theorems.hex_57.hex_c7.Thm_Kyprianou_Ch10_LampertiRepair_reflected_shift_remains_right_continuous
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (T : Mechanism.Parameters) (kill : Ω → Mass)
    (F : Filtration Time m) (hF : ∀ t, F t = levyNaturalPast X t)
    (hX : Levy.HasLevyLaw X) (hM : Measurable kill) (hI : IndependentKilling X kill)
    (hE : ∀ x : Time, 0 < x → Killing.HasExponentialKilling (X.law (x : ℝ)) kill T.killing)
    (hK : HasKilledLaplaceExponent X kill T)
    (x : Time) (hx : 0 < x) (s t : Time)
    (A : Set Ω) (B : Set Mass) (hB : MeasurableSet B)
    (hA : MeasurableSet[MeasurableSpace.comap
      (fun w (r : {a : Time // a ≤ s}) => lampertiForward X kill w r.1) inferInstance] A) :
    let Y := fun t w => lampertiForward X kill w t
    let L := A ∩ {w | Y s w ∈ Ioo (0 : Mass) ⊤}
    (X.law (x : ℝ)) (L ∩ {w | Y (s+t) w ∈ B}) =
      ∫⁻ w in L, ((X.law ((Y s w).toNNReal : ℝ)).map (Y t)) B ∂X.law (x : ℝ) := by
  let Y := fun t w => lampertiForward X kill w t
  let Alive := {w | Y s w ∈ Ioo (0 : Mass) ⊤}
  let P := X.law (x : ℝ)
  let R := P.restrict Alive
  let C := {g : Time → ℝ | ∀ r : Time, ContinuousWithinAt g (Ici r) r}
  let θ (a : Time) (w : Ω) := Clock.inverse (Clock.reciprocal X.path w) (a : Mass)
  let z (a : Time) (w : Ω) := if θ a w = ⊤ then 0 else X.path (θ a w).toNNReal w
  let past := fun w => (z s w, fun b : {a : Time // a ≤ s} => ENNReal.ofReal (z b.1 w))
  let H := fun w => ((θ s w).toNNReal,past w)
  let B0 := {w | θ s w < Levy.firstStrictNegative X.path w ∧ 0 < z s w}
  let I := {a : Time // a ≤ s}
  let Hty := Time × ℝ × (I → Mass)
  have hShift (w : Ω) (a r : Time) :
      ContinuousWithinAt (fun t => X.path a w - X.path (a+t) w) (Ici r) r :=
    Kyprianou.Ch10.LampertiRepair.reflected_shift_remains_right_continuous (fun t => X.path t w) (fun t => hX.1 w t) a r
  let V (w : Ω) : C := ⟨fun t => X.path (θ s w).toNNReal w -
    X.path ((θ s w).toNNReal+t) w,hShift w (θ s w).toNNReal⟩
  let Z (w : Ω) : C := ⟨fun t => X.path 0 w - X.path t w,
    fun t => tendsto_const_nhds.sub (hX.1 w t)⟩
  let K := fun w => kill w - ((θ s w).toNNReal : Mass)
  let Q := (P.map Z).prod (P.map kill)
  let W := fun w => (V w,K w)
  let R0 := P.restrict (B0 ∩ {w | θ s w ≠ ⊤})
  let Pth (r : Time) (p : ℝ × (C × Mass)) := p.1 - p.2.1.val r
  let D (p : ℝ × (C × Mass)) : Mass :=
    let a := Clock.inverse (Clock.reciprocal Pth p) (t : Mass)
    let b := Levy.firstStrictNegative Pth p
    if p.2.2 ≠ ⊤ ∧ p.2.2 ≤ a then ⊤
    else if b ≠ ⊤ ∧ b ≤ a then 0
    else if a = ⊤ then ⊤
    else ENNReal.ofReal (Pth a.toNNReal p)
  let J (p : Hty × (C × Mass)) := D (p.1.2.1,p.2)
  have hD : Measurable D := Kyprianou.Ch10.LampertiRepair.forward_population_decoder_on_right_continuous_paths t
  have hJ : Measurable J :=
    hD.comp (((measurable_fst.comp measurable_snd).comp measurable_fst).prodMk measurable_snd)
  obtain ⟨⟨hθ,hB0,hPast⟩,hAlive,hPastVal⟩ := Kyprianou.Ch10.LampertiRepair.actual_forward_alive_raw_history X hX F hF kill s
  change Alive = (B0 ∩ {w | θ s w ≠ ⊤}) ∩ {w | ((θ s w).toNNReal : Mass) < kill w} at hAlive
  have hθm : Measurable (θ s) := hθ.measurable'
  have hτ : Measurable (fun w => (θ s w).toNNReal) := ENNReal.measurable_toNNReal.comp hθm
  have hH : Measurable H := hτ.prodMk (hPast.mono hθ.measurableSpace_le le_rfl)
  have hK0 : Measurable K := hM.sub (ENNReal.continuous_coe.measurable.comp hτ)
  have hp : Measurable (fun p : Time × Ω => X.path p.1 p.2) :=
    AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation X.path X.coordinate_measurable (fun w r => hX.1 w r)
  have hV : Measurable V := Measurable.subtype_mk <| measurable_pi_lambda _ fun r =>
    (hp.comp (hτ.prodMk measurable_id)).sub (hp.comp ((hτ.add_const r).prodMk measurable_id))
  have hW : Measurable W := hV.prodMk hK0
  have hZ : Measurable Z := Measurable.subtype_mk <| measurable_pi_lambda _ fun r =>
    (X.coordinate_measurable 0).sub (X.coordinate_measurable r)
  have hu : MeasurableSet {w | ((θ s w).toNNReal : Mass) < kill w} :=
    measurableSet_lt (ENNReal.continuous_coe.measurable.comp hτ) hM
  have hAR : MeasurableSet Alive := hAlive ▸
    ((hθ.measurableSpace_le _ hB0).inter ((measurableSet_singleton (⊤ : Mass)).preimage hθm).compl).inter hu
  have hR : R0.restrict {w | ((θ s w).toNNReal : Mass) < kill w} = R := by
    rw [show R0 = P.restrict (B0 ∩ {w | θ s w ≠ ⊤}) from rfl, Measure.restrict_restrict hu]
    congr 1
    rw [hAlive, inter_comm]
  have hLaw : R.map (fun w => (H w,W w)) = (R.map H).prod Q := by
    rw [← hR]
    exact Kyprianou.Ch10.LampertiRepair.actual_forward_live_future_kernel_product X T kill (x : ℝ) (s : Mass) F hF hX hM hI (hE x hx) hK hθ B0 past hB0 hPast hShift
  obtain ⟨A0,hA0,rfl⟩ := MeasurableSpace.measurableSet_comap.1 hA
  let A1 : Set Hty := {p | p.2.2 ∈ A0}
  have hA1 : MeasurableSet A1 :=
    ((measurable_snd.comp measurable_snd) hA0)
  let A2 := {w | (fun b : I => Y b.1 w) ∈ A0}
  have hYm (r : Time) : Measurable (Y r) := Kyprianou.Ch10.LampertiRepair.generic_forward_lamperti_measurable X.path X.coordinate_measurable
    (fun w t => hX.1 w t) kill hM r
  have hZm : Measurable (fun w (b : I) => Y b.1 w) := measurable_pi_lambda _ fun b => hYm b.1
  have hA2 : MeasurableSet A2 := hZm hA0
  have hEqA : (H ⁻¹' A1) ∩ Alive = A2 ∩ Alive := by
    ext w
    constructor <;> rintro ⟨h1,h2⟩
    · have he : (past w).2 = fun b : I => Y b.1 w := funext (hPastVal w h2).2
      have h1' : (past w).2 ∈ A0 := h1
      refine ⟨?_,h2⟩
      change (fun b : I => Y b.1 w) ∈ A0
      rwa [← he]
    · have he : (past w).2 = fun b : I => Y b.1 w := funext (hPastVal w h2).2
      refine ⟨?_,h2⟩
      change (past w).2 ∈ A0
      rw [he]
      exact h1
  have hDec (w : Ω) (hw : w ∈ Alive) : J (H w,W w) = Y (s+t) w := by
    have hm : Measurable (fun r : Time => X.path r w) := hp.comp (measurable_id.prodMk measurable_const)
    have hFacts := (Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder X hX kill w s hm).1.mp hw
    have hf : θ s w ≠ ⊤ := hFacts.1
    have he : z s w = X.path (θ s w).toNNReal w := by simp [z,hf]
    have hRe := ((Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder X hX kill w s hm).2 hw).2 t
    dsimp only [J,H,W,D,Pth,V,K,past]
    rw [he,ENNReal.coe_toNNReal hf]
    exact hRe.symm
  letI : IsProbabilityMeasure P := X.probability (x : ℝ)
  letI : IsProbabilityMeasure (P.map Z) := Measure.isProbabilityMeasure_map hZ.aemeasurable
  letI : IsProbabilityMeasure (P.map kill) := Measure.isProbabilityMeasure_map hM.aemeasurable
  letI : IsProbabilityMeasure Q := inferInstanceAs (IsProbabilityMeasure ((P.map Z).prod (P.map kill)))
  have Hcond := Kyprianou.Ch10.LampertiRepair.decode_stopped_product_law_as_conditional_kernel R Q H W J hH hW hJ hLaw A1 B hA1 hB
  have heL :
      ((H ⁻¹' A1) ∩ {w | J (H w,W w) ∈ B}) ∩ Alive =
      (A2 ∩ Alive) ∩ {w | Y (s+t) w ∈ B} := by
    ext w
    constructor
    · rintro ⟨⟨h1,h2⟩,h3⟩
      have ha : w ∈ A2 ∩ Alive := hEqA ▸ ⟨h1,h3⟩
      refine ⟨ha,?_⟩
      change Y (s+t) w ∈ B
      rw [← hDec w h3]
      exact h2
    · rintro ⟨⟨h1,h2⟩,h3⟩
      have ha : w ∈ (H ⁻¹' A1) ∩ Alive := hEqA.symm ▸ ⟨h1,h2⟩
      refine ⟨⟨ha.1,?_⟩,h2⟩
      change J (H w,W w) ∈ B
      rw [hDec w h2]
      exact h3
  change P ((A2 ∩ Alive) ∩ {w | Y (s+t) w ∈ B}) =
    ∫⁻ w in A2 ∩ Alive, ((X.law ((Y s w).toNNReal : ℝ)).map (Y t)) B ∂P
  have hLMeas : MeasurableSet ((H ⁻¹' A1) ∩ {w | J (H w,W w) ∈ B}) :=
    (hH hA1).inter ((hJ.comp (hH.prodMk hW)) hB)
  rw [← heL,← Measure.restrict_apply hLMeas]
  change R ((H ⁻¹' A1) ∩ {w | J (H w,W w) ∈ B}) = _
  rw [Hcond,show R.restrict (H ⁻¹' A1) = P.restrict (A2 ∩ Alive) by
    rw [show R = P.restrict Alive from rfl,Measure.restrict_restrict (hH hA1),hEqA]]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (hA2.inter hAR)] with w hw
  have ha := hw.2
  have hy : 0 < (Y s w).toNNReal := ENNReal.toNNReal_pos ha.1.ne' ha.2.ne
  have he : ((Y s w).toNNReal : ℝ) = z s w := by
    have Hval : ENNReal.ofReal (z s w) = Y s w := (hPastVal w ha).1
    rw [← Hval]
    exact ENNReal.toReal_ofReal (by
      have hm := (Kyprianou.Ch10.LampertiRepair.actual_positive_forward_restart_uses_decoder X hX kill w s (hp.comp (measurable_id.prodMk measurable_const))).1.mp ha
      have hfin : θ s w ≠ ⊤ := hm.1
      change 0 ≤ (if θ s w = ⊤ then 0 else X.path (θ s w).toNNReal w)
      rw [if_neg hfin]
      exact hm.2.2.1.le)
  have hpj := Kyprianou.Ch10.LampertiRepair.original_centred_right_path_and_kill_common_law X hX kill hM hI T.killing ((Y s w).toNNReal : ℝ) (x : ℝ)
    (hE _ hy) (hE x hx)
  have hExact := (Kyprianou.Ch10.LampertiRepair.forward_decoder_gives_actual_transition X hX kill hM ((Y s w).toNNReal : ℝ) t Q inferInstance hD hpj).1
  change Q {v | D (z s w,v) ∈ B} = ((X.law ((Y s w).toNNReal : ℝ)).map (Y t)) B
  rw [hExact,he]
  have hDy : Measurable (fun v => D (z s w,v)) := hD.comp (measurable_const.prodMk measurable_id)
  exact (Measure.map_apply hDy hB).symm
