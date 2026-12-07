-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_one_start_raw_coupling_from_normalized_splice
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T18:49:40.189384+00:00
-- url     : https://prove2.me/submissions/51fe4adf-b055-4d5b-8870-df970e2a048d

import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_df.hex_04.Thm_Kyprianou_Ch10_LampertiRepair_no_fixed_jump_for_genuine_driver
import Theorems.hex_91.hex_ca.Thm_Kyprianou_Ch10_LampertiRepair_original_strict_coupling_at_one_start
import Theorems.hex_f9.hex_47.Thm_Kyprianou_Ch10_LampertiRepair_actual_reverse_cadlag_before_own_endpoint
import Theorems.hex_65.hex_0c.Thm_Kyprianou_Ch10_LampertiRepair_normalized_splice_live_readout
import Theorems.hex_6d.hex_53.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_endpoint_geometry
import Theorems.hex_e3.hex_2c.Thm_Kyprianou_Ch10_LampertiRepair_strict_bad_mark_equals_genuine_lifetime
import Theorems.hex_b8.hex_f7.Thm_Kyprianou_Ch10_LampertiRepair_killing_left_trace_sampling_grid
import Theorems.hex_f9.hex_d3.Thm_Kyprianou_Ch10_LampertiRepair_killing_left_trace_seam
import Theorems.hex_3f.hex_93.Thm_Kyprianou_Ch10_LampertiRepair_encoded_stopped_path_lower_and_upper_observers
import Theorems.hex_14.hex_13.Thm_Kyprianou_Ch10_LampertiRepair_rational_bad_mark_cut_observer
import Theorems.hex_29.hex_f2.Thm_Kyprianou_Ch10_LampertiRepair_population_absorption_for_source
import Theorems.hex_87.hex_6b.Thm_Kyprianou_Ch10_LampertiRepair_actual_strict_cut_agrees_pathwise_with_source
import Theorems.hex_c7.hex_25.Thm_Kyprianou_Ch10_LampertiRepair_actual_source_reverse_unstopped_splice_law
import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Separation.Hausdorff
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution {Ω ξ η : Type} [MeasurableSpace Ω] [MeasurableSpace ξ]
    [Nonempty ξ] [MeasurableSpace η]
    (Y : CSBPRaw Ω) (hB : HasBranching Y) (hM : HasPathMarkov Y) (hY : HasCadlagPaths Y)
    (T : Mechanism.Parameters) (hID : HasIdentifiedMechanism Y T)
    (X : Levy.PositiveJumpPaths ξ) (hX : Levy.HasLevyLaw X)
    (hXJ : Measurable (fun u : Time × ξ => X.path u.1 u.2))
    (ζ : ξ → Mass) (hζ : Measurable ζ)
    (hExp : HasKilledLaplaceExponent X ζ T) (hI : IndependentKilling X ζ)
    (hK : Killing.HasExponentialKilling (X.law 0) ζ T.killing)
    (D : Levy.PositiveJumpPaths η) (hD : Levy.HasLevyLaw D)
    (E : Measure Mass) [IsProbabilityMeasure E] (hKill : Killing.HasExponentialKilling E id T.killing)
    (hRaw : ∀ d q : Time,
      (∫⁻ w, ENNReal.ofReal (Real.exp (-((q : ℝ) * D.path d w))) ∂D.law 0) =
        ENNReal.ofReal (Real.exp ((d : ℝ) * (Mechanism.psi T q + (T.killing : ℝ)))))
    (x : Time) (hx : 0 < x)
    (hReg : (¬ ∀ᵐ w ∂D.law (x : ℝ), Monotone (fun t => D.path t w)) →
      ∀ᵐ z ∂X.law 0, Levy.firstStrictNegative X.path z = 0)
    (hPast : ∀ a : Time, IndepFun (fun w t => D.path (min t a) w)
      (fun w t => D.path (a+t) w - D.path a w) (D.law (x : ℝ)))
    (hFuture : ∀ a : Time, (D.law (x : ℝ)).map (fun w t => D.path (a+t) w - D.path a w) =
      (D.law 0).map (fun w t => D.path t w)) :
    let Q := ((Y.law x).prod (X.law 0)).prod (D.law 0)
    ∃ (R : Time → ((Ω × ξ) × η) → ℝ) (κ : (Ω × ξ) × η → Mass),
      (∀ t, Measurable (R t)) ∧ Measurable κ ∧
      Q.map (fun p => (κ p,fun t => R t p)) = E.prod ((D.law (x : ℝ)).map (fun w t => D.path t w)) ∧
      (∀ᵐ p ∂Q, (∀ t, ContinuousWithinAt (fun s => R s p) (Ici t) t) ∧
        ∀ t : Time, 0 < t → ∃ l : ℝ, Tendsto (fun s => R s p) (𝓝[<] t) (𝓝 l) ∧ l ≤ R t p) ∧
      ∀ᵐ p ∂Q, ∀ t : Time,
        Killing.atLifetime R (Killing.firstLifetime (Levy.firstStrictNegative R) κ) t p =
          lampertiReverse Y p.1.1 t := by
  letI := Y.probability x
  letI := X.probability 0
  letI := D.probability 0
  letI := D.probability (x : ℝ)
  let P := (Y.law x).prod (X.law 0)
  have hC : StageDPathwise.HasAlmostSureCadlag Y :=
    ⟨fun z => (hY z).mono (fun _ hw => hw.1),fun z => (hY z).mono (fun _ hw => hw.2)⟩
  have hAbs := Kyprianou.Ch10.LampertiRepair.population_absorption_for_source Y hB hM hC T hID x
  have hAbs0 := hAbs.mono fun _ hw a b hab => (hw a b hab).1
  have hAbs' : ∀ᵐ w ∂Y.law x, ∀ s t : Time, s ≤ t →
      (Y.process s w = 0 ∨ Y.process s w = ⊤) → Y.process t w = Y.process s w := by
    filter_upwards [hAbs] with w hw
    intro s t hst h
    rcases h with h | h
    · exact ((hw s t hst).1 h).trans h.symm
    · exact ((hw s t hst).2 h).trans h.symm
  obtain ⟨V,L,L₀,Z,hV,hW,hCl,hPre,hPost,hOriginal,hLaw⟩ :=
    Kyprianou.Ch10.LampertiRepair.actual_source_reverse_unstopped_splice_law Y hB hM hY T hID X hX hXJ ζ hζ hExp hI hK
      D hD E id measurable_id hKill hRaw x hx
  let F (p : Ω × ξ) (t : Time) : ℝ × ℝ :=
    if L₀ p.1 < (t : Mass) then
      encodeKilled (Killing.atLifetime X.path ζ (t-(L₀ p.1).toNNReal) p.2)
    else if V t p.1 = ⊤ then (0,1) else ((V t p.1).toReal,0)
  have hFm : Measurable F := measurable_pi_lambda _ fun t => hW.comp (measurable_const.prodMk measurable_id)
  have hLw : P.map F = ((D.law (x : ℝ)).prod E).map (fun p (t : Time) =>
      if (t : Mass) < p.2 then (D.path t p.1,(0 : ℝ)) else (0,1)) := hLaw
  let G (p : η × Mass) (t : Time) : ℝ × ℝ :=
    if (t : Mass) < p.2 then (D.path t p.1,0) else (0,1)
  have hEncode (p : η × Mass) (t : Time) :
      encodeKilled (Killing.atLifetime D.path (fun (_ : η) => p.2) t p.1) = G p t := by
    by_cases h : (t : Mass) < p.2 <;> simp [G,Killing.atLifetime,encodeKilled,h]
  have hLaw' : P.map F = ((D.law (x : ℝ)).prod E).map (fun p t =>
      encodeKilled (Killing.atLifetime D.path (fun (_ : η) => p.2) t p.1)) := by
    simp_rw [hEncode]; exact hLw
  have hStrict := Kyprianou.Ch10.LampertiRepair.actual_strict_cut_agrees_pathwise_with_source Y x hx hAbs0 X hX ζ hζ
    T.killing hK D hD E id measurable_id hReg V L L₀ Z hV hCl hPre hPost
    (hOriginal.mono (fun _ hw => hw.1)) hFm hLaw'
  let r (q : ℚ) : Time := Real.toNNReal (q : ℝ)
  let bad (p : Time → ℝ × ℝ) : Mass :=
    ⨅ q : ℚ, if (p (r q)).2 ≠ 0 ∨ (p (r q)).1 < 0 then (r q : Mass) else ⊤
  let cem (p : Time → ℝ × ℝ) : Mass :=
    ⨅ q : ℚ, if (p (r q)).2 ≠ 0 then (r q : Mass) else ⊤
  obtain ⟨hbm,hBad,_⟩ := Kyprianou.Ch10.LampertiRepair.rational_bad_mark_cut_observer
  obtain ⟨hcm,_,hRay,_⟩ := Kyprianou.Ch10.LampertiRepair.encoded_stopped_path_lower_and_upper_observers 0
  let k (n : ℕ) (s : Time) : ℕ := ⌊(s : ℝ) * ((n : ℝ)+1)⌋₊ - 1
  let d (n j : ℕ) : Time := (j : Time) / ((n : Time)+1)
  let seam (p : Time → ℝ × ℝ) : ℝ := limsup
    (fun n => (p (d n (k n (cem p).toNNReal))).1) atTop
  obtain ⟨hsm,hSeam⟩ := Kyprianou.Ch10.LampertiRepair.killing_left_trace_seam k d Kyprianou.Ch10.LampertiRepair.killing_left_trace_sampling_grid.1
    Kyprianou.Ch10.LampertiRepair.killing_left_trace_sampling_grid.2 cem hcm
  have hBadRef (p : η × Mass) : bad (G p) = min (Levy.firstStrictNegative D.path p.1) p.2 := by
    have H := Kyprianou.Ch10.LampertiRepair.strict_bad_mark_equals_genuine_lifetime D.path (fun (_ : η) => p.2) p.1 (hD.1 p.1)
    simp_rw [hEncode p] at H
    exact (hBad (G p) H.2).trans H.1
  have hSObs := hStrict.mono fun p hp => (hBad (F p) hp.2.1).trans hp.1
  have hXO : ∀ᵐ w ∂X.law 0, X.path 0 w = 0 :=
    (mem_ae_iff_prob_eq_one (X.coordinate_measurable 0 (measurableSet_singleton _))).mpr (X.initial 0)
  have hζPos : ∀ᵐ w ∂X.law 0, 0 < ζ w := by
    apply (mem_ae_iff_prob_eq_one (measurableSet_lt measurable_const hζ)).mpr
    simpa using hK 0
  have hEPos : ∀ᵐ c ∂E, c ≠ 0 := by
    have hM : MeasurableSet {c : Mass | 0 < c} := measurableSet_lt measurable_const measurable_id
    have he : E {c : Mass | 0 < c} = 1 := by simpa using hKill (0 : Time)
    have H : ∀ᵐ c ∂E, c ∈ {c : Mass | 0 < c} := (mem_ae_iff_prob_eq_one hM).mpr he
    exact H.mono (fun _ hw => ne_of_gt hw)
  have hGeometry := Kyprianou.Ch10.LampertiRepair.actual_source_reverse_endpoint_geometry Y hB hM hY T hID x hx
  have hInit : ∀ᵐ w ∂Y.law x, V 0 w = (x : Mass) := by
    filter_upwards [hGeometry,hOriginal] with w hw H
    exact (H.1 0).trans hw.1
  let f (p : Ω × ξ) (t : Time) := (V t p.1).toReal
  let g (p : Ω × ξ) (t : Time) := X.path t p.2
  have hRayF : ∀ᵐ p ∂P, 
    (Z p.1 = false → cem (F p) = L p.1) ∧ L p.1 ≤ cem (F p) ∧
    (Z p.1 = true → L p.1 ≠ ⊤ → 0 < L p.1 ∧ L p.1 < cem (F p)) ∧ 0 < cem (F p) ∧
    (∀ t : Time, (t : Mass) < cem (F p) →
      (F p t).1 = if Z p.1 = true ∧ L p.1 ≤ (t : Mass) then g p (t-(L p.1).toNNReal) else f p t) ∧
    ∀ t : Time, F p t = if (t : Mass) < cem (F p) then ((F p t).1,0) else (0,1) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hInit,Measure.quasiMeasurePreserving_snd.ae hXO,
      Measure.quasiMeasurePreserving_snd.ae hζPos] with p h₀ hₓ hζ'
    let C := if Z p.1 then L p.1 + ζ p.2 else L p.1
    have he (t : Time) : F p t =
        if L₀ p.1 < (t : Mass) then
          if ((t - (L₀ p.1).toNNReal : Time) : Mass) < ζ p.2 then (g p (t-(L₀ p.1).toNNReal),0)
          else (0,1)
        else if V t p.1 = ⊤ then (0,1) else (f p t,0) := by
      by_cases h : L₀ p.1 < (t : Mass)
      · by_cases ht : ((t-(L₀ p.1).toNNReal : Time) : Mass) < ζ p.2
        · simp only [F,g,f,if_pos h,Killing.atLifetime,if_pos ht,encodeKilled]
        · simp only [F,g,f,if_pos h,Killing.atLifetime,if_neg ht,encodeKilled]
      · simp only [F,g,f,if_neg h]
    have H := Kyprianou.Ch10.LampertiRepair.normalized_splice_live_readout (fun t => V t p.1) (g p) (L p.1) (L₀ p.1) (ζ p.2) (Z p.1)
      (hCl p.1) (fun t ht => (hPre p.1 t ht).2) (hPost p.1)
      (by rw [h₀]; exact ⟨ENNReal.coe_pos.mpr hx,ENNReal.coe_lt_top⟩) hₓ hζ'
    have hForm : F p = fun (t : Time) =>
        if L₀ p.1 < (t : Mass) then
          if ((t - (L₀ p.1).toNNReal : Time) : Mass) < ζ p.2 then (g p (t-(L₀ p.1).toNNReal),0)
          else (0,1)
        else if V t p.1 = ⊤ then (0,1) else (f p t,0) := funext he
    rw [← hForm] at H
    have hCL : cem (F p) = C := hRay (F p) C H.2.2.2.2.2.1
    rw [hCL]
    exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.2⟩
  have hCdl := Kyprianou.Ch10.LampertiRepair.actual_reverse_cadlag_before_own_endpoint Y hB hM hY T hID x hx hAbs'
  have hLocal : ∀ᵐ p ∂P,
      (∀ t : Time, (t : Mass) < L p.1 → ContinuousWithinAt (f p) (Ici t) t) ∧
      (∀ t, ContinuousWithinAt (g p) (Ici t) t) ∧ (g p 0 = 0) ∧
      ∃ (lf lg : Time → ℝ),
        (∀ t : Time, 0 < t → (t : Mass) < L p.1 →
          Tendsto (f p) (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ f p t) ∧
        ∀ t : Time, 0 < t → Tendsto (g p) (𝓝[<] t) (𝓝 (lg t)) ∧ lg t ≤ g p t := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (hCdl.and (hOriginal.and hGeometry)),
      Measure.quasiMeasurePreserving_snd.ae hXO] with p hp hxo
    obtain ⟨⟨hFR,lf,hFL⟩,hO,hG⟩ := hp
    let A := Clock.occupation Y.process p.1
    let M (t : Time) := (Y.process (Clock.inverse A (t : Mass)).toNNReal p.1).toReal
    have hR' : ∀ t : Time, (t : Mass) < L p.1 → ContinuousWithinAt M (Ici t) t := by rwa [hO.2.1]
    have hL' : ∀ t : Time, 0 < t → (t : Mass) < L p.1 →
        Tendsto M (𝓝[<] t) (𝓝 (lf t)) ∧ lf t ≤ M t := by rwa [hO.2.1]
    have hfM (t : Time) (ht : (t : Mass) < L p.1) : f p t = M t := by
      have hw : (if Clock.inverse A (t : Mass) = ⊤ then 0 else
        Y.process (Clock.inverse A (t : Mass)).toNNReal p.1) ≠ 0 :=
        (hG.2.1 t (hO.2.1 ▸ ht)).1
      have hn : Clock.inverse A (t : Mass) ≠ ⊤ := fun he => hw (if_pos he)
      have hh := hO.1 t
      change V t p.1 = if Clock.inverse A (t : Mass) = ⊤ then 0 else
        Y.process (Clock.inverse A (t : Mass)).toNNReal p.1 at hh
      simp only [f,M,hh,if_neg hn]
    refine ⟨?_,hX.1 p.2,hxo,lf,fun t => X.leftLimit t p.2,?_,
       fun t ht => ⟨X.left_limit_correct p.2 t ht,X.no_negative_jump p.2 t ht⟩⟩
    · intro t ht
      have hN : ∀ᶠ u : Time in 𝓝[≥] t, (u : Mass) < L p.1 :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds ht))
      change Tendsto (f p) (𝓝[≥] t) (𝓝 (f p t))
      rw [hfM t ht]
      exact (hR' t ht).tendsto.congr' (hN.mono fun u hu => (hfM u hu).symm)
    · intro t ht htL
      have hN : ∀ᶠ u : Time in 𝓝[<] t, (u : Mass) < L p.1 :=
        nhdsWithin_le_nhds (ENNReal.continuous_coe.continuousAt.eventually (gt_mem_nhds htL))
      exact ⟨(hL' t ht htL).1.congr' (hN.mono fun u hu => (hfM u hu).symm),hfM t htL ▸ (hL' t ht htL).2⟩
  have hGJoint := AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation D.path D.coordinate_measurable hD.1
  exact Kyprianou.Ch10.LampertiRepair.original_strict_coupling_at_one_start D hD (x : ℝ) E hEPos P F hFm hLw bad cem hbm hcm
    hRay hBadRef seam hsm hSeam (Kyprianou.Ch10.LampertiRepair.no_fixed_jump_for_genuine_driver D hD (x : ℝ)) hPast hFuture hGJoint
    (L ∘ Prod.fst) (Z ∘ Prod.fst) f g
    (by filter_upwards [hRayF,hSObs] with p hp hs; exact ⟨hs,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1,hp.2.2.2.2.1⟩)
    hLocal (fun p t => lampertiReverse Y p.1 t)
    (by filter_upwards [hRayF,hStrict] with p hp hs
        have hbr := hBad (F p) hs.2.1
        refine ⟨hp.2.2.2.2.2,hbr,?_⟩
        intro t
        change bad (F p) = sInf {t : Mass | t ≠ ⊤ ∧ ((F p t.toNNReal).2 ≠ 0 ∨ (F p t.toNNReal).1 < 0)} at hbr
        rw [hbr]
        exact hs.2.2 t)
