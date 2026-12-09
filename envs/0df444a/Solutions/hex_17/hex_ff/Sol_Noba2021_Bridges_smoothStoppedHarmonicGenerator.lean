-- Prove2me | solution 1 for Noba2021.Bridges.smoothStoppedHarmonicGenerator
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:29:42.241855+00:00
-- url     : https://prove2.me/submissions/41539751-1f58-4b64-8381-6dd64275a52a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_a3.hex_c5.Thm_Noba2021_Bridges_actualLevySmoothUniformStep
import Theorems.hex_9b.hex_90.Thm_Noba2021_Bridges_cadlagStoppedObservable
import Theorems.hex_90.hex_e6.Thm_Noba2021_Bridges_stoppedCoordinateDominatedBySup
import Theorems.hex_bd.hex_28.Thm_Noba2021_Bridges_stoppedResidualMomentSmall
import Theorems.hex_55.hex_db.Thm_Noba2021_Bridges_stoppedExpectationEarlyError
import Theorems.hex_7c.hex_3e.Thm_Noba2021_Bridges_earlyExitDominatorVanishes
import Theorems.hex_04.hex_de.Thm_Noba2021_Bridges_vanishingSmallTimeMomentRate
import Theorems.hex_19.hex_1b.Thm_Noba2021_Bridges_generatorIdentityFromDiscountedStep
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F) (hM : Base M)
    (hBig : IntegrableOn (fun z : ℝ => |z|) {z : ℝ | 1≤|z|} M.ν)
    (w : ℝ → ℝ) (L : ℝ≥0) (hw : LipschitzWith L w) (hD : ContDiff ℝ 3 w)
    (B₂ B₃ : ℝ) (h₂ : 0 ≤ B₂) (h₃ : 0 ≤ B₃)
    (hb₂ : ∀ x, |iteratedDeriv 2 w x|≤B₂) (hb₃ : ∀ x, |iteratedDeriv 3 w x|≤B₃)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime F τ)
    (r q x : ℝ) (hr : 0 < r) (hq : 0 ≤ q)
    (hContact : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, τ ω=(s:WithTop ℝ≥0) → r≤|M.X s ω|)
    (hH : ∀ t : ℝ≥0, t≤1 →
      let S (ω : Ω) : ℝ≥0 := (min (τ ω) (t:WithTop ℝ≥0)).untopD 0
      w x=∫ ω, Real.exp (-q*(S ω:ℝ))*w (x+M.X (S ω) ω) ∂P) :
    generator M w (deriv w) (iteratedDeriv 2 w) x-q*w x=0 := by
  let T (t : ℝ) := ∫ ω, w (x+M.X t.toNNReal ω) ∂P
  let Γ := generator M w (deriv w) (iteratedDeriv 2 w) x
  let V (ω : Ω) := LevyExtrema.SBA.runSup (fun t => |M.X t ω|) 1
  let K (ω : Ω) := |w x|+(L:ℝ)*|V ω|
  let A (t : ℝ≥0) := {ω | τ ω<(t:WithTop ℝ≥0)}
  have hτm : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hτp : ∀ᵐ ω ∂P, 0<τ ω := by
    filter_upwards [hContact] with ω ho
    by_contra! h
    have H := ho 0 (le_antisymm h bot_le)
    simpa only [M.levy.start_zero,abs_zero,hr.not_ge] using H
  obtain ⟨hVi,hVa⟩ := Noba2021.Bridges.stoppedCoordinateDominatedBySup M hM 1
  have hKi : Integrable K P := (integrable_const _).add (hVi.abs.const_mul _)
  have hKa (ω : Ω) : 0 ≤ K ω := by unfold K; positivity
  have hPayBound (z : ℝ) : |w (x+z)|≤|w x|+(L:ℝ)*|z| := by
    have H := hw.norm_sub_le (x+z) x
    simp only [Real.norm_eq_abs,add_sub_cancel_left] at H
    linarith [abs_sub_abs_le_abs_sub (w (x+z)) (w x)]
  obtain ⟨E,hE,hEL,hExp⟩ := Noba2021.Bridges.actualLevySmoothUniformStep M hBig w L hw hD
    B₂ B₃ h₂ h₃ hb₂ hb₃
  obtain ⟨B,C,hB,hC,hInc⟩ := Noba2021.Bridges.stoppedResidualMomentSmall M hM τ hτ r hr hContact
  let b (t : ℝ) := (L:ℝ)*B.toReal*(Real.sqrt t+(1+(Real.sqrt t)⁻¹)*C.toReal*t)+
    q*(∫ ω in A t.toNNReal, |K ω| ∂P)
  have hto : Tendsto Real.toNNReal (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ≥0)) := by
    have H : Tendsto Real.toNNReal (𝓝 (0:ℝ)) (𝓝 ((0:ℝ).toNNReal)) :=
      continuous_real_toNNReal.continuousAt.tendsto
    simpa only [Real.toNNReal_zero] using H.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  have hb : Tendsto b (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have H := (Noba2021.Bridges.vanishingSmallTimeMomentRate C.toReal).comp hto
    have H' := (Noba2021.Bridges.earlyExitDominatorVanishes P τ hτm hτp K hKi).comp hto
    have Hp := (H.const_mul ((L:ℝ)*B.toReal)).add (H'.const_mul q)
    simp only [mul_zero,add_zero] at Hp
    apply Hp.congr'
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hh : 0<t := ht
      simp only [b,A,Function.comp_def,Real.coe_toNNReal _ hh.le]
  have hu : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t≤1 := by
    have H : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), t<1 :=
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))
    exact H.mono (fun _ hh => hh.le)
  apply Noba2021.Bridges.generatorIdentityFromDiscountedStep T (w x) Γ q E b hEL hb
  · filter_upwards [self_mem_nhdsWithin,hu] with t ht ht₁
    have hp : 0<t := ht
    have H := hExp t.toNNReal (Real.toNNReal_pos.mpr hp)
      (by exact_mod_cast (show (t.toNNReal:ℝ)≤1 by rwa [Real.coe_toNNReal _ hp.le])) x
    simpa only [T,Γ,Real.coe_toNNReal _ hp.le] using H
  · filter_upwards [self_mem_nhdsWithin,hu] with t ht ht₁
    have hp : 0<t := ht
    let u := t.toNNReal
    have hut : (u:ℝ)=t := Real.coe_toNNReal _ hp.le
    have hu₁ : u≤1 := by exact_mod_cast (show (u:ℝ)≤1 from hut.trans_le ht₁)
    let σ (ω : Ω) := min (τ ω) (u:WithTop ℝ≥0)
    let S (ω : Ω) : ℝ≥0 := (σ ω).untopD 0
    have hσ : IsStoppingTime F σ := hτ.min_const u
    have hσm := hσ.measurable.mono hσ.measurableSpace_le le_rfl
    have hS : Measurable S := ENNReal.measurable_toNNReal.comp hσm
    obtain ⟨Z,hZm,hZZ⟩ := Noba2021.Bridges.cadlagStoppedObservable M σ hσ 0
    have hZ : Measurable Z := hZm.mono hσ.measurableSpace_le le_rfl
    have hSm (ω : Ω) : σ ω=(S ω:WithTop ℝ≥0) := by
      cases hσ' : σ ω with
      | top => exact ((ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (τ ω) (u:WithTop ℝ≥0))) hσ').elim
      | coe s => simp only [S,hσ',WithTop.untopD_coe]
    have hSTR (ω : Ω) : S ω≤u := WithTop.coe_le_coe.mp ((hSm ω).symm.trans_le (min_le_right _ _))
    have hZE : ∀ᵐ ω ∂P, Z ω=M.X (S ω) ω := hZZ.mono
      (fun ω h => by simpa only [zero_add] using h (S ω) (hSm ω))
    have hZi : Integrable Z P := hVi.abs.mono' hZ.aestronglyMeasurable (by
      filter_upwards [hVa,hZE] with ω hv hz
      rw [Real.norm_eq_abs,hz]
      exact (hv _ ((hSTR ω).trans hu₁)).trans (le_abs_self _))
    have hXm : Measurable (M.X u) := (M.adapted u).mono (F.le u) le_rfl
    have hXi : Integrable (M.X u) P := hVi.abs.mono' hXm.aestronglyMeasurable
      (hVa.mono fun ω hv => by rw [Real.norm_eq_abs]; exact (hv u hu₁).trans (le_abs_self _))
    have he (f : Ω → ℝ) (hf : Measurable f) (h : ∀ᵐ ω ∂P, |f ω|≤|V ω|)
        (s : Ω → ℝ≥0) (hs : Measurable s) :
        Integrable (fun ω => Real.exp (-q*(s ω:ℝ))*w (x+f ω)) P := by
      refine hKi.mono' ((Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp hs))).mul
          (hw.continuous.measurable.comp (measurable_const.add hf))).aestronglyMeasurable ?_
      filter_upwards [h] with ω hv
      have H : Real.exp (-q*(s ω:ℝ))≤1 := Real.exp_le_one_iff.mpr (by nlinarith [(s ω).coe_nonneg])
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.exp_pos _).le]
      exact (mul_le_of_le_one_left (abs_nonneg _) H).trans
        ((hPayBound _).trans (add_le_add_right (mul_le_mul_of_nonneg_left hv L.coe_nonneg) _))
    have hFree := he (M.X u) hXm (hVa.mono fun ω H => (H u hu₁).trans (le_abs_self _)) (fun _ => u) measurable_const
    have hStop := he Z hZ (by
      filter_upwards [hVa,hZE] with ω hv hz
      rw [hz]; exact (hv _ ((hSTR ω).trans hu₁)).trans (le_abs_self _)) S hS
    have hAm : MeasurableSet (A u) := measurableSet_lt hτm measurable_const
    have hAct : ∀ᵐ ω ∂P.restrict (A u), 0≤(S ω:ℝ) ∧ (S ω:ℝ)≤(u:ℝ) ∧ |w (x+Z ω)|≤|K ω| := by
      filter_upwards [hVa.filter_mono (ae_mono (Measure.restrict_le_self (s:=A u))),
        hZE.filter_mono (ae_mono (Measure.restrict_le_self (s:=A u)))] with ω hv hz
      refine ⟨(S ω).coe_nonneg,by exact_mod_cast hSTR ω,?_⟩
      rw [abs_of_nonneg (hKa ω),hz]
      exact (hPayBound _).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left ((hv _ ((hSTR ω).trans hu₁)).trans (le_abs_self _)) L.coe_nonneg) _)
    have hInact : ∀ᵐ ω ∂P.restrict (A u)ᶜ, (S ω:ℝ)=(u:ℝ) ∧ Z ω=M.X u ω := by
      filter_upwards [ae_restrict_mem hAm.compl,
        hZE.filter_mono (ae_mono (Measure.restrict_le_self (s:=(A u)ᶜ)))] with ω hω hz
      have hh : (u:WithTop ℝ≥0)≤τ ω := le_of_not_gt hω
      have H : S ω=u := by simp only [S,σ,min_eq_right hh,WithTop.untopD_coe]
      exact ⟨congrArg NNReal.toReal H,hz.trans (by rw [H])⟩
    have hI : IntegrableOn (fun ω => |M.X u ω-Z ω|) (A u) P := (hXi.sub hZi).abs.restrict
    have HH := Noba2021.Bridges.stoppedExpectationEarlyError P (A u) hAm (M.X u) Z
      (fun ω => (S ω:ℝ)) K (u:ℝ) q x u.coe_nonneg hq w L hw hAct hInact hStop hFree hI hKi
    have hStopEq : (∫ ω, Real.exp (-q*(S ω:ℝ))*w (x+Z ω) ∂P)=w x :=
      (integral_congr_ae (hZE.mono fun ω hz => by rw [hz])).trans (hH u hu₁).symm
    have hIH : (∫ ω in A u, |M.X u ω-Z ω| ∂P)≤
        (u:ℝ)*B.toReal*(Real.sqrt (u:ℝ)+(1+(Real.sqrt (u:ℝ))⁻¹)*C.toReal*(u:ℝ)) := by
      let g := Real.sqrt (u:ℝ)+(1+(Real.sqrt (u:ℝ))⁻¹)*C.toReal*(u:ℝ)
      have hg : 0≤g := by unfold g; positivity
      have H := hInc u (Real.toNNReal_pos.mpr hp) hu₁
      have H' : (∫⁻ ω in A u, ENNReal.ofReal |M.X u ω-Z ω| ∂P) ≤ (u:ℝ≥0∞)*B*ENNReal.ofReal g := by
        refine (lintegral_congr_ae ?_).trans_le H
        filter_upwards [ae_restrict_mem hAm,hZE.filter_mono (ae_mono (Measure.restrict_le_self (s:=A u)))] with ω hω hz
        have hω' : τ ω<(u:WithTop ℝ≥0) := hω
        have Hs : S ω=(τ ω).untopD 0 := by
          unfold S σ; rw [min_eq_left hω'.le]
        rw [hz,Hs]
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall (fun _ => abs_nonneg _)),
        ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul u.coe_nonneg,ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_toReal hB.ne]
      exact H'
    rw [hStopEq,integral_const_mul] at HH
    change |Real.exp (-q*t)*T t-w x| ≤ t*b t
    rw [← hut]
    simp only [T,Real.toNNReal_coe]
    refine HH.trans ?_
    have Hg := mul_le_mul_of_nonneg_left hIH L.coe_nonneg
    change _ ≤ (u:ℝ)*((L:ℝ)*B.toReal*(Real.sqrt (u:ℝ)+(1+(Real.sqrt (u:ℝ))⁻¹)*C.toReal*(u:ℝ))+
      q*(∫ ω in A ((u:ℝ).toNNReal), |K ω| ∂P))
    rw [Real.toNNReal_coe]
    linarith only [Hg]
