-- Prove2me | solution 1 for ladderKillingRatePositiveOfDriftToBotV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:47:52.325628+00:00
-- url     : https://prove2.me/submissions/fae03b27-eadc-4400-b219-5a25c0923d93

import Theorems.hex_26.hex_04.Thm_Kyprianou_Ch06_WorkerC_inverseClockSurvivalAndMonotonicity
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Stieltjes
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Ω)
    (X : NNReal → Ω → ℝ) (L : NNReal → Ω → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hd : ∀ᵐ w ∂P, Tendsto (fun t : NNReal => X t w) atTop atBot)
    (q : ℝ)
    (hSurv : ∀ r : NNReal,
      (∫ w, if inverseLocalTime L r w = ⊤ then (0 : ℝ) else 1 ∂P) =
        Real.exp (-(r : ℝ) * q)) :
    0 < q := by
  classical
  have hCap : ∀ᵐ w ∂P, ∃ c : NNReal, ∀ t, L t w ≤ c := by
    filter_upwards [hd,hX.2.1,hX.2.2.2.2,hLocal.2.2.2.1] with w hw hz hcad hshape
    obtain ⟨T,hT⟩ := eventually_atTop.mp ((tendsto_atBot.mp hw) (-1))
    have hBdd (t : NNReal) : BddAbove ((fun s => X s w) '' Icc 0 t) := by
      obtain ⟨v,hv⟩ := AvramDividend.Classical.one_sided_limits_bddAbove_Icc (fun s => X s w)
        (fun s => (hcad s).1) (fun s => by
          rcases (hcad s).2 with hs | hs
          · subst s; exact ⟨X 0 w,by simp⟩
          · exact hs) t
      exact ⟨v,fun y ⟨s,hs,hy⟩ => hy ▸ hv ⟨⟨s,hs⟩,rfl⟩⟩
    have hMax (t : NNReal) : 0 ≤ runningMaximum X t w := by
      rw [← hz]
      exact le_csSup (hBdd t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
    have hC : MaximumContactTimes X w ⊆ Iic T := by
      intro t ht
      by_contra hn
      have ht' : T < t := lt_of_not_ge hn
      have he : X t w = runningMaximum X t w := ht
      linarith [hT t ht'.le,hMax t]
    obtain ⟨f,hf,hsupp⟩ := hshape.2.2
    let μ := f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac (0 : NNReal)
    have hClosed : μ.support ⊆ Iic T := by
      rw [show μ.support = closure (MaximumContactTimes X w) from hsupp]
      exact closure_minimal hC isClosed_Iic
    refine ⟨L T w,?_⟩
    intro t
    by_cases ht : t ≤ T
    · exact hshape.2.1 ht
    · have hNull : μ (Ioc T t) = 0 :=
        measure_mono_null (fun z hz' hz'' => hz'.1.not_ge (hClosed hz''))
          (Measure.measure_compl_support (μ := μ))
      change (f.measure + ENNReal.ofReal (L 0 w : ℝ) • Measure.dirac (0 : NNReal)) (Ioc T t) = 0 at hNull
      rw [Measure.add_apply] at hNull
      have hZero : f.measure (Ioc T t) = 0 := (add_eq_zero.mp hNull).1
      rw [StieltjesFunction.measure_Ioc,hf,hf] at hZero
      exact_mod_cast sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hZero)
  let g (n : ℕ) (w : Ω) : ℝ := if inverseLocalTime L (n : NNReal) w = ⊤ then 0 else 1
  have hg (n : ℕ) : Integrable (g n) P := by
    by_contra h
    have hp := Real.exp_pos (-(n : ℝ) * q)
    have hEq : (∫ w, g n w ∂P) = Real.exp (-(n : ℝ)*q) := by simpa only [g,NNReal.coe_natCast] using hSurv (n:NNReal)
    rw [integral_undef h] at hEq
    exact hp.ne' hEq.symm
  have hgt : ∀ᵐ w ∂P, Tendsto (fun n => g n w) atTop (𝓝 0) := by
    filter_upwards [hCap] with w ⟨c,hc⟩
    obtain ⟨N,hN⟩ := exists_nat_ge c
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb : sSup ((fun t : NNReal => (L t w : WithTop NNReal)) '' univ) ≤ ((n : NNReal):WithTop NNReal) := by
      apply sSup_le
      rintro _ ⟨a,_,rfl⟩
      exact WithTop.coe_le_coe.mpr ((hc a).trans (hN.trans (Nat.cast_le.mpr hn)))
    have hi : inverseLocalTime L (n : NNReal) w = ⊤ :=
      not_not.mp fun h => ((WorkerC.inverseClockSurvivalAndMonotonicity L w).2 _).mpr h |>.not_ge hb
    simp only [g,hi,if_true]
  have hb (n : ℕ) : ∀ᵐ w ∂P, ‖g n w‖ ≤ (1 : ℝ) := Eventually.of_forall (fun w => by
    unfold g
    split <;> simp)
  have hD : Tendsto (fun n => ∫ w, g n w ∂P) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence (μ:=P) (fun _ => (1:ℝ))
      (fun n => (hg n).aestronglyMeasurable) (integrable_const 1) hb hgt
  by_contra hq
  have hSmall := (tendsto_order.mp hD).2 1 zero_lt_one
  obtain ⟨n,hn⟩ := hSmall.exists
  have hEq : (∫ w, g n w ∂P) = Real.exp (-(n : ℝ)*q) := by simpa only [g,NNReal.coe_natCast] using hSurv (n:NNReal)
  rw [hEq] at hn
  exact hn.not_ge (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg n)) (le_of_not_gt hq)))
