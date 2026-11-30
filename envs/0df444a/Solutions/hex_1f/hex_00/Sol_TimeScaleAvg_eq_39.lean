-- Prove2me | solution 1 for TimeScaleAvg.eq_39
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:29:10.137864+00:00
-- url     : https://prove2.me/submissions/2e8b1368-86be-437f-81c6-b1a0e06abb1b

import Definitions.hex_e6.hex_40.Def_TimeScaleAvg_AssumptionA
import Definitions.hex_58.hex_38.Def_TimeScaleAvg_IsImplicitHessianSolution
import Definitions.hex_bd.hex_7b.Def_TimeScaleAvg_muS
import Definitions.hex_69.hex_49.Def_TimeScaleAvg_xi
import Definitions.hex_66.hex_f2.Def_TimeScaleAvg_yTraj
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open Filter Topology MeasureTheory
namespace TimeScaleAvg

/-- Eqs. (37)–(39) (Attouch, Boţ & Nguyen, arXiv:2208.08260v3, pp.6–7). For a solution `x` of (31)
with `x₀ = x s₀`, `x₁ = ẋ(s₀)` and `y = x + (s/(α-1)) ẋ`, at every `s ≥ s₀`: the measure `μ_s` is a
probability measure ("whose total mass is equal to 1", p.9), and
`x(s) = (s₀^{α-1}/s^{α-1}) x₀ + ((α-1)/s^{α-1}) ∫_{s₀}^{s} u^{α-2} y(u) du` (37),
`x(s) = (s₀^{α-1}/s^{α-1}) y(s₀) + ((α-1)/s^{α-1}) ∫_{s₀}^{s} u^{α-2} y(u) du
  - (s₀^α/((α-1) s^{α-1})) x₁` (38), and `x(s) = ∫_{s₀}^{s} y(u) dμ_s(u) + ξ(s)` (39).

**Formalization Note.** All the integrands are continuous on `[s₀, s]`: `y` has a derivative at
every point of `[s₀, +∞[`, and `u ≥ s₀ > 0`. So the Bochner integrals have their real values. -/
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : AssumptionA f) {α s₀ : ℝ} (hs₀ : 0 < s₀) (hα : 1 < α)
    {x xdot xddot : ℝ → H} (hx : IsImplicitHessianSolution f α s₀ x xdot xddot) :
    ∀ s ∈ Set.Ici s₀,
      IsProbabilityMeasure (muS α s₀ s) ∧
      x s = (s₀ ^ (α - 1) / s ^ (α - 1)) • x s₀ +
        ((α - 1) / s ^ (α - 1)) • ∫ u in s₀..s, u ^ (α - 2) • yTraj α x xdot u ∧
      x s = (s₀ ^ (α - 1) / s ^ (α - 1)) • yTraj α x xdot s₀ +
        ((α - 1) / s ^ (α - 1)) • (∫ u in s₀..s, u ^ (α - 2) • yTraj α x xdot u) -
        (s₀ ^ α / ((α - 1) * s ^ (α - 1))) • xdot s₀ ∧
      x s = (∫ u, yTraj α x xdot u ∂(muS α s₀ s)) + xi α s₀ (xdot s₀) s := by
  classical
  intro s hs
  let I := Set.Icc s₀ s
  let μ₀ : Measure ℝ := volume.restrict I
  let a := s₀ ^ (α-1) / s ^ (α-1)
  let g (u : ℝ) := (α-1) * (u ^ (α-2) / s ^ (α-1))
  let μ := muS α s₀ s
  have hs' : 0 < s := hs₀.trans_le hs
  have hpow : 0 < s ^ (α-1) := Real.rpow_pos_of_pos hs' _
  have hg0 : 0 ≤ᵐ[μ₀] g := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := I) measurableSet_Icc] with u hu
    have hu0 : 0 ≤ u := hs₀.le.trans hu.1
    exact mul_nonneg (sub_nonneg.mpr hα.le) (div_nonneg (Real.rpow_nonneg hu0 _) hpow.le)
  have hint0 : Integrable g μ₀ := by
    apply ContinuousOn.integrableOn_compact isCompact_Icc
    have hp : ContinuousOn (fun u : ℝ => u ^ (α-2)) I := by
      apply continuousOn_id.rpow_const
      intro u hu
      exact Or.inl (ne_of_gt (lt_of_lt_of_le hs₀ hu.1))
    exact (hp.div_const _).const_mul _
  have hI : (∫ u, g u ∂μ₀) = 1-a := by
    change (∫ u in Set.Icc s₀ s, g u) = _
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
    have hg (u : ℝ) : g u = ((α-1) / s ^ (α-1)) * u ^ (α-2) := by dsimp [g]; ring
    simp_rw [hg]
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith : -1 < α-2))]
    rw [show α-2+1 = α-1 by ring]
    have hαne : α-1 ≠ 0 := by linarith
    dsimp [a]
    field_simp [hαne,hpow.ne'] <;> ring
  have hμ : μ Set.univ = 1 := by
    change (ENNReal.ofReal a • Measure.dirac s₀ + μ₀.withDensity (fun u => ENNReal.ofReal (g u))) Set.univ = 1
    rw [Measure.add_apply, Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [← ofReal_integral_eq_lintegral_ofReal hint0 hg0]
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb : 0 ≤ ∫ u, g u ∂μ₀ := integral_nonneg_of_ae hg0
    rw [← ENNReal.ofReal_add ha hb, hI]
    have hh : a+(1-a)=1 := by ring
    rw [hh, ENNReal.ofReal_one]
  letI : IsProbabilityMeasure μ := ⟨hμ⟩
  have hIm : MeasurableSet I := measurableSet_Icc
  have hout : μ₀ Iᶜ = 0 := by
    change (volume.restrict I) Iᶜ = 0
    rw [Measure.restrict_apply hIm.compl]
    simp
  have hdirac : (Measure.dirac s₀ : Measure ℝ) Iᶜ = 0 := by
    have hmem : s₀ ∈ I := ⟨le_rfl,hs⟩
    rw [Measure.dirac_apply' s₀ hIm.compl]
    exact Set.indicator_of_notMem (show s₀ ∉ Iᶜ from fun hn => hn hmem) _
  have hμout : μ Iᶜ = 0 := by
    change (ENNReal.ofReal a • Measure.dirac s₀ + μ₀.withDensity (fun u => ENNReal.ofReal (g u))) Iᶜ = 0
    rw [Measure.add_apply, Measure.smul_apply, hdirac, smul_zero, zero_add]
    exact withDensity_absolutelyContinuous _ _ hout
  have hR : μ.restrict I = μ := Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hμout)
  let y := yTraj α x xdot
  let c := (α-1)/s^(α-1)
  let F (u : ℝ) := u ^ (α-1) • x u
  let W (u : ℝ) := (α-1) • (u ^ (α-2) • y u)
  have hαne : α-1 ≠ 0 := by linarith
  have hp (p : ℝ) : ContinuousOn (fun u : ℝ => u^p) I := by
    apply continuousOn_id.rpow_const
    intro u hu
    exact Or.inl (ne_of_gt (hs₀.trans_le hu.1))
  have hxc : ContinuousOn x I := fun u hu =>
    (hx u hu.1).1.continuousWithinAt.mono (fun _ hz => hz.1)
  have hdc : ContinuousOn xdot I := fun u hu =>
    (hx u hu.1).2.1.continuousWithinAt.mono (fun _ hz => hz.1)
  have hy : ContinuousOn y I := hxc.add ((continuousOn_id.div_const _).smul hdc)
  have hW : ContinuousOn W I := continuousOn_const.smul ((hp _).smul hy)
  have hF : ContinuousOn F I := (hp _).smul hxc
  have hPower (u : ℝ) (z : ℝ) (hu : 0 < u) : u^z = u^(z-1)*u := by
    calc
      u^z = u^(z-1+1:ℝ) := by congr 1 <;> ring
      _ = u^(z-1)*u^(1:ℝ) := Real.rpow_add hu _ _
      _ = _ := by rw [Real.rpow_one]
  have hderiv (u : ℝ) (hu : u ∈ Set.Ioo s₀ s) :
      HasDerivWithinAt F (W u) (Set.Ioi u) u := by
    have hu0 : 0 < u := hs₀.trans hu.1
    have hcoef : (α-1)*(u^(α-2)*(u/(α-1))) = u^(α-1) := by
      rw [hPower u (α-1) hu0,show α-1-1 = α-2 by ring]
      field_simp [hαne] <;> ring
    have ht : HasDerivWithinAt x (xdot u) (Set.Ioi u) u :=
      (hx u hu.1.le).1.mono (fun v hv => hu.1.le.trans (show u < v from hv).le)
    have hd := (Real.hasDerivAt_rpow_const (x := u) (p := α-1) (Or.inl hu0.ne')).hasDerivWithinAt.smul ht
    have he : u^(α-1) • xdot u + ((α-1)*u^(α-1-1)) • x u = W u := by
      rw [show α-1-1 = α-2 by ring]
      simp only [W,y,yTraj,smul_add,smul_smul,mul_assoc,hcoef]
      abel
    exact he ▸ hd
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hF hderiv
    (hW.intervalIntegrable_of_Icc hs)
  change (∫ u in s₀..s, (α-1) • (u^(α-2) • y u)) =
    s^(α-1) • x s - s₀^(α-1) • x s₀ at hFTC
  rw [intervalIntegral.integral_smul] at hFTC
  have hsum := eq_sub_iff_add_eq.mp hFTC
  have hlin : x s = a • x s₀ + c • (∫ u in s₀..s, u^(α-2) • y u) := by
    calc
      x s = (s^(α-1))⁻¹ • (s^(α-1) • x s) := by
        rw [smul_smul,inv_mul_cancel₀ hpow.ne',one_smul]
      _ = _ := by
        rw [← hsum,smul_add,smul_smul,smul_smul]
        simp only [a,c,div_eq_mul_inv,mul_comm,add_comm]
  have h0 : x s₀ = y s₀ - (s₀/(α-1)) • xdot s₀ := by simp [y,yTraj]
  have hcoef0 : a*(s₀/(α-1)) = s₀^α/((α-1)*s^(α-1)) := by
    dsimp [a]
    rw [hPower s₀ α hs₀]
    field_simp [hαne,hpow.ne'] <;> ring
  have hlin2 : x s = a • y s₀ + c • (∫ u in s₀..s, u^(α-2) • y u) -
      (s₀^α/((α-1)*s^(α-1))) • xdot s₀ := by
    calc
      _ = _ := hlin
      _ = _ := by rw [h0,smul_sub,smul_smul,hcoef0]; abel
  have hyi : Integrable y μ := by
    rw [← hR]
    exact hy.integrableOn_compact isCompact_Icc
  have hμdef : μ = ENNReal.ofReal a • Measure.dirac s₀ + μ₀.withDensity (fun u => ENNReal.ofReal (g u)) := rfl
  have hi : Integrable y (ENNReal.ofReal a • Measure.dirac s₀ + μ₀.withDensity (fun u => ENNReal.ofReal (g u))) :=
    hμdef ▸ hyi
  obtain ⟨hA,hB⟩ := integrable_add_measure.mp hi
  have hDen : (∫ u, y u ∂μ₀.withDensity (fun u => ENNReal.ofReal (g u))) =
      c • ∫ u in s₀..s, u^(α-2) • y u := by
    rw [integral_withDensity_eq_integral_toReal_smul₀
      hint0.aestronglyMeasurable.aemeasurable.ennreal_ofReal (ae_of_all _ fun u => ENNReal.ofReal_lt_top)]
    have hE : (fun u => (ENNReal.ofReal (g u)).toReal • y u) =ᵐ[μ₀] (fun u => g u • y u) := by
      filter_upwards [hg0] with u hu
      rw [ENNReal.toReal_ofReal hu]
    rw [integral_congr_ae hE]
    change (∫ u in Set.Icc s₀ s, g u • y u) = _
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hs]
    have hh (u : ℝ) : g u = c * u^(α-2) := by dsimp [g,c]; ring
    simp_rw [hh, ← smul_smul]
    rw [intervalIntegral.integral_smul]
  have hJoin : (∫ u, y u ∂μ) = a • y s₀ + c • ∫ u in s₀..s, u^(α-2) • y u := by
    have ha : 0 ≤ a := by dsimp [a]; positivity
    rw [hμdef,integral_add_measure hA hB,integral_smul_measure,integral_dirac,
      ENNReal.toReal_ofReal ha,hDen]
  refine ⟨inferInstance,hlin,hlin2,?_⟩
  change x s = (∫ u, y u ∂μ) + xi α s₀ (xdot s₀) s
  rw [hJoin,xi]
  simpa only [sub_eq_add_neg] using hlin2


end TimeScaleAvg
