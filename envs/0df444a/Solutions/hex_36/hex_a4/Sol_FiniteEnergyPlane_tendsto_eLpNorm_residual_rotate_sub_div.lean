-- Prove2me | solution 1 for FiniteEnergyPlane.tendsto_eLpNorm_residual_rotate_sub_div
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-11-29T23:44:16.439529+00:00
-- url     : https://prove2.me/submissions/fff45022-5edd-479b-9d42-6b0f676739c7

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Theorems.hex_63.hex_14.Thm_FiniteEnergyPlane_tendstoUniformlyOn_smul_sub_of_hasDerivAt
import Theorems.hex_5c.hex_87.Thm_FiniteEnergyPlane_ds_add_I_mul_dt_comp_mul
import Theorems.hex_38.hex_91.Thm_FiniteEnergyPlane_setLIntegral_ball_comp_mul_of_norm_eq_one



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem RES_uniqueDiffOn_closedBall : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1) (by simp [interior_closedBall])

theorem RES_norm_rot (β : ℝ) (z : ℂ) : ‖Complex.exp ((β : ℂ) * Complex.I) * z‖ = ‖z‖ := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem RES_mapsTo_rot (β : ℝ) : Set.MapsTo (fun z : ℂ => Complex.exp ((β : ℂ) * Complex.I) * z)
    (closedBall 0 1) (closedBall 0 1) := by
  intro z hz; simpa [mem_closedBall, dist_zero_right, RES_norm_rot] using hz

theorem RES_mapsTo_rot_ball (β : ℝ) : Set.MapsTo (fun z : ℂ => Complex.exp ((β : ℂ) * Complex.I) * z)
    (ball 0 1) (ball 0 1) := by
  intro z hz; simpa [mem_ball, dist_zero_right, RES_norm_rot] using hz

/-- uniform smallness on the open disk gives `L^p` convergence to `0`. -/
theorem RES_tendsto_eLpNorm_of_unif {E : Type*} [NormedAddCommGroup E] (p : ℝ) (g : ℕ → ℂ → E)
    (h : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ ball (0 : ℂ) 1, ‖g j z‖ ≤ ε) :
    Tendsto (fun j => eLpNorm (g j) (ENNReal.ofReal p) (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  set V := (volume.restrict (ball (0 : ℂ) 1)) Set.univ ^ (ENNReal.ofReal p).toReal⁻¹ with hV
  have hVt : V ≠ ⊤ := by
    have h1 : (volume.restrict (ball (0 : ℂ) 1)) Set.univ ≠ ⊤ := by
      rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
    exact ENNReal.rpow_ne_top_of_nonneg (by positivity) h1
  have hT : Tendsto (fun η : ℝ => V * ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun η : ℝ => ENNReal.ofReal η) (𝓝[>] 0) (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    simpa using ENNReal.Tendsto.const_mul this (Or.inr hVt)
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hηε, hη0⟩ := ((hT.eventually (gt_mem_nhds hε)).and self_mem_nhdsWithin).exists
  filter_upwards [h η hη0] with j hj
  refine le_trans ?_ hηε.le
  exact eLpNorm_le_of_ae_bound ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall hj))

/-- derivative of a `C¹` function on the closed disk along a rotation orbit. -/
theorem RES_hasDerivAt_rot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E)
    (hg : ContDiffOn ℝ 1 g (closedBall 0 1)) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (β : ℝ) :
    HasDerivAt (fun t : ℝ => g (Complex.exp ((t : ℂ) * Complex.I) * z))
      (fderivWithin ℝ g (closedBall 0 1) (Complex.exp ((β : ℂ) * Complex.I) * z)
        (Complex.I * (Complex.exp ((β : ℂ) * Complex.I) * z))) β := by
  have hγ : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I) * z)
      (Complex.I * (Complex.exp ((β : ℂ) * Complex.I) * z)) β := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) (1 * Complex.I) β :=
      ((hasDerivAt_id β).ofReal_comp).mul_const Complex.I
    have h2 := (h1.cexp).mul_const z
    refine h2.congr_deriv ?_; ring
  have hmem : Complex.exp ((β : ℂ) * Complex.I) * z ∈ closedBall (0 : ℂ) 1 := RES_mapsTo_rot β hz
  have hg' : HasFDerivWithinAt g (fderivWithin ℝ g (closedBall 0 1) (Complex.exp ((β : ℂ) * Complex.I) * z))
      (closedBall 0 1) (Complex.exp ((β : ℂ) * Complex.I) * z) :=
    ((hg.differentiableOn (by simp)) _ hmem).hasFDerivWithinAt
  have := hg'.comp_hasDerivWithinAt (s := Set.univ) β hγ.hasDerivWithinAt
    (fun t _ => RES_mapsTo_rot t hz)
  exact hasDerivWithinAt_univ.mp this

theorem RES_continuousOn_rot_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : ℂ → E)
    (hg : ContDiffOn ℝ 1 g (closedBall 0 1)) :
    ContinuousOn (fun q : ℝ × ℂ => fderivWithin ℝ g (closedBall 0 1)
        (Complex.exp ((q.1 : ℂ) * Complex.I) * q.2)
        (Complex.I * (Complex.exp ((q.1 : ℂ) * Complex.I) * q.2))) (Set.univ ×ˢ closedBall 0 1) := by
  have hm : Continuous (fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.I) * q.2) := by fun_prop
  have hD := hg.continuousOn_fderivWithin RES_uniqueDiffOn_closedBall le_rfl
  refine ContinuousOn.clm_apply (hD.comp hm.continuousOn ?_) (continuous_const.mul hm).continuousOn
  intro q hq; exact RES_mapsTo_rot q.1 hq.2

theorem RES_continuousOn_rot {E : Type*} [TopologicalSpace E] (g : ℂ → E)
    (hg : ContinuousOn g (closedBall 0 1)) :
    ContinuousOn (fun q : ℝ × ℂ => g (Complex.exp ((q.1 : ℂ) * Complex.I) * q.2))
      (Set.univ ×ˢ closedBall 0 1) := by
  have hm : Continuous (fun q : ℝ × ℂ => Complex.exp ((q.1 : ℂ) * Complex.I) * q.2) := by fun_prop
  exact hg.comp hm.continuousOn (fun q hq => RES_mapsTo_rot q.1 hq.2)

/-- `∂ₛ + i∂ₜ` of `a·g - b·h`. -/
theorem RES_dbar_lin (a b : ℂ) (g h : ℂ → ℂ) (z : ℂ) (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) :
    ds (fun ζ => a * g ζ - b * h ζ) z + Complex.I * dt (fun ζ => a * g ζ - b * h ζ) z =
      a * (ds g z + Complex.I * dt g z) - b * (ds h z + Complex.I * dt h z) := by
  have hd : HasFDerivAt (fun ζ => a * g ζ - b * h ζ) (a • fderiv ℝ g z - b • fderiv ℝ h z) z :=
    HasFDerivAt.sub (HasFDerivAt.const_mul hg.hasFDerivAt a) (HasFDerivAt.const_mul hh.hasFDerivAt b)
  unfold ds dt
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

/-- continuity of `∂ₛ g + i ∂ₜ g` on the open disk. -/
theorem RES_continuousOn_dbar (g : ℂ → ℂ) (hg : ContDiffOn ℝ 1 g (closedBall 0 1)) :
    ContinuousOn (fun z => ds g z + Complex.I * dt g z) (ball 0 1) := by
  have h := (hg.mono ball_subset_closedBall).continuousOn_fderiv_of_isOpen isOpen_ball le_rfl
  exact (h.clm_apply continuousOn_const).add (continuousOn_const.mul (h.clm_apply continuousOn_const))

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- rotation invariance of the `L^p` norm on the unit disk. -/
theorem RES_eLpNorm_comp_rot (g : ℂ → ℂ) (β : ℝ) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun z => g (Complex.exp ((β : ℂ) * Complex.I) * z)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) =
      eLpNorm g (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm hp0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm hp0 ENNReal.ofReal_ne_top]
  congr 1
  exact setLIntegral_ball_comp_mul_of_norm_eq_one _ (Complex.norm_exp_ofReal_mul_I β) 1
    (fun z => ‖g z‖ₑ ^ (ENNReal.ofReal p).toReal)

/-- the pointwise algebra behind the decomposition of the residual. -/
theorem RES_alg (α : ℝ) (hα : α ≠ 0) (e1 ek : ℂ) (L0 L1 Ψa Ψ0 : ℂ →L[ℝ] ℂ)
    (hΨa : ∀ y, Ψa y = e1 * L1 (ek * y)) (hΨ0 : ∀ y, Ψ0 y = L0 y)
    (a b Q ra rb fa fb Φ' P' dq : ℂ)
    (ha : a = ek * b + (α : ℝ) • (ek * Q))
    (hdq : dq = (α : ℂ)⁻¹ * (e1 * (ra + fa - L1 a) - (rb + fb - L0 b))) :
    dq + L0 Q - (Φ' - P') =
      (((α⁻¹ : ℝ) • (e1 * fa - fb) - Φ') + (α : ℂ)⁻¹ * (e1 * ra - rb) -
        (((α⁻¹ : ℝ) • (Ψa - Ψ0)) b - P')) - (α : ℂ) * (((α⁻¹ : ℝ) • (Ψa - Ψ0)) Q) := by
  have hL1 : L1 a = L1 (ek * b) + (α : ℝ) • L1 (ek * Q) := by rw [ha, map_add, map_smul]
  rw [hdq, hL1]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, hΨa, hΨ0,
    Complex.real_smul]
  have hα' : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα
  push_cast
  field_simp
  ring

/-- `∂ₛ + i∂ₜ` of the twisted difference quotient on the open disk. -/
theorem RES_dbar_q (k : ℤ) (α : ℝ) (w : ℂ → ℂ) (hw : ContDiffOn ℝ 1 w (closedBall 0 1))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    let q : ℂ → ℂ := fun z => (Complex.exp (-((k : ℂ) * α) * Complex.I) *
        w (Complex.exp ((α : ℂ) * Complex.I) * z) - w z) / (α : ℂ)
    ds q z + Complex.I * dt q z =
      (α : ℂ)⁻¹ * (Complex.exp (-(((k : ℂ) + 1) * α) * Complex.I) *
        (ds w (Complex.exp ((α : ℂ) * Complex.I) * z) +
          Complex.I * dt w (Complex.exp ((α : ℂ) * Complex.I) * z)) -
        (ds w z + Complex.I * dt w z)) := by
  intro q
  set c := Complex.exp ((α : ℂ) * Complex.I) with hc
  have hdiff : ∀ ζ ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ w ζ := fun ζ hζ =>
    ((hw.differentiableOn (by simp)) ζ (ball_subset_closedBall hζ)).differentiableAt
      (closedBall_mem_nhds_of_mem hζ)
  have hcz : c * z ∈ ball (0 : ℂ) 1 := RES_mapsTo_rot_ball α hz
  have hwc : DifferentiableAt ℝ (fun ζ => w (c * ζ)) z := by
    have : DifferentiableAt ℝ (fun ζ : ℂ => c * ζ) z := (differentiableAt_id.const_mul c)
    exact (hdiff _ hcz).comp z this
  have hq : q = fun ζ => ((α : ℂ)⁻¹ * Complex.exp (-((k : ℂ) * α) * Complex.I)) * w (c * ζ) -
      (α : ℂ)⁻¹ * w ζ := by
    funext ζ; simp only [q, hc]; ring
  rw [hq, RES_dbar_lin _ _ _ _ z hwc (hdiff z hz), ds_add_I_mul_dt_comp_mul w c z (hdiff _ hcz)]
  have hconj : (starRingEnd ℂ) c = Complex.exp (-(α : ℂ) * Complex.I) := by
    rw [hc, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofReal]
  rw [hconj]
  have he : Complex.exp (-((k : ℂ) * α) * Complex.I) * Complex.exp (-(α : ℂ) * Complex.I) =
      Complex.exp (-(((k : ℂ) + 1) * α) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; ring
  linear_combination ((α : ℂ)⁻¹ * (ds w (c * z) + Complex.I * dt w (c * z))) * he

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- `e^{-i(k+1)β}` -/
noncomputable def RES_e1 (k : ℤ) (β : ℝ) : ℂ := Complex.exp (-(((k : ℂ) + 1) * β) * Complex.I)
/-- `e^{ikβ}` -/
noncomputable def RES_ek (k : ℤ) (β : ℝ) : ℂ := Complex.exp (((k : ℂ) * β) * Complex.I)
/-- `e^{iβ}` -/
noncomputable def RES_c (β : ℝ) : ℂ := Complex.exp ((β : ℂ) * Complex.I)

theorem RES_hasDerivAt_e1 (k : ℤ) (β : ℝ) :
    HasDerivAt (RES_e1 k) ((-((k : ℂ) + 1) * Complex.I) * RES_e1 k β) β := by
  have h1 : HasDerivAt (fun t : ℝ => -(((k : ℂ) + 1) * (t : ℂ)) * Complex.I)
      (-(((k : ℂ) + 1) * 1) * Complex.I) β :=
    ((((hasDerivAt_id β).ofReal_comp).const_mul ((k : ℂ) + 1)).neg).mul_const Complex.I
  unfold RES_e1
  refine (h1.cexp).congr_deriv ?_; ring

theorem RES_hasDerivAt_ek (k : ℤ) (β : ℝ) :
    HasDerivAt (RES_ek k) (((k : ℂ) * Complex.I) * RES_ek k β) β := by
  have h1 : HasDerivAt (fun t : ℝ => ((k : ℂ) * (t : ℂ)) * Complex.I)
      (((k : ℂ) * 1) * Complex.I) β :=
    (((hasDerivAt_id β).ofReal_comp).const_mul (k : ℂ)).mul_const Complex.I
  unfold RES_ek
  refine (h1.cexp).congr_deriv ?_; ring

theorem RES_continuous_e1 (k : ℤ) : Continuous (RES_e1 k) := by unfold RES_e1; fun_prop
theorem RES_continuous_ek (k : ℤ) : Continuous (RES_ek k) := by unfold RES_ek; fun_prop

@[simp] theorem RES_e1_zero (k : ℤ) : RES_e1 k 0 = 1 := by simp [RES_e1]
@[simp] theorem RES_ek_zero (k : ℤ) : RES_ek k 0 = 1 := by simp [RES_ek]
@[simp] theorem RES_c_zero : RES_c 0 = 1 := by simp [RES_c]

/-- the `f`-family `β ↦ e^{-i(k+1)β} f(e^{iβ} z)` and its `β`-derivative. -/
noncomputable def RES_Φ (k : ℤ) (f : ℂ → ℂ) (β : ℝ) (z : ℂ) : ℂ := RES_e1 k β * f (RES_c β * z)

noncomputable def RES_Φ' (k : ℤ) (f : ℂ → ℂ) (β : ℝ) (z : ℂ) : ℂ :=
  (-((k : ℂ) + 1) * Complex.I) * RES_e1 k β * f (RES_c β * z) +
    RES_e1 k β * fderivWithin ℝ f (closedBall 0 1) (RES_c β * z) (Complex.I * (RES_c β * z))

theorem RES_hasDerivAt_Φ (k : ℤ) (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) (β : ℝ) :
    HasDerivAt (fun t => RES_Φ k f t z) (RES_Φ' k f β z) β := by
  have h := (RES_hasDerivAt_e1 k β).mul (RES_hasDerivAt_rot f hf z hz β)
  exact h

theorem RES_continuousOn_Φ' (k : ℤ) (f : ℂ → ℂ) (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) :
    ContinuousOn (fun q : ℝ × ℂ => RES_Φ' k f q.1 q.2) (Set.univ ×ˢ closedBall 0 1) := by
  have he : Continuous (fun q : ℝ × ℂ => RES_e1 k q.1) := (RES_continuous_e1 k).comp continuous_fst
  have h1 := RES_continuousOn_rot f hf.continuousOn
  have h2 := RES_continuousOn_rot_deriv f hf
  unfold RES_Φ'
  exact ((continuous_const.mul he).continuousOn.mul h1).add (he.continuousOn.mul h2)

theorem RES_continuousOn_Φ (k : ℤ) (f : ℂ → ℂ) (hf : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (fun q : ℝ × ℂ => RES_Φ k f q.1 q.2) (Set.univ ×ˢ closedBall 0 1) := by
  have he : Continuous (fun q : ℝ × ℂ => RES_e1 k q.1) := (RES_continuous_e1 k).comp continuous_fst
  exact he.continuousOn.mul (RES_continuousOn_rot f hf)

/-- the operator family `β ↦ e^{-i(k+1)β} A(e^{iβ} z)(e^{ikβ} ·)` and its `β`-derivative. -/
noncomputable def RES_Ψ (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (β : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ (RES_e1 k β)).comp
    ((A (RES_c β * z)).comp (ContinuousLinearMap.mul ℝ ℂ (RES_ek k β)))

noncomputable def RES_Ψ' (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (β : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.mul ℝ ℂ ((-((k : ℂ) + 1) * Complex.I) * RES_e1 k β)).comp
      ((A (RES_c β * z)).comp (ContinuousLinearMap.mul ℝ ℂ (RES_ek k β))) +
    (ContinuousLinearMap.mul ℝ ℂ (RES_e1 k β)).comp
      ((fderivWithin ℝ A (closedBall 0 1) (RES_c β * z) (Complex.I * (RES_c β * z))).comp
          (ContinuousLinearMap.mul ℝ ℂ (RES_ek k β)) +
        (A (RES_c β * z)).comp (ContinuousLinearMap.mul ℝ ℂ (((k : ℂ) * Complex.I) * RES_ek k β)))

theorem RES_hasDerivAt_mulL {e : ℝ → ℂ} {e' : ℂ} {β : ℝ} (he : HasDerivAt e e' β) :
    HasDerivAt (fun t => ContinuousLinearMap.mul ℝ ℂ (e t)) (ContinuousLinearMap.mul ℝ ℂ e') β :=
  (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp_hasDerivAt β he

theorem RES_hasDerivAt_Ψ (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ 1 A (closedBall 0 1))
    (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) (β : ℝ) :
    HasDerivAt (fun t => RES_Ψ k A t z) (RES_Ψ' k A β z) β := by
  have hin := (RES_hasDerivAt_rot A hA z hz β).clm_comp (RES_hasDerivAt_mulL (RES_hasDerivAt_ek k β))
  exact (RES_hasDerivAt_mulL (RES_hasDerivAt_e1 k β)).clm_comp hin

theorem RES_continuousOn_Ψ' (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) :
    ContinuousOn (fun q : ℝ × ℂ => RES_Ψ' k A q.1 q.2) (Set.univ ×ˢ closedBall 0 1) := by
  have hm : Continuous (ContinuousLinearMap.mul ℝ ℂ) := (ContinuousLinearMap.mul ℝ ℂ).continuous
  have he1 : Continuous (fun q : ℝ × ℂ => RES_e1 k q.1) := (RES_continuous_e1 k).comp continuous_fst
  have hek : Continuous (fun q : ℝ × ℂ => RES_ek k q.1) := (RES_continuous_ek k).comp continuous_fst
  have hA1 := RES_continuousOn_rot A hA.continuousOn
  have hA2 := RES_continuousOn_rot_deriv A hA
  unfold RES_Ψ'
  refine ContinuousOn.add ?_ ?_
  · exact (hm.comp (continuous_const.mul he1)).continuousOn.clm_comp
      (hA1.clm_comp (hm.comp hek).continuousOn)
  · exact (hm.comp he1).continuousOn.clm_comp ((hA2.clm_comp (hm.comp hek).continuousOn).add
      (hA1.clm_comp (hm.comp (continuous_const.mul hek)).continuousOn))

theorem RES_continuousOn_Ψ (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (hA : ContinuousOn A (closedBall 0 1)) :
    ContinuousOn (fun q : ℝ × ℂ => RES_Ψ k A q.1 q.2) (Set.univ ×ˢ closedBall 0 1) := by
  have hm : Continuous (ContinuousLinearMap.mul ℝ ℂ) := (ContinuousLinearMap.mul ℝ ℂ).continuous
  have he1 : Continuous (fun q : ℝ × ℂ => RES_e1 k q.1) := (RES_continuous_e1 k).comp continuous_fst
  have hek : Continuous (fun q : ℝ × ℂ => RES_ek k q.1) := (RES_continuous_ek k).comp continuous_fst
  unfold RES_Ψ
  exact (hm.comp he1).continuousOn.clm_comp
    ((RES_continuousOn_rot A hA).clm_comp (hm.comp hek).continuousOn)

theorem RES_Ψ_apply (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (β : ℝ) (z y : ℂ) :
    RES_Ψ k A β z y = RES_e1 k β * A (RES_c β * z) (RES_ek k β * y) := by
  simp [RES_Ψ]

theorem RES_Ψ_zero_apply (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (z y : ℂ) : RES_Ψ k A 0 z y = A z y := by
  simp [RES_Ψ]

theorem RES_Φ_zero (k : ℤ) (f : ℂ → ℂ) (z : ℂ) : RES_Φ k f 0 z = f z := by simp [RES_Φ]

/-- the limit terms combine to the right-hand side of the statement. -/
theorem RES_limit_eq (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (f : ℂ → ℂ) (z v : ℂ) :
    RES_Φ' k f 0 z - RES_Ψ' k A 0 z v =
      fderivWithin ℝ f (closedBall 0 1) z (Complex.I * z) -
        Complex.I * ((k : ℂ) + 1) * (f z - A z v) -
        fderivWithin ℝ A (closedBall 0 1) z (Complex.I * z) v -
        A z (Complex.I * (k : ℂ) * v) := by
  simp only [RES_Φ', RES_Ψ', RES_e1_zero, RES_ek_zero, RES_c_zero, one_mul, mul_one,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply']
  have : (k : ℂ) * Complex.I * v = Complex.I * (k : ℂ) * v := by ring
  rw [this]
  ring

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem RES_slice {E : Type*} [TopologicalSpace E] (F : ℝ → ℂ → E)
    (hF : ContinuousOn (fun q : ℝ × ℂ => F q.1 q.2) (Set.univ ×ˢ closedBall 0 1)) (β : ℝ) :
    ContinuousOn (F β) (closedBall 0 1) :=
  hF.comp (Continuous.prodMk_right β).continuousOn (fun z hz => ⟨trivial, hz⟩)

theorem RES_enorm_ofReal_inv (a : ℝ) (ha : a ≠ 0) : ‖((a : ℂ))⁻¹‖ₑ = (ENNReal.ofReal |a|)⁻¹ := by
  rw [enorm_inv (Complex.ofReal_ne_zero.mpr ha), ← ofReal_norm_eq_enorm, Complex.norm_real,
    Real.norm_eq_abs]

theorem RES_T2_le (p : ℝ) (hp : 1 ≤ p) (k : ℤ) (a : ℝ) (ha : a ≠ 0) (r : ℂ → ℂ)
    (hr : ContinuousOn r (ball 0 1)) :
    eLpNorm (fun z => (a : ℂ)⁻¹ * (RES_e1 k a * r (RES_c a * z) - r z)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤
      2 * (eLpNorm r (ENNReal.ofReal p) (volume.restrict (ball 0 1)) / ENNReal.ofReal |a|) := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hrc : ContinuousOn (fun z => RES_e1 k a * r (RES_c a * z)) (ball 0 1) :=
    continuousOn_const.mul (hr.comp (continuous_const.mul continuous_id).continuousOn
      (RES_mapsTo_rot_ball a))
  have h1 : eLpNorm (fun z => RES_e1 k a * r (RES_c a * z)) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) = eLpNorm r (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
    have : (fun z => RES_e1 k a * r (RES_c a * z)) = RES_e1 k a • (fun z => r (RES_c a * z)) := rfl
    rw [this, eLpNorm_const_smul]
    have hn : ‖RES_e1 k a‖ₑ = 1 := by
      rw [← ofReal_norm_eq_enorm]
      have : -(((k : ℂ) + 1) * a) = ((-((k + 1) * a) : ℝ) : ℂ) := by push_cast; ring
      simp only [RES_e1, this, Complex.norm_exp_ofReal_mul_I, ENNReal.ofReal_one]
    rw [hn, one_mul]
    exact RES_eLpNorm_comp_rot r a p hp
  have hsub := eLpNorm_sub_le (hrc.aestronglyMeasurable (μ := volume) measurableSet_ball)
    (hr.aestronglyMeasurable (μ := volume) measurableSet_ball) hp1
  have : (fun z => (a : ℂ)⁻¹ * (RES_e1 k a * r (RES_c a * z) - r z)) =
      ((a : ℂ)⁻¹) • ((fun z => RES_e1 k a * r (RES_c a * z)) - r) := rfl
  rw [this, eLpNorm_const_smul, RES_enorm_ofReal_inv a ha]
  calc (ENNReal.ofReal |a|)⁻¹ * eLpNorm ((fun z => RES_e1 k a * r (RES_c a * z)) - r)
          (ENNReal.ofReal p) (volume.restrict (ball 0 1))
        ≤ (ENNReal.ofReal |a|)⁻¹ * (eLpNorm r (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm r (ENNReal.ofReal p) (volume.restrict (ball 0 1))) := by
          rw [← h1]; exact mul_le_mul' le_rfl (by rw [h1] at hsub ⊢; exact hsub)
      _ = 2 * (eLpNorm r (ENNReal.ofReal p) (volume.restrict (ball 0 1)) / ENNReal.ofReal |a|) := by
          rw [div_eq_mul_inv, ← two_mul]; ring

noncomputable def RES_M (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (a : ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (a⁻¹ : ℝ) • (RES_Ψ k A a z - RES_Ψ k A 0 z)
noncomputable def RES_q (k : ℤ) (w : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (Complex.exp (-((k : ℂ) * a) * Complex.I) * w (Complex.exp ((a : ℂ) * Complex.I) * z) - w z) /
    (a : ℂ)
noncomputable def RES_r (A : ℂ → ℂ →L[ℝ] ℂ) (f w : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  ds w ζ + Complex.I * dt w ζ + A ζ (w ζ) - f ζ
noncomputable def RES_T1 (k : ℤ) (f : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (a⁻¹ : ℝ) • (RES_Φ k f a z - RES_Φ k f 0 z) - RES_Φ' k f 0 z
noncomputable def RES_T2 (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (f w : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ)⁻¹ * (RES_e1 k a * RES_r A f w (RES_c a * z) - RES_r A f w z)
noncomputable def RES_T3 (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (v w : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  RES_M k A a z (w z) - RES_Ψ' k A 0 z (v z)
noncomputable def RES_T4 (k : ℤ) (A : ℂ → ℂ →L[ℝ] ℂ) (w : ℂ → ℂ) (a : ℝ) (z : ℂ) : ℂ :=
  (a : ℂ) * RES_M k A a z (RES_q k w a z)

theorem RES_pointwise (A : ℂ → ℂ →L[ℝ] ℂ) (k : ℤ) (f v : ℂ → ℂ) (a : ℝ) (ha : a ≠ 0)
    (w : ℂ → ℂ) (hw : ContDiffOn ℝ 1 w (closedBall 0 1)) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) :
    let q : ℂ → ℂ := fun z => (Complex.exp (-((k : ℂ) * a) * Complex.I) *
        w (Complex.exp ((a : ℂ) * Complex.I) * z) - w z) / (a : ℂ)
    let r : ℂ → ℂ := fun ζ => ds w ζ + Complex.I * dt w ζ + A ζ (w ζ) - f ζ
    ds q z + Complex.I * dt q z + A z (q z) -
        (fderivWithin ℝ f (closedBall 0 1) z (Complex.I * z) -
            Complex.I * ((k : ℂ) + 1) * (f z - A z (v z)) -
            fderivWithin ℝ A (closedBall 0 1) z (Complex.I * z) (v z) -
            A z (Complex.I * (k : ℂ) * v z)) =
      (((a⁻¹ : ℝ) • (RES_Φ k f a z - RES_Φ k f 0 z) - RES_Φ' k f 0 z) +
          (a : ℂ)⁻¹ * (RES_e1 k a * r (RES_c a * z) - r z) -
          (((a⁻¹ : ℝ) • (RES_Ψ k A a z - RES_Ψ k A 0 z)) (w z) - RES_Ψ' k A 0 z (v z))) -
        (a : ℂ) * (((a⁻¹ : ℝ) • (RES_Ψ k A a z - RES_Ψ k A 0 z)) (q z)) := by
  intro q r
  rw [← RES_limit_eq k A f z (v z)]
  have hdq : ds q z + Complex.I * dt q z = _ := RES_dbar_q k a w hw z hz
  have hke : RES_ek k a * Complex.exp (-((k : ℂ) * a) * Complex.I) = 1 := by
    rw [RES_ek, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero
  have hα' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  refine RES_alg a ha (RES_e1 k a) (RES_ek k a) (A z) (A (RES_c a * z)) (RES_Ψ k A a z)
    (RES_Ψ k A 0 z) (RES_Ψ_apply k A a z) (RES_Ψ_zero_apply k A z) (w (RES_c a * z)) (w z) (q z)
    (r (RES_c a * z)) (r z) (f (RES_c a * z)) (RES_Φ k f 0 z) _ _ _ ?_ ?_
  · have : (a : ℂ) * (RES_ek k a * q z) = RES_ek k a *
        (Complex.exp (-((k : ℂ) * a) * Complex.I) * w (RES_c a * z) - w z) := by
      simp only [q, RES_c]; field_simp
    rw [Complex.real_smul, this]
    linear_combination (-(w (RES_c a * z))) * hke
  · rw [hdq, RES_Φ_zero]
    simp only [r, RES_c, RES_e1]
    ring

theorem tendsto_eLpNorm_residual_rotate_sub_div_aux (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (v : ℂ → ℂ) (hv : ContinuousOn v (closedBall 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ j, ContDiffOn ℝ 1 (w j) (closedBall 0 1))
    (hwv : TendstoUniformlyOn w v atTop (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hres : Tendsto (fun j => eLpNorm
      (fun ζ => ds (w j) ζ + Complex.I * dt (w j) ζ + A ζ (w j ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) / ENNReal.ofReal |α j|) atTop (𝓝 0))
    (B : ℝ≥0) (hB : ∀ j, eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ B) :
    Tendsto (fun j =>
      let q : ℂ → ℂ := fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)
      eLpNorm
        (fun ζ => ds q ζ + Complex.I * dt q ζ + A ζ (q ζ) -
          (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
            Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
            fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
            A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  dsimp only
  have hα' : Tendsto α atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.2 ⟨hα, Eventually.of_forall hα0⟩
  have hDc : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall 0 1
  have hsub : Set.Icc (-1 : ℝ) 1 ×ˢ closedBall (0 : ℂ) 1 ⊆ Set.univ ×ˢ closedBall (0 : ℂ) 1 :=
    Set.prod_mono (Set.subset_univ _) le_rfl
  have hUΦ := tendstoUniformlyOn_smul_sub_of_hasDerivAt (closedBall (0 : ℂ) 1) hDc (RES_Φ k f)
    (RES_Φ' k f) 1 one_pos (fun z hz β _ => RES_hasDerivAt_Φ k f hf z hz β)
    ((RES_continuousOn_Φ' k f hf).mono hsub)
  have hUΨ := tendstoUniformlyOn_smul_sub_of_hasDerivAt (closedBall (0 : ℂ) 1) hDc (RES_Ψ k A)
    (RES_Ψ' k A) 1 one_pos (fun z hz β _ => RES_hasDerivAt_Ψ k A hA z hz β)
    ((RES_continuousOn_Ψ' k A hA).mono hsub)
  have hEΦ : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖RES_T1 k f (α j) z‖ < ε := by
    intro ε hε
    filter_upwards [hα'.eventually (Metric.tendstoUniformlyOn_iff.1 hUΦ ε hε)] with j hj z hz
    rw [RES_T1, ← dist_eq_norm, dist_comm]; exact hj z hz
  have hEΨ : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) 1,
      ‖RES_M k A (α j) z - RES_Ψ' k A 0 z‖ < ε := by
    intro ε hε
    filter_upwards [hα'.eventually (Metric.tendstoUniformlyOn_iff.1 hUΨ ε hε)] with j hj z hz
    rw [RES_M, ← dist_eq_norm, dist_comm]; exact hj z hz
  have hEw : ∀ ε > 0, ∀ᶠ j in atTop, ∀ z ∈ closedBall (0 : ℂ) 1, ‖w j z - v z‖ < ε := by
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hwv ε hε] with j hj z hz
    rw [← dist_eq_norm, dist_comm]; exact hj z hz
  obtain ⟨Cv, hCv⟩ := hDc.exists_bound_of_continuousOn hv
  have hΨ's := RES_slice _ (RES_continuousOn_Ψ' k A hA) 0
  obtain ⟨CM, hCM⟩ := hDc.exists_bound_of_continuousOn hΨ's
  have hΦs := RES_slice _ (RES_continuousOn_Φ k f hf.continuousOn)
  have hΦ's := RES_slice _ (RES_continuousOn_Φ' k f hf) 0
  have hΨs := RES_slice _ (RES_continuousOn_Ψ k A hA.continuousOn)
  have hbc : ball (0 : ℂ) 1 ⊆ closedBall 0 1 := ball_subset_closedBall
  -- continuity of the pieces on the open disk
  have cT1 : ∀ a, ContinuousOn (RES_T1 k f a) (ball 0 1) := fun a =>
    ((((hΦs a).sub (hΦs 0)).const_smul (a⁻¹ : ℝ)).sub hΦ's).mono hbc
  have cr : ∀ j, ContinuousOn (RES_r A f (w j)) (ball 0 1) := fun j =>
    ((RES_continuousOn_dbar (w j) (hw j)).add
      ((hA.continuousOn.clm_apply (hw j).continuousOn).mono hbc)).sub (hf.continuousOn.mono hbc)
  have cT2 : ∀ j a, ContinuousOn (RES_T2 k A f (w j) a) (ball 0 1) := fun j a =>
    continuousOn_const.mul ((continuousOn_const.mul ((cr j).comp
      (continuous_const.mul continuous_id).continuousOn (RES_mapsTo_rot_ball a))).sub (cr j))
  have cM : ∀ a, ContinuousOn (RES_M k A a) (closedBall 0 1) := fun a =>
    ((hΨs a).sub (hΨs 0)).const_smul (a⁻¹ : ℝ)
  have cq : ∀ j a, ContinuousOn (RES_q k (w j) a) (closedBall 0 1) := fun j a =>
    ((continuousOn_const.mul ((hw j).continuousOn.comp
      (continuous_const.mul continuous_id).continuousOn (RES_mapsTo_rot a))).sub
        (hw j).continuousOn).div_const _
  have cT3 : ∀ j a, ContinuousOn (RES_T3 k A v (w j) a) (ball 0 1) := fun j a =>
    (((cM a).clm_apply (hw j).continuousOn).sub (hΨ's.clm_apply hv)).mono hbc
  have cT4 : ∀ j a, ContinuousOn (RES_T4 k A (w j) a) (ball 0 1) := fun j a =>
    (continuousOn_const.mul ((cM a).clm_apply (cq j a))).mono hbc
  -- the four limits
  have hT1 := RES_tendsto_eLpNorm_of_unif p (fun j => RES_T1 k f (α j))
    (fun ε hε => (hEΦ ε hε).mono fun j hj z hz => (hj z (hbc hz)).le)
  have hT2 : Tendsto (fun j => 2 * (eLpNorm (RES_r A f (w j)) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) / ENNReal.ofReal |α j|)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul hres (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
    rw [mul_zero] at this; exact this
  have hT3 := RES_tendsto_eLpNorm_of_unif p (fun j => RES_T3 k A v (w j) (α j)) (by
    intro ε hε
    set K := |Cv| + 1 + |CM| with hK
    have hK0 : 0 < K := by positivity
    set η := min 1 (ε / K) with hη
    have hη0 : 0 < η := lt_min one_pos (div_pos hε hK0)
    filter_upwards [hEΨ η hη0, hEw η hη0] with j hj1 hj2 z hz
    have hzD := hbc hz
    have h1 := (hj1 z hzD).le
    have h2 := (hj2 z hzD).le
    have hvz := (hCv z hzD).trans (le_abs_self Cv)
    have hMz := (hCM z hzD).trans (le_abs_self CM)
    have hwz : ‖w j z‖ ≤ |Cv| + 1 := by
      have h3 := norm_le_norm_add_norm_sub' (w j z) (v z)
      have h4 : ‖w j z - v z‖ ≤ 1 := h2.trans (min_le_left _ _)
      linarith
    have e : RES_T3 k A v (w j) (α j) z = (RES_M k A (α j) z - RES_Ψ' k A 0 z) (w j z) +
        RES_Ψ' k A 0 z (w j z - v z) := by
      simp only [RES_T3, ContinuousLinearMap.sub_apply, map_sub]; abel
    show ‖RES_T3 k A v (w j) (α j) z‖ ≤ ε
    calc ‖RES_T3 k A v (w j) (α j) z‖
        ≤ ‖RES_M k A (α j) z - RES_Ψ' k A 0 z‖ * ‖w j z‖ + ‖RES_Ψ' k A 0 z‖ * ‖w j z - v z‖ := by
          rw [e]; exact (norm_add_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
            (ContinuousLinearMap.le_opNorm _ _))
      _ ≤ η * (|Cv| + 1) + |CM| * η :=
          add_le_add (mul_le_mul h1 hwz (norm_nonneg _) hη0.le)
            (mul_le_mul hMz h2 (norm_nonneg _) (abs_nonneg _))
      _ = η * K := by rw [hK]; ring
      _ ≤ ε := (le_div_iff₀ hK0).1 (min_le_right _ _))
  have hT4ev : ∀ᶠ j in atTop, eLpNorm (RES_T4 k A (w j) (α j)) (ENNReal.ofReal p)
      (volume.restrict (ball 0 1)) ≤ ENNReal.ofReal (|α j| * (|CM| + 1)) * (B : ℝ≥0∞) := by
    filter_upwards [hEΨ 1 one_pos] with j hj
    have hb : ∀ z ∈ ball (0 : ℂ) 1, ‖RES_T4 k A (w j) (α j) z‖ ≤
        (|α j| * (|CM| + 1)) * ‖RES_q k (w j) (α j) z‖ := by
      intro z hz
      have hzD := hbc hz
      have hMn : ‖RES_M k A (α j) z‖ ≤ |CM| + 1 := by
        have h3 := norm_le_norm_add_norm_sub' (RES_M k A (α j) z) (RES_Ψ' k A 0 z)
        linarith [(hj z hzD).le, (hCM z hzD).trans (le_abs_self CM)]
      rw [RES_T4, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hMn (norm_nonneg _))) (abs_nonneg _)
    have hle := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
      (c := (|α j| * (|CM| + 1)).toNNReal) (μ := volume.restrict (ball (0 : ℂ) 1))
      (f := RES_T4 k A (w j) (α j)) (g := RES_q k (w j) (α j))
      ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz => by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity), coe_nnnorm,
          coe_nnnorm]
        exact hb z hz)) (ENNReal.ofReal p)
    rw [ENNReal.smul_def, smul_eq_mul] at hle
    exact hle.trans (mul_le_mul' le_rfl (hB j))
  have hU4 : Tendsto (fun j => ENNReal.ofReal (|α j| * (|CM| + 1)) * (B : ℝ≥0∞)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun j => |α j| * (|CM| + 1)) atTop (𝓝 0) := by
      simpa using (hα.abs).mul_const (|CM| + 1)
    have := ENNReal.Tendsto.mul_const (b := (B : ℝ≥0∞)) (ENNReal.tendsto_ofReal h0) (Or.inr ENNReal.coe_ne_top)
    simpa using this
  have hU := ((hT1.add hT2).add hT3).add hU4
  simp only [add_zero] at hU
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hT4ev] with j hj4
  have m1 := (cT1 (α j)).aestronglyMeasurable (μ := volume) measurableSet_ball
  have m2 := (cT2 j (α j)).aestronglyMeasurable (μ := volume) measurableSet_ball
  have m3 := (cT3 j (α j)).aestronglyMeasurable (μ := volume) measurableSet_ball
  have m4 := (cT4 j (α j)).aestronglyMeasurable (μ := volume) measurableSet_ball
  have hcongr := eLpNorm_congr_ae (p := ENNReal.ofReal p) (μ := volume.restrict (ball (0 : ℂ) 1))
    (g := RES_T1 k f (α j) + RES_T2 k A f (w j) (α j) - RES_T3 k A v (w j) (α j) -
      RES_T4 k A (w j) (α j))
    ((ae_restrict_iff' measurableSet_ball).2 (Eventually.of_forall fun z hz =>
      RES_pointwise A k f v (α j) (hα0 j) (w j) (hw j) z hz))
  rw [hcongr]
  calc _ ≤ eLpNorm (RES_T1 k f (α j) + RES_T2 k A f (w j) (α j) - RES_T3 k A v (w j) (α j))
          (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
        eLpNorm (RES_T4 k A (w j) (α j)) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) :=
        eLpNorm_sub_le ((m1.add m2).sub m3) m4 hp1
    _ ≤ eLpNorm (RES_T1 k f (α j)) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (RES_T2 k A f (w j) (α j)) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (RES_T3 k A v (w j) (α j)) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) +
          eLpNorm (RES_T4 k A (w j) (α j)) (ENNReal.ofReal p) (volume.restrict (ball 0 1)) := by
        gcongr
        exact (eLpNorm_sub_le (m1.add m2) m3 hp1).trans
          (add_le_add (eLpNorm_add_le m1 m2 hp1) le_rfl)
    _ ≤ _ := by
        gcongr
        exact RES_T2_le p hp k (α j) (hα0 j) (RES_r A f (w j)) (cr j)

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (A : ℂ → ℂ →L[ℝ] ℂ)
    (hA : ContDiffOn ℝ 1 A (closedBall 0 1)) (k : ℤ) (p : ℝ) (hp : 1 ≤ p) (f : ℂ → ℂ)
    (hf : ContDiffOn ℝ 1 f (closedBall 0 1)) (v : ℂ → ℂ) (hv : ContinuousOn v (closedBall 0 1))
    (w : ℕ → ℂ → ℂ) (hw : ∀ j, ContDiffOn ℝ 1 (w j) (closedBall 0 1))
    (hwv : TendstoUniformlyOn w v atTop (closedBall 0 1))
    (α : ℕ → ℝ) (hα0 : ∀ j, α j ≠ 0) (hα : Tendsto α atTop (𝓝 0))
    (hres : Tendsto (fun j => eLpNorm
      (fun ζ => ds (w j) ζ + Complex.I * dt (w j) ζ + A ζ (w j ζ) - f ζ) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) / ENNReal.ofReal |α j|) atTop (𝓝 0))
    (B : ℝ≥0) (hB : ∀ j, eLpNorm (fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)) (ENNReal.ofReal p)
        (volume.restrict (ball 0 1)) ≤ B) :
    Tendsto (fun j =>
      let q : ℂ → ℂ := fun z => (Complex.exp (-((k : ℂ) * α j) * Complex.I) *
        w j (Complex.exp ((α j : ℂ) * Complex.I) * z) - w j z) / (α j : ℂ)
      eLpNorm
        (fun ζ => ds q ζ + Complex.I * dt q ζ + A ζ (q ζ) -
          (fderivWithin ℝ f (closedBall 0 1) ζ (Complex.I * ζ) -
            Complex.I * ((k : ℂ) + 1) * (f ζ - A ζ (v ζ)) -
            fderivWithin ℝ A (closedBall 0 1) ζ (Complex.I * ζ) (v ζ) -
            A ζ (Complex.I * (k : ℂ) * v ζ))) (ENNReal.ofReal p)
          (volume.restrict (ball 0 1))) atTop (𝓝 0) :=
  tendsto_eLpNorm_residual_rotate_sub_div_aux A hA k p hp f hf v hv w hw hwv α hα0 hα hres B hB
