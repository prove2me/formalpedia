-- Prove2me | solution 1 for FiniteEnergyPlane.exists_dbarJ_chart_residual_estimates
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-05T23:50:40.21428+00:00
-- url     : https://prove2.me/submissions/ada5152f-0eb8-4aef-98c9-9ae0efb87771
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Mathlib
import Theorems.hex_86.hex_a6.Thm_DbarRegularity_sobolevNorm_congr_of_eqOn
import Theorems.hex_9c.hex_bc.Thm_DbarRegularity_sobolevNorm_const_smul
import Theorems.hex_c6.hex_0f.Thm_DbarRegularity_exists_jet_bounds_of_sobolevNorm_two
import Theorems.hex_42.hex_3e.Thm_DbarRegularity_sobolevNorm_one_superposition_remainder_le
import Theorems.hex_81.hex_dc.Thm_JHolomorphic_deriv_dbarJ_eq_fderiv_chart
import Theorems.hex_67.hex_3a.Thm_JHolomorphic_exists_contDiffOn_eq_dbarJ_chart
import Theorems.hex_4d.hex_c3.Thm_FiniteEnergyPlane_exists_chart_dbar_iteratedFDeriv_le
import Theorems.hex_09.hex_03.Thm_FiniteEnergyPlane_sobolevNorm_one_le_of_norm_le
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

/-- Chain rule for `∂̄_J` of a section in a chart. -/
theorem res_chain (r : ℝ) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (J' : V 1 → V 1 →L[ℝ] V 1) (ξ : ℂ → V 1) (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1)
    (hξ : DifferentiableAt ℝ ξ z) (hξr : ξ z ∈ ball (0 : V 1) r) :
    JHolomorphic.dbarJ J' (fun w => Φ (w, ξ w)) z =
      fderiv ℝ Φ (z, ξ z) (1, fderiv ℝ ξ z 1) +
        J' (Φ (z, ξ z)) (fderiv ℝ Φ (z, ξ z) (Complex.I, fderiv ℝ ξ z Complex.I)) := by
  have hopen : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) := isOpen_ball.prod isOpen_ball
  have hmem : (z, ξ z) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r := ⟨hz, hξr⟩
  have hdiff : DifferentiableAt ℝ Φ (z, ξ z) :=
    ((hΦ.mono (Set.prod_mono ball_subset_closedBall le_rfl)).contDiffAt
      (hopen.mem_nhds hmem)).differentiableAt (by simp)
  have hd : HasFDerivAt (fun w => Φ (w, ξ w))
      ((fderiv ℝ Φ (z, ξ z)).comp ((ContinuousLinearMap.id ℝ ℂ).prod (fderiv ℝ ξ z))) z :=
    hdiff.hasFDerivAt.comp z ((hasFDerivAt_id z).prodMk hξ.hasFDerivAt)
  simp only [JHolomorphic.dbarJ, hd.fderiv]
  rfl

theorem res_le_of_ofReal_le (x : ℝ) (c : ℝ≥0) (h : ENNReal.ofReal x ≤ c) : x ≤ c := by
  have := (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 h
  simpa using this

theorem res_ofReal_prod_le {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (x : A)
    (y : B) (α : ℝ≥0∞) (hx : ENNReal.ofReal ‖x‖ ≤ α) (hy : ENNReal.ofReal ‖y‖ ≤ α) :
    ENNReal.ofReal ‖(x, y)‖ ≤ α := by
  rw [Prod.norm_def]
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h]; exact hy
  · rw [max_eq_left h]; exact hx

theorem res_radius (c ρ : ℝ) (hc : 0 ≤ c) (hρ : 0 < ρ) : 2 * c * (ρ / (4 * (c + 1))) < ρ := by
  have h1 : 0 < 4 * (c + 1) := by positivity
  rw [mul_div_assoc', div_lt_iff₀ h1]
  nlinarith

theorem res_arith (CB CJ mM A sx sy E : ℝ≥0∞) (hE : E ≤ mM * A) :
    CB * (E + CJ * sx + CJ * sy) * (CJ * sy + CJ * sy) + CB * (CJ * sy) * (CJ * sx) ≤
      (CB * (mM + CJ) * (2 * CJ) + CB * CJ * CJ) * (A + sx + sy) * sy := by
  have h1 : E + CJ * sx + CJ * sy ≤ (mM + CJ) * (A + sx + sy) :=
    calc E + CJ * sx + CJ * sy ≤ mM * A + CJ * sx + CJ * sy := by gcongr
      _ ≤ mM * A + CJ * sx + CJ * sy + (mM * sx + mM * sy + CJ * A) := le_self_add
      _ = (mM + CJ) * (A + sx + sy) := by ring
  have h2 : CJ * sx ≤ CJ * (A + sx + sy) := by
    gcongr
    exact le_add_right le_add_self
  calc CB * (E + CJ * sx + CJ * sy) * (CJ * sy + CJ * sy) + CB * (CJ * sy) * (CJ * sx)
      ≤ CB * ((mM + CJ) * (A + sx + sy)) * (CJ * sy + CJ * sy) +
          CB * (CJ * sy) * (CJ * (A + sx + sy)) := by gcongr
    _ = (CB * (mM + CJ) * (2 * CJ) + CB * CJ * CJ) * (A + sx + sy) * sy := by ring

theorem exists_dbarJ_chart_residual_estimates_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (k : ℕ) (r₁ C K : ℝ≥0), 0 < r₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        (∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, 0)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ C * ENNReal.ofReal ε) ∧
        ∀ ξ η : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → ContDiffOn ℝ ∞ η (closedBall 0 1) →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ r₁ →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) η ≤ r₁ →
          (∀ z ∈ ball (0 : ℂ) 1,
            deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 +
              JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w)) z = 0) →
          ∃ g' : ℂ → V 1, ContDiffOn ℝ ∞ g' (closedBall 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1,
              g' z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w + η w)) z = 0) ∧
            DbarRegularity.sobolevNorm 1 p (ball 0 1) g' ≤
              K * (ENNReal.ofReal ε + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ +
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η) *
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η := by
  -- the chart expression of `∂̄_{J̃}`
  set f : (V 1 → V 1 →L[ℝ] V 1) → ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun J x =>
    fderiv ℝ Φ (x.1, x.2.1) (1, x.2.2 1) +
      Jtilde H J (Φ (x.1, x.2.1)) (fderiv ℝ Φ (x.1, x.2.1) (Complex.I, x.2.2 Complex.I)) with hfdef
  have hu₀ne : ∀ z ∈ closedBall (0 : ℂ) 1, u₀ z ≠ 0 := fun z hz =>
    hu₀.1.2.2.1 z ⟨hz, by simp⟩
  have hΦne : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0 := fun z hz => by
    rw [(hΦ0 z hz).1]; exact hu₀ne z hz
  have hJt : ∀ J, IsCompatibleXiStructure H J → ContDiffOn ℝ ∞ (Jtilde H J) {y | y ≠ 0} :=
    fun J hJ => (jtilde_isAlmostComplexOn H hH J hJ).1.2.1
  obtain ⟨ρ', M, hρ', hρ'r, hne, hbd⟩ :=
    exists_chart_dbar_iteratedFDeriv_le H hH J₀ hJ₀ r hr Φ hΦ hΦne f (fun _ _ => rfl)
  obtain ⟨CJ, hCJ⟩ := DbarRegularity.exists_jet_bounds_of_sobolevNorm_two (E := V 1) p hp hp'
  have hp1 : (1 : ℝ≥0∞) ≤ p := le_of_lt (lt_of_le_of_lt (by norm_num) hp)
  obtain ⟨CB, hCB⟩ := DbarRegularity.sobolevNorm_one_superposition_remainder_le
    (X := V 1 × (ℂ →L[ℝ] V 1)) (Y := V 1) p hp1 hp' ρ' M
  obtain ⟨C1, hC1⟩ := sobolevNorm_one_le_of_norm_le (E := V 1) p (ball 0 1) measurableSet_ball
    measure_ball_lt_top.ne 1
  -- `J₀` itself satisfies the hypotheses with `ε = 0`
  have hJ₀close : IsXiClose H 3 0 J₀ J₀ := fun m _ x _ => by simp
  have hf₀ := (hbd 0 (by norm_num) J₀ hJ₀ hJ₀close).1
  -- radius
  set r₁ : ℝ≥0 := Real.toNNReal (ρ' / (4 * ((CJ : ℝ) + 1))) with hr₁def
  have hr₁ : 0 < r₁ := by
    rw [hr₁def, Real.toNNReal_pos]; positivity
  have hrad : ((2 * CJ * r₁ : ℝ≥0) : ℝ) < ρ' := by
    have : ((r₁ : ℝ≥0) : ℝ) = ρ' / (4 * ((CJ : ℝ) + 1)) := by
      rw [hr₁def, Real.coe_toNNReal _ (by positivity)]
    push_cast; rw [this]; exact res_radius CJ ρ' CJ.2 hρ'
  set mM : ℝ≥0 := Real.toNNReal |M| with hmM
  refine ⟨3, r₁, C1 * Real.toNNReal (|M| + 1),
    CB * (mM + CJ) * (2 * CJ) + CB * CJ * CJ, hr₁, ?_⟩
  intro ε hε hε1 J hJ hJclose
  have hb := hbd ε hε1 J hJ hJclose
  have hballsub : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    ball_subset_closedBall hz
  -- the chart difference
  set D : ℂ × (V 1 × (ℂ →L[ℝ] V 1)) → V 1 := fun y => f J y - f J₀ y with hDdef
  have hD : ContDiffOn ℝ 3 D (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ') :=
    hb.1.sub hf₀
  have hopenΩ : IsOpen (ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ') :=
    isOpen_ball.prod isOpen_ball
  constructor
  · ---------------- part 1
    obtain ⟨g₀, hg₀, hg₀eq⟩ := JHolomorphic.exists_contDiffOn_eq_dbarJ_chart (Jtilde H J)
      {y | y ≠ 0} isOpen_ne (hJt J hJ) r Φ hΦ (fun _ => 0) contDiffOn_const
      (fun _ _ => mem_ball_self hr) (fun z hz => hΦne z hz)
    -- on the open disk, `g₀ = f J (·, 0) = D (·, 0)`
    have hg₀D : ∀ z ∈ ball (0 : ℂ) 1, g₀ z = D (z, 0) := by
      intro z hz
      have h1 := res_chain r Φ hΦ (Jtilde H J) (fun _ => 0) z hz
        (differentiableAt_const _) (mem_ball_self hr)
      have h0 := res_chain r Φ hΦ (Jtilde H J₀) (fun _ => 0) z hz
        (differentiableAt_const _) (mem_ball_self hr)
      have hhol : JHolomorphic.dbarJ (Jtilde H J₀) u₀ z = 0 :=
        (hu₀.1.2.2.2.1 z ⟨hz, by simp⟩).2
      have heq : (fun w => Φ (w, (fun _ => (0 : V 1)) w)) =ᶠ[𝓝 z] u₀ := by
        filter_upwards [closedBall_mem_nhds_of_mem hz] with w hw
        exact (hΦ0 w hw).1
      have h0' : JHolomorphic.dbarJ (Jtilde H J₀) (fun w => Φ (w, (fun _ => (0 : V 1)) w)) z =
          JHolomorphic.dbarJ (Jtilde H J₀) u₀ z := by
        simp only [JHolomorphic.dbarJ, heq.fderiv_eq, heq.eq_of_nhds]
      rw [hg₀eq z hz, h1]
      simp only [hDdef, hfdef]
      rw [h0', hhol] at h0
      simp only [fderiv_const_apply, Pi.zero_apply, ContinuousLinearMap.zero_apply] at h0 ⊢
      simp only [Prod.fst_zero, Prod.snd_zero, ContinuousLinearMap.zero_apply]
      rw [← h0, sub_zero]
    refine ⟨-g₀, hg₀.neg, fun z hz => by simp [hg₀eq z hz], ?_⟩
    -- scaling
    set c : ℝ := (|M| + 1) * ε with hc
    have hcpos : 0 < c := by positivity
    have hMc : M * ε ≤ c := by
      rw [hc]; nlinarith [le_abs_self M]
    set φ : ℂ → V 1 := fun z => c⁻¹ • -D (z, 0) with hφ
    have hmapsto : ∀ z ∈ ball (0 : ℂ) 1,
        ((z, (0 : V 1 × (ℂ →L[ℝ] V 1))) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1 × (ℂ →L[ℝ] V 1)) ρ') :=
      fun z hz => ⟨hz, mem_ball_self hρ'⟩
    have hDdiff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ D (z, 0) := fun z hz =>
      (hD.contDiffAt (hopenΩ.mem_nhds (hmapsto z hz))).differentiableAt (by norm_num)
    have hφd : ∀ z ∈ ball (0 : ℂ) 1, HasFDerivAt φ
        (c⁻¹ • -((fderiv ℝ D (z, 0)).comp
          (ContinuousLinearMap.inl ℝ ℂ (V 1 × (ℂ →L[ℝ] V 1))))) z := by
      intro z hz
      exact (((hDdiff z hz).hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0 : V 1 × (ℂ →L[ℝ] V 1)))).neg).const_smul c⁻¹
    have hφcont : ContDiffOn ℝ 1 φ (ball 0 1) := by
      have : ContDiffOn ℝ 1 (fun z : ℂ => (z, (0 : V 1 × (ℂ →L[ℝ] V 1)))) (ball 0 1) :=
        (contDiffOn_id.prodMk contDiffOn_const)
      exact ((hD.of_le (by norm_num)).comp this (fun z hz => hmapsto z hz)).neg.const_smul c⁻¹
    have hφb : ∀ z ∈ ball (0 : ℂ) 1, ‖φ z‖ ≤ 1 ∧ ‖fderiv ℝ φ z‖ ≤ 1 := by
      intro z hz
      have hb0 := (hb.2 (z, 0) (hmapsto z hz)).2 0 (by norm_num)
      have hb1 := (hb.2 (z, 0) (hmapsto z hz)).2 1 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at hb0
      rw [norm_iteratedFDeriv_one] at hb1
      have hcinv : 0 < c⁻¹ := inv_pos.2 hcpos
      constructor
      · rw [hφ]; simp only
        rw [norm_smul, norm_neg, Real.norm_of_nonneg hcinv.le]
        calc c⁻¹ * ‖D (z, 0)‖ ≤ c⁻¹ * c := by gcongr; exact hb0.trans hMc
          _ = 1 := inv_mul_cancel₀ hcpos.ne'
      · rw [(hφd z hz).fderiv, norm_smul, norm_neg, Real.norm_of_nonneg hcinv.le]
        calc c⁻¹ * ‖(fderiv ℝ D (z, 0)).comp
              (ContinuousLinearMap.inl ℝ ℂ (V 1 × (ℂ →L[ℝ] V 1)))‖
            ≤ c⁻¹ * (‖fderiv ℝ D (z, 0)‖ * 1) := by
              gcongr
              exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_inl_le_one ℝ ℂ (V 1 × (ℂ →L[ℝ] V 1))) (norm_nonneg _))
          _ ≤ c⁻¹ * c := by rw [mul_one]; gcongr; exact hb1.trans hMc
          _ = 1 := inv_mul_cancel₀ hcpos.ne'
    have hcongr : Set.EqOn (-g₀) (c • φ) (ball 0 1) := by
      intro z hz
      simp only [Pi.neg_apply, Pi.smul_apply, hφ, smul_smul, mul_inv_cancel₀ hcpos.ne', one_smul,
        hg₀D z hz]
    rw [DbarRegularity.sobolevNorm_congr_of_eqOn 1 p _ isOpen_ball _ _ hcongr,
      DbarRegularity.sobolevNorm_const_smul 1 p _ isOpen_ball c φ (by exact_mod_cast hφcont),
      Real.enorm_eq_ofReal hcpos.le]
    calc ENNReal.ofReal c * DbarRegularity.sobolevNorm 1 p (ball 0 1) φ
        ≤ ENNReal.ofReal c * C1 := by gcongr; exact hC1 φ hφb
      _ = ↑(C1 * Real.toNNReal (|M| + 1)) * ENNReal.ofReal ε := by
        rw [hc, ENNReal.ofReal_mul (by positivity)]
        change _ = (C1 : ℝ≥0∞) * ENNReal.ofReal (|M| + 1) * ENNReal.ofReal ε
        ring
  · ---------------- part 2
    intro ξ η hξ hη hξr hηr hlin
    set sξ := DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ with hsξ
    set sη := DbarRegularity.sobolevNorm 2 p (ball 0 1) η with hsη
    obtain ⟨hξ0, hξ1, hξD⟩ := hCJ ξ (hξ.of_le ENat.LEInfty.out)
    obtain ⟨hη0, hη1, hηD⟩ := hCJ η (hη.of_le ENat.LEInfty.out)
    have hdiffξ : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ ξ z := fun z hz =>
      (hξ.differentiableOn (by simp) z (hballsub z hz)).differentiableAt
        (closedBall_mem_nhds_of_mem hz)
    have hdiffη : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ η z := fun z hz =>
      (hη.differentiableOn (by simp) z (hballsub z hz)).differentiableAt
        (closedBall_mem_nhds_of_mem hz)
    -- pointwise bounds by `CJ r₁`
    have hsupξ : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ ≤ (CJ * r₁ : ℝ≥0) := fun z hz =>
      res_le_of_ofReal_le _ _ ((hξ0 z hz).trans (by push_cast; gcongr))
    have hsupη : ∀ z ∈ closedBall (0 : ℂ) 1, ‖η z‖ ≤ (CJ * r₁ : ℝ≥0) := fun z hz =>
      res_le_of_ofReal_le _ _ ((hη0 z hz).trans (by push_cast; gcongr))
    have hsum : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z + η z‖ < ρ' := by
      intro z hz
      calc ‖ξ z + η z‖ ≤ ‖ξ z‖ + ‖η z‖ := norm_add_le _ _
        _ ≤ (CJ * r₁ : ℝ≥0) + (CJ * r₁ : ℝ≥0) := add_le_add (hsupξ z hz) (hsupη z hz)
        _ = ((2 * CJ * r₁ : ℝ≥0) : ℝ) := by push_cast; ring
        _ < ρ' := hrad
    obtain ⟨g₁, hg₁, hg₁eq⟩ := JHolomorphic.exists_contDiffOn_eq_dbarJ_chart (Jtilde H J)
      {y | y ≠ 0} isOpen_ne (hJt J hJ) r Φ hΦ (fun w => ξ w + η w) (hξ.add hη)
      (fun z hz => mem_ball_zero_iff.2 ((hsum z hz).trans_le hρ'r))
      (fun z hz => hne z hz _ (hsum z hz))
    refine ⟨-g₁, hg₁.neg, fun z hz => by simp [hg₁eq z hz], ?_⟩
    -- the jets
    set a : ℂ → V 1 × (ℂ →L[ℝ] V 1) := fun z => (ξ z, fderiv ℝ ξ z) with ha
    set b : ℂ → V 1 × (ℂ →L[ℝ] V 1) := fun z => (η z, fderiv ℝ η z) with hb'
    have hξo : ContDiffOn ℝ ∞ ξ (ball 0 1) := hξ.mono ball_subset_closedBall
    have hηo : ContDiffOn ℝ ∞ η (ball 0 1) := hη.mono ball_subset_closedBall
    have ha1 : ContDiffOn ℝ 1 a (ball 0 1) :=
      (hξo.of_le (by norm_num)).prodMk (hξo.fderiv_of_isOpen isOpen_ball (m := 1) (ENat.LEInfty.out (m := 2)))
    have hb1 : ContDiffOn ℝ 1 b (ball 0 1) :=
      (hηo.of_le (by norm_num)).prodMk (hηo.fderiv_of_isOpen isOpen_ball (m := 1) (ENat.LEInfty.out (m := 2)))
    have haα : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖a z‖ ≤ CJ * sξ := fun z hz =>
      res_ofReal_prod_le _ _ _ (hξ0 z (hballsub z hz)) (hξ1 z hz)
    have hbβ : ∀ z ∈ ball (0 : ℂ) 1, ENNReal.ofReal ‖b z‖ ≤ CJ * sη := fun z hz =>
      res_ofReal_prod_le _ _ _ (hη0 z (hballsub z hz)) (hη1 z hz)
    have hαβ : (CJ : ℝ≥0∞) * sξ + CJ * sη < ENNReal.ofReal ρ' := by
      calc (CJ : ℝ≥0∞) * sξ + CJ * sη ≤ CJ * r₁ + CJ * r₁ := by gcongr
        _ = ((2 * CJ * r₁ : ℝ≥0) : ℝ≥0∞) := by push_cast; ring
        _ < ENNReal.ofReal ρ' := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact (ENNReal.ofReal_lt_ofReal_iff hρ').2 hrad
    have hR := hCB (f J) (f J₀) (M * ε) hb.1 (hf₀.of_le (by norm_num))
      (fun x hx => (hb.2 x hx).1) (fun x hx => (hb.2 x hx).2) a b (CJ * sξ) (CJ * sη) ha1 hb1 haα hbβ
      hαβ
    have hsmall : ∀ z ∈ closedBall (0 : ℂ) 1, ‖ξ z‖ < r := by
      intro z hz
      have h2 : ((CJ * r₁ : ℝ≥0) : ℝ) ≤ ((2 * CJ * r₁ : ℝ≥0) : ℝ) := by
        push_cast; nlinarith [CJ.2, r₁.2, mul_nonneg CJ.2 r₁.2]
      exact ((hsupξ z hz).trans h2 |>.trans_lt hrad).trans_le hρ'r
    have hJ₀diff : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℝ (Jtilde H J₀) (u₀ z) := fun z hz =>
      ((hJt J₀ hJ₀).contDiffAt (isOpen_ne.mem_nhds (hu₀ne z (hballsub z hz)))).differentiableAt
        (by simp)
    have hEq : Set.EqOn (fun z => f J (z, a z + b z) - f J (z, a z) -
        fderiv ℝ (fun x => f J₀ (z, x)) 0 (b z)) g₁ (ball 0 1) := by
      intro z hz
      have hlz := hlin z hz
      rw [JHolomorphic.deriv_dbarJ_eq_fderiv_chart (Jtilde H J₀) u₀ r hr Φ hΦ hΦ0 (f J₀)
        (fun _ => rfl) z hz (hJ₀diff z hz) η (hdiffη z hz),
        res_chain r Φ hΦ (Jtilde H J) ξ z hz (hdiffξ z hz)
          (mem_ball_zero_iff.2 (hsmall z (hballsub z hz)))] at hlz
      have hsumr : ξ z + η z ∈ ball (0 : V 1) r :=
        mem_ball_zero_iff.2 ((hsum z (hballsub z hz)).trans_le hρ'r)
      have hdsum : fderiv ℝ (fun w => ξ w + η w) z = fderiv ℝ ξ z + fderiv ℝ η z :=
        ((hdiffξ z hz).hasFDerivAt.add (hdiffη z hz).hasFDerivAt).fderiv
      rw [hg₁eq z hz, res_chain r Φ hΦ (Jtilde H J) (fun w => ξ w + η w) z hz
        ((hdiffξ z hz).add (hdiffη z hz)) hsumr, hdsum]
      have hfa : f J (z, a z) = fderiv ℝ Φ (z, ξ z) (1, fderiv ℝ ξ z 1) +
          Jtilde H J (Φ (z, ξ z)) (fderiv ℝ Φ (z, ξ z) (Complex.I, fderiv ℝ ξ z Complex.I)) := rfl
      have hfab : f J (z, a z + b z) = fderiv ℝ Φ (z, ξ z + η z)
            (1, (fderiv ℝ ξ z + fderiv ℝ η z) 1) +
          Jtilde H J (Φ (z, ξ z + η z)) (fderiv ℝ Φ (z, ξ z + η z)
            (Complex.I, (fderiv ℝ ξ z + fderiv ℝ η z) Complex.I)) := rfl
      have hlz' : fderiv ℝ (fun x => f J₀ (z, x)) 0 (b z) = -f J (z, a z) := by
        rw [hfa]; exact eq_neg_of_add_eq_zero_left hlz
      simp only
      rw [hlz', hfab]
      abel
    have hg₁o : ContDiffOn ℝ 1 g₁ (ball 0 1) :=
      (hg₁.mono ball_subset_closedBall).of_le (by exact_mod_cast le_top)
    have hnorm : DbarRegularity.sobolevNorm 1 p (ball 0 1) (-g₁) =
        DbarRegularity.sobolevNorm 1 p (ball 0 1) (fun z => f J (z, a z + b z) - f J (z, a z) -
          fderiv ℝ (fun x => f J₀ (z, x)) 0 (b z)) := by
      rw [DbarRegularity.sobolevNorm_congr_of_eqOn 1 p _ isOpen_ball _ _ hEq,
        show -g₁ = (-1 : ℝ) • g₁ by simp,
        DbarRegularity.sobolevNorm_const_smul 1 p _ isOpen_ball (-1) g₁ (by exact_mod_cast hg₁o)]
      simp
    have hE : ENNReal.ofReal (M * ε) ≤ (mM : ℝ≥0∞) * ENNReal.ofReal ε := by
      calc ENNReal.ofReal (M * ε) ≤ ENNReal.ofReal (|M| * ε) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self M) hε.le)
        _ = (mM : ℝ≥0∞) * ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_mul (abs_nonneg M)]; rfl
    rw [hnorm]
    calc _ ≤ _ := hR
      _ ≤ CB * (ENNReal.ofReal (M * ε) + CJ * sξ + CJ * sη) * (CJ * sη + CJ * sη) +
            CB * (CJ * sη) * (CJ * sξ) := by gcongr
      _ ≤ (CB * (mM + CJ) * (2 * CJ) + CB * CJ * CJ) * (ENNReal.ofReal ε + sξ + sη) * sη :=
          res_arith _ _ _ _ _ _ _ hE
      _ = _ := by push_cast; ring

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (r : ℝ) (hr : 0 < r) (Φ : ℂ × V 1 → V 1)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (p : ℝ≥0∞) (hp : 2 < p) (hp' : p < ⊤) :
    ∃ (k : ℕ) (r₁ C K : ℝ≥0), 0 < r₁ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ J : V 1 → V 1 →L[ℝ] V 1, IsCompatibleXiStructure H J → IsXiClose H k ε J J₀ →
        (∃ g : ℂ → V 1, ContDiffOn ℝ ∞ g (closedBall 0 1) ∧
          (∀ z ∈ ball (0 : ℂ) 1,
            g z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, 0)) z = 0) ∧
          DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤ C * ENNReal.ofReal ε) ∧
        ∀ ξ η : ℂ → V 1, ContDiffOn ℝ ∞ ξ (closedBall 0 1) → ContDiffOn ℝ ∞ η (closedBall 0 1) →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ ≤ r₁ →
          DbarRegularity.sobolevNorm 2 p (ball 0 1) η ≤ r₁ →
          (∀ z ∈ ball (0 : ℂ) 1,
            deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 +
              JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w)) z = 0) →
          ∃ g' : ℂ → V 1, ContDiffOn ℝ ∞ g' (closedBall 0 1) ∧
            (∀ z ∈ ball (0 : ℂ) 1,
              g' z + JHolomorphic.dbarJ (Jtilde H J) (fun w => Φ (w, ξ w + η w)) z = 0) ∧
            DbarRegularity.sobolevNorm 1 p (ball 0 1) g' ≤
              K * (ENNReal.ofReal ε + DbarRegularity.sobolevNorm 2 p (ball 0 1) ξ +
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η) *
                DbarRegularity.sobolevNorm 2 p (ball 0 1) η :=
  exists_dbarJ_chart_residual_estimates_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ r hr Φ hΦ hΦ0 p hp hp'
