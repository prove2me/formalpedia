-- Prove2me | solution 1 for FiniteEnergyPlane.eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:17:47.369749+00:00
-- url     : https://prove2.me/submissions/8034e8b9-50b8-40e0-84ae-3af0a0c10fc7

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Mathlib
import Definitions.hex_7d.hex_77.Def_DbarRegularity_Setting
import Theorems.hex_86.hex_a6.Thm_DbarRegularity_sobolevNorm_congr_of_eqOn
import Theorems.hex_9c.hex_bc.Thm_DbarRegularity_sobolevNorm_const_smul
import Theorems.hex_67.hex_c8.Thm_DbarRegularity_sobolevNorm_zero
import Theorems.hex_88.hex_c1.Thm_DbarRegularity_sobolevNorm_lt_top
import Theorems.hex_5c.hex_c7.Thm_DbarRegularity_eqOn_zero_of_sobolevNorm_eq_zero
import Theorems.hex_84.hex_83.Thm_JHolomorphic_deriv_dbarJ_add_smul_linear
import Theorems.hex_9b.hex_82.Thm_JHolomorphic_exists_contDiffOn_eq_deriv_dbarJ_add_smul
import Theorems.hex_f2.hex_1e.Thm_FiniteEnergyPlane_exists_norm_le_sobolevNorm_closedBall
import Theorems.hex_19.hex_63.Thm_FiniteEnergyPlane_exists_subseq_tendsto_linearization_kernel
import Theorems.hex_0b.hex_98.Thm_FiniteEnergyPlane_exists_boundary_chart_inverse_of_isEmbeddedHoloDisk
import Theorems.hex_f4.hex_3d.Thm_FiniteEnergyPlane_sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero
import Theorems.hex_5a.hex_f1.Thm_FiniteEnergyPlane_sobolevNorm_two_le_of_dbarJ_chart_eq_zero
import Theorems.hex_d6.hex_41.Thm_FiniteEnergyPlane_isEmbeddedHoloDisk_rescale
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem k2_sobolevNorm_one_le_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞)
    (U : Set ℂ) (f : ℂ → E) :
    DbarRegularity.sobolevNorm 1 p U f ≤ DbarRegularity.sobolevNorm 2 p U f := by
  unfold DbarRegularity.sobolevNorm
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by norm_num))

/-- Sup bound on the closed disk from the `W^{2,p}` norm, in real form. -/
theorem k2_sup_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (p : ℝ≥0∞) (CM : ℝ)
    (hCM0 : 0 ≤ CM)
    (hCM : ∀ g : ℂ → E, ContDiffOn ℝ 2 g (closedBall 0 1) →
      ∀ z ∈ closedBall (0 : ℂ) 1,
        ENNReal.ofReal ‖g z‖ ≤ ENNReal.ofReal CM * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ∧
        ENNReal.ofReal ‖fderivWithin ℝ g (closedBall 0 1) z‖ ≤
          ENNReal.ofReal CM * DbarRegularity.sobolevNorm 2 p (ball 0 1) g)
    (g : ℂ → E) (hg : ContDiffOn ℝ 2 g (closedBall 0 1))
    (ht : DbarRegularity.sobolevNorm 2 p (ball 0 1) g ≠ ⊤) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
    ‖g z‖ ≤ CM * (DbarRegularity.sobolevNorm 2 p (ball 0 1) g).toReal := by
  have h1 := (hCM g hg z hz).1
  have h2 : ENNReal.ofReal CM * DbarRegularity.sobolevNorm 1 p (ball 0 1) g ≤
      ENNReal.ofReal CM * DbarRegularity.sobolevNorm 2 p (ball 0 1) g := by
    gcongr; exact k2_sobolevNorm_one_le_two p _ g
  have hr : ENNReal.ofReal CM * DbarRegularity.sobolevNorm 2 p (ball 0 1) g ≠ ⊤ := by
    finiteness
  have h3 := (ENNReal.ofReal_le_iff_le_toReal hr).1 (h1.trans h2)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM0] at h3
  exact h3

theorem k2_ofReal_inv_mul (N : ℝ≥0∞) (h0 : N ≠ 0) (ht : N ≠ ⊤) :
    ENNReal.ofReal (N.toReal)⁻¹ * N = 1 := by
  rw [ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h0 ht), ENNReal.ofReal_toReal ht,
    ENNReal.inv_mul_cancel h0 ht]

theorem k2_range_rescale (e : ℂ → V 1) (he : Differentiable ℝ e) (s : ℝ) (hs : s ≠ 0) (c : ℂ) :
    Set.range (fderiv ℝ (fun z => e ((s : ℂ) * z)) (c / s)) = Set.range (fderiv ℝ e c) := by
  have hfun : (fun z => e ((s : ℂ) * z)) = fun z => e (s • z) := by
    funext z; rw [Complex.real_smul]
  have hcs : s • (c / (s : ℂ)) = c := by
    have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
    rw [Complex.real_smul]; field_simp
  have hd : HasFDerivAt (fun z : ℂ => e (s • z))
      ((fderiv ℝ e c).comp (s • ContinuousLinearMap.id ℝ ℂ)) (c / s) := by
    have h1 : HasFDerivAt (fun z : ℂ => s • z) (s • ContinuousLinearMap.id ℝ ℂ) (c / s) :=
      (hasFDerivAt_id _).const_smul s
    have h2 : HasFDerivAt e (fderiv ℝ e c) (s • (c / (s : ℂ))) := by
      rw [hcs]; exact (he c).hasFDerivAt
    exact h2.comp _ h1
  rw [hfun, hd.fderiv]
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨s • x, rfl⟩
  · rintro ⟨x, rfl⟩
    refine ⟨s⁻¹ • x, ?_⟩
    show fderiv ℝ e c (s • (s⁻¹ • x)) = fderiv ℝ e c x
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- A section whose chart image is a holomorphic disk is holomorphic in the chart. -/
theorem k2_hol (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (z₀ : ℂ) (w : ℂ → V 1)
    (hw : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) w) (Φ : ℂ × V 1 → V 1) (ξ : ℂ → V 1)
    (hweq : ∀ z ∈ closedBall (0 : ℂ) 1, w z = Φ (z, ξ z)) :
    ∀ z ∈ ball (0 : ℂ) 1, JHolomorphic.dbarJ (Jtilde H J) (fun v => Φ (v, ξ v)) z = 0 := by
  intro z hz
  have heq : (fun v => Φ (v, ξ v)) =ᶠ[𝓝 z] w := by
    filter_upwards [closedBall_mem_nhds_of_mem hz] with v hv
    exact (hweq v hv).symm
  have hhol : JHolomorphic.dbarJ (Jtilde H J) w z = 0 := (hw.1.2.2.2.1 z ⟨hz, by simp⟩).2
  rw [← hhol]
  simp only [JHolomorphic.dbarJ, heq.fderiv_eq, heq.eq_of_nhds]

theorem k2_smooth (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (z₀ : ℂ) (A : Set ℂ)
    (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ A w) :
    ContDiffOn ℝ ∞ w (closedBall 0 1) := by
  have h := hw.1.2.1
  simpa using h

theorem k2_bdry (H : V 1 → ℝ) (J : V 1 → V 1 →L[ℝ] V 1) (e : ℂ → V 1) (z₀ : ℂ)
    (w : ℂ → V 1) (hw : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) w) :
    ∀ t, w (ccwLoop 1 t) ∈ e '' ball 0 1 := by
  obtain ⟨c, hc⟩ := hw.1.2.2.2.2.2
  intro t
  exact ⟨c t, (hc.1 t).1, (hc.1 t).2.symm⟩

theorem k2_fderiv_le (ξ : ℂ → V 1) (b : ℝ)
    (h : ∀ z ∈ closedBall (0 : ℂ) 1, ‖fderivWithin ℝ ξ (closedBall 0 1) z‖ ≤ b) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ ξ z‖ ≤ b := by
  intro z hz
  rw [← fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)]
  exact h z (ball_subset_closedBall hz)

theorem k2_tendsto (C a : ℝ) :
    Tendsto (fun n : ℕ => C * (a * (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul a).const_mul C
  simpa using this

/-- The unit-disk form of the statement. -/
theorem k2_unit (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 1) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u c₀) {n : ℕ} (C : ℝ)
    (ℓ : Fin n → (ℂ → V 1) →ₗ[ℝ] ℝ)
    (hℓ : ∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hsep : ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      (∀ i, ℓ i κ = 0) → ∀ z ∈ closedBall (0 : ℂ) 1, κ z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 1) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 1) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  set p : ℝ≥0∞ := 3 with hpdef
  have hp : 2 < p := by rw [hpdef]; norm_num
  have hp' : p < ⊤ := by rw [hpdef]; simp
  obtain ⟨r, K, δ₀, Φ, hr, hK, hδ₀, hKδ₀, hΦ, hΦ0, hΦlip, hinv⟩ :=
    exists_boundary_chart_inverse_of_isEmbeddedHoloDisk H hH e ρ he z₀ hz₀ J hJ u hu c₀ hc₀
  obtain ⟨ρA, KA, hρA, hA⟩ := sobolevNorm_two_le_of_dbarJ_chart_eq_zero H hH e ρ he z₀ hz₀ J hJ u
    hu c₀ hc₀ r hr Φ hΦ hΦ0 p hp hp'
  obtain ⟨ρD, KD, hρD, hD⟩ := sobolevNorm_one_linearization_sub_le_of_dbarJ_chart_eq_zero H hH e ρ
    he z₀ hz₀ J hJ u hu c₀ hc₀ r hr Φ hΦ hΦ0 p hp hp'
  obtain ⟨CM, hCM0, hCM⟩ := exists_norm_le_sobolevNorm_closedBall (E := V 1) p hp hp'
  have hJt : ContDiffOn ℝ ∞ (Jtilde H J) {y | y ≠ 0} := (jtilde_isAlmostComplexOn H hH J hJ).1.2.1
  have hune : ∀ z ∈ closedBall (0 : ℂ) 1, u z ∈ {y : V 1 | y ≠ 0} := fun z hz =>
    hu.1.2.2.1 z ⟨hz, by simp⟩
  have huC : ContDiffOn ℝ ∞ u (closedBall 0 1) := k2_smooth H J e z₀ _ u hu
  -- the radius scale
  set δb : ℝ := min δ₀ (min ρA ρD / (K + 1)) with hδb
  have hδb0 : 0 < δb := lt_min hδ₀ (div_pos (lt_min hρA hρD) (by linarith))
  have hKδb : K * δb ≤ min ρA ρD := by
    have h1 : δb ≤ min ρA ρD / (K + 1) := min_le_right _ _
    have h2 : K * δb ≤ K * (min ρA ρD / (K + 1)) := mul_le_mul_of_nonneg_left h1 hK
    have h3 : K * (min ρA ρD / (K + 1)) ≤ min ρA ρD := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith [lt_min hρA hρD]
    linarith
  set δn : ℕ → ℝ := fun m => δb * (1 / ((m : ℝ) + 1)) with hδn
  have hδnpos : ∀ m, 0 < δn m := fun m => mul_pos hδb0 (by positivity)
  have hδnle : ∀ m, δn m ≤ δb := fun m => by
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    calc δn m ≤ δb * 1 := mul_le_mul_of_nonneg_left this hδb0.le
      _ = δb := mul_one _
  have hδn0 : ∀ m, δn m ≤ δ₀ := fun m => (hδnle m).trans (min_le_left _ _)
  have hKδn : ∀ m, K * δn m ≤ min ρA ρD := fun m =>
    (mul_le_mul_of_nonneg_left (hδnle m) hK).trans hKδb
  have hKδnr : ∀ m, K * δn m < r := fun m =>
    (mul_le_mul_of_nonneg_left (hδn0 m) hK).trans_lt hKδ₀
  by_contra hcon
  push_neg at hcon
  choose w w' hw hw' hcw hcw' hℓw hne using fun m => hcon (δn m) (hδnpos m)
  -- chart sections
  choose ξ hξs hξb hξeq using fun m =>
    hinv (δn m) (hδnpos m).le (hδn0 m) (w m) (k2_smooth H J e z₀ _ _ (hw m))
      (k2_bdry H J e z₀ _ (hw m)) (hcw m)
  choose ξ' hξs' hξb' hξeq' using fun m =>
    hinv (δn m) (hδnpos m).le (hδn0 m) (w' m) (k2_smooth H J e z₀ _ _ (hw' m))
      (k2_bdry H J e z₀ _ (hw' m)) (hcw' m)
  set s : ℕ → ℝ := fun m => K * δn m with hs
  have hsA : ∀ m, s m ≤ ρA := fun m => (hKδn m).trans (min_le_left _ _)
  have hsD : ∀ m, s m ≤ ρD := fun m => (hKδn m).trans (min_le_right _ _)
  have hs0 : ∀ m, 0 ≤ s m := fun m => mul_nonneg hK (hδnpos m).le
  have hhol : ∀ m, ∀ z ∈ ball (0 : ℂ) 1,
      JHolomorphic.dbarJ (Jtilde H J) (fun v => Φ (v, ξ m v)) z = 0 := fun m =>
    k2_hol H J e z₀ (w m) (hw m) Φ (ξ m) fun z hz => (hξeq m z hz).1
  have hhol' : ∀ m, ∀ z ∈ ball (0 : ℂ) 1,
      JHolomorphic.dbarJ (Jtilde H J) (fun v => Φ (v, ξ' m v)) z = 0 := fun m =>
    k2_hol H J e z₀ (w' m) (hw' m) Φ (ξ' m) fun z hz => (hξeq' m z hz).1
  have hd : ∀ m, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (ξ m) z‖ ≤ s m := fun m =>
    k2_fderiv_le (ξ m) (s m) fun z hz => (hξeq m z hz).2.2
  have hd' : ∀ m, ∀ z ∈ ball (0 : ℂ) 1, ‖fderiv ℝ (ξ' m) z‖ ≤ s m := fun m =>
    k2_fderiv_le (ξ' m) (s m) fun z hz => (hξeq' m z hz).2.2
  -- W^{2,p} bounds
  have hAξ : ∀ m, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ m) ≤ KA * ENNReal.ofReal (s m) :=
    fun m => hA (ξ m) (hξs m) (hξb m) (s m) (hsA m) (fun z hz => (hξeq m z hz).2.1) (hd m) (hhol m)
  have hDη : ∀ m, DbarRegularity.sobolevNorm 1 p (ball 0 1)
      (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • (ξ' m - ξ m)) z) 0) ≤
        KD * (ENNReal.ofReal (s m) + KA * ENNReal.ofReal (s m)) *
          DbarRegularity.sobolevNorm 2 p (ball 0 1) (ξ' m - ξ m) := by
    intro m
    refine (hD (ξ m) (ξ' m) (hξs m) (hξs' m) (s m) (hsD m)
      (fun z hz => ⟨(hξeq m z hz).2.1, (hξeq' m z hz).2.1⟩)
      (fun z hz => ⟨hd m z hz, hd' m z hz⟩) (hhol m) (hhol' m)).trans ?_
    gcongr
    exact hAξ m
  -- the differences
  set η : ℕ → ℂ → V 1 := fun m => ξ' m - ξ m with hη
  have hηs : ∀ m, ContDiffOn ℝ ∞ (η m) (closedBall 0 1) := fun m => (hξs' m).sub (hξs m)
  set N : ℕ → ℝ≥0∞ := fun m => DbarRegularity.sobolevNorm 2 p (ball 0 1) (η m) with hN
  have hNt : ∀ m, N m ≠ ⊤ := fun m =>
    (DbarRegularity.sobolevNorm_lt_top 2 p 0 1 one_pos (η m) ((hηs m).of_le ENat.LEInfty.out)).ne
  have hN0 : ∀ m, N m ≠ 0 := by
    intro m h0
    have hz := DbarRegularity.eqOn_zero_of_sobolevNorm_eq_zero 2 p (by simp [hpdef]) _ isOpen_ball
      (η m) ((hηs m).continuousOn.mono ball_subset_closedBall) h0
    have hcl : Set.EqOn (η m) 0 (closedBall 0 1) :=
      Set.EqOn.of_subset_closure hz (hηs m).continuousOn continuousOn_const ball_subset_closedBall
        (by rw [closure_ball _ one_ne_zero])
    obtain ⟨z, hzD, hwz⟩ := hne m
    apply hwz
    have hxz : ξ' m z = ξ m z := by
      have := hcl hzD
      simpa [hη, sub_eq_zero] using this
    rw [(hξeq m z hzD).1, (hξeq' m z hzD).1, hxz]
  -- normalization
  set c : ℕ → ℝ := fun m => ((N m).toReal)⁻¹ with hc
  have hc0 : ∀ m, 0 ≤ c m := fun m => inv_nonneg.2 ENNReal.toReal_nonneg
  have hcN : ∀ m, c m * (N m).toReal = 1 := fun m =>
    inv_mul_cancel₀ (ENNReal.toReal_pos (hN0 m) (hNt m)).ne'
  set ηh : ℕ → ℂ → V 1 := fun m => c m • η m with hηh
  have hηhs : ∀ m, ContDiffOn ℝ ∞ (ηh m) (closedBall 0 1) := fun m => (hηs m).const_smul (c m)
  have hηhN : ∀ m, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ηh m) = 1 := by
    intro m
    rw [hηh]
    simp only
    rw [DbarRegularity.sobolevNorm_const_smul 2 p _ isOpen_ball (c m) (η m)
      (((hηs m).mono ball_subset_closedBall).of_le ENat.LEInfty.out),
      Real.enorm_eq_ofReal (hc0 m)]
    exact k2_ofReal_inv_mul (N m) (hN0 m) (hNt m)
  have hηhb : ∀ m t, ηh m (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t)) := by
    intro m t
    obtain ⟨a, ha⟩ := hξb' m t
    obtain ⟨b, hb⟩ := hξb m t
    refine ⟨c m • (a - b), ?_⟩
    simp only [hηh, hη, Pi.smul_apply, Pi.sub_apply, map_smul, map_sub, ha, hb]
  -- smooth right-hand sides
  choose g₀ hg₀s hg₀eq using fun m =>
    JHolomorphic.exists_contDiffOn_eq_deriv_dbarJ_add_smul (Jtilde H J) {y | y ≠ 0} isOpen_ne hJt
      u (η m) huC hune (hηs m)
  set g : ℕ → ℂ → V 1 := fun m => c m • g₀ m with hg
  have hgs : ∀ m, ContDiffOn ℝ ∞ (g m) (closedBall 0 1) := fun m => (hg₀s m).const_smul (c m)
  have hballsub : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
    ball_subset_closedBall hz
  have hL : ∀ m, ∀ z ∈ ball (0 : ℂ) 1,
      deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • ηh m) z) 0 = g m z := by
    intro m z hz
    have hn : closedBall (0 : ℂ) 1 ∈ 𝓝 z := closedBall_mem_nhds_of_mem hz
    have hud : DifferentiableAt ℝ u z :=
      (huC.differentiableOn (by simp) z (hballsub z hz)).differentiableAt hn
    have hηd : DifferentiableAt ℝ (η m) z :=
      ((hηs m).differentiableOn (by simp) z (hballsub z hz)).differentiableAt hn
    have hJd : DifferentiableAt ℝ (Jtilde H J) (u z) :=
      (hJt.contDiffAt (isOpen_ne.mem_nhds (hune z (hballsub z hz)))).differentiableAt (by simp)
    have hlin := JHolomorphic.deriv_dbarJ_add_smul_linear (Jtilde H J) u (η m) (η m) z (c m) 0
      hud hηd hηd hJd
    simp only [zero_smul, add_zero] at hlin
    rw [hηh]
    simp only
    rw [hlin, hg]
    simp only [Pi.smul_apply, hg₀eq m z hz]
  have hgN : ∀ m, DbarRegularity.sobolevNorm 1 p (ball 0 1) (g m) ≤
      KD * (1 + KA) * ENNReal.ofReal (s m) := by
    intro m
    rw [hg]
    simp only
    rw [DbarRegularity.sobolevNorm_const_smul 1 p _ isOpen_ball (c m) (g₀ m)
      (((hg₀s m).mono ball_subset_closedBall).of_le (by exact_mod_cast le_top)),
      Real.enorm_eq_ofReal (hc0 m),
      DbarRegularity.sobolevNorm_congr_of_eqOn 1 p _ isOpen_ball (g₀ m) _ (hg₀eq m)]
    calc ENNReal.ofReal (c m) * DbarRegularity.sobolevNorm 1 p (ball 0 1)
          (fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • η m) z) 0)
        ≤ ENNReal.ofReal (c m) * (KD * (ENNReal.ofReal (s m) + KA * ENNReal.ofReal (s m)) *
            N m) := by gcongr; exact hDη m
      _ = KD * (1 + KA) * ENNReal.ofReal (s m) * (ENNReal.ofReal (c m) * N m) := by ring
      _ = KD * (1 + KA) * ENNReal.ofReal (s m) := by
          rw [k2_ofReal_inv_mul (N m) (hN0 m) (hNt m), mul_one]
  have hs_t : Tendsto s atTop (𝓝 0) := by
    have := k2_tendsto K δb
    simpa [hs, hδn] using this
  have hg0 : Tendsto (fun m => DbarRegularity.sobolevNorm 1 p (ball 0 1) (g m)) atTop (𝓝 0) := by
    have hup : Tendsto (fun m => (KD * (1 + KA) : ℝ≥0∞) * ENNReal.ofReal (s m)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m => ENNReal.ofReal (s m)) atTop (𝓝 0) := by
        have := ENNReal.tendsto_ofReal hs_t
        simpa using this
      have := ENNReal.Tendsto.const_mul h1
        (Or.inr (show ((KD : ℝ≥0∞) * (1 + KA)) ≠ ⊤ by finiteness))
      rwa [mul_zero] at this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun _ => bot_le)
      hgN
  obtain ⟨φ, hφ, κ, hκs, hκb, hκL, hlim⟩ :=
    exists_subseq_tendsto_linearization_kernel H hH e ρ he z₀ hz₀ J hJ u hu c₀ hc₀ p hp hp'
      ηh g 1 hηhs hηhb (fun m => (hηhN m).le) hgs hL hg0
  -- the functionals vanish on the limit
  have hηhsup : ∀ m, ∀ z ∈ closedBall (0 : ℂ) 1, ‖η m z‖ ≤ CM * (N m).toReal := fun m z hz =>
    k2_sup_le p CM hCM0 hCM (η m) ((hηs m).of_le ENat.LEInfty.out) (hNt m) z hz
  have hℓηh : ∀ i m, |ℓ i (ηh m)| ≤ C * (K * (2 * s m) * CM) := by
    intro i m
    have hdiff : ℓ i (η m) = ℓ i (η m - (w' m - w m)) := by
      rw [map_sub (ℓ i) (η m) (w' m - w m), map_sub (ℓ i) (w' m) (w m), hℓw m i, sub_self,
        sub_zero]
    have hbound : ∀ z ∈ closedBall (0 : ℂ) 1, ‖(η m - (w' m - w m)) z‖ ≤
        K * (2 * s m) * (CM * (N m).toReal) := by
      intro z hz
      have hξr : ξ m z ∈ ball (0 : V 1) r :=
        mem_ball_zero_iff.2 (((hξeq m z hz).2.1).trans_lt (hKδnr m))
      have hξr' : ξ' m z ∈ ball (0 : V 1) r :=
        mem_ball_zero_iff.2 (((hξeq' m z hz).2.1).trans_lt (hKδnr m))
      have hlip := hΦlip z hz (ξ m z) hξr (ξ' m z) hξr'
      have heq : (η m - (w' m - w m)) z =
          -(Φ (z, ξ' m z) - Φ (z, ξ m z) - (ξ' m z - ξ m z)) := by
        simp only [hη, Pi.sub_apply, (hξeq m z hz).1, (hξeq' m z hz).1]
        abel
      rw [heq, norm_neg]
      refine hlip.trans ?_
      have h1 : ‖ξ m z‖ + ‖ξ' m z‖ ≤ 2 * s m := by
        have := add_le_add (hξeq m z hz).2.1 (hξeq' m z hz).2.1
        linarith
      have h2 : ‖ξ' m z - ξ m z‖ ≤ CM * (N m).toReal := hηhsup m z hz
      have h3 : 0 ≤ ‖ξ m z‖ + ‖ξ' m z‖ := by positivity
      calc K * (‖ξ m z‖ + ‖ξ' m z‖) * ‖ξ' m z - ξ m z‖
          ≤ K * (2 * s m) * ‖ξ' m z - ξ m z‖ := by gcongr
        _ ≤ K * (2 * s m) * (CM * (N m).toReal) := by
            gcongr
    have hle := hℓ i _ _ hbound
    rw [← hdiff] at hle
    have hηh_eq : ℓ i (ηh m) = c m * ℓ i (η m) := by
      simp only [hηh, map_smul, smul_eq_mul]
    rw [hηh_eq, abs_mul, abs_of_nonneg (hc0 m)]
    calc c m * |ℓ i (η m)| ≤ c m * (C * (K * (2 * s m) * (CM * (N m).toReal))) := by
          gcongr
      _ = C * (K * (2 * s m) * CM) * (c m * (N m).toReal) := by ring
      _ = C * (K * (2 * s m) * CM) := by rw [hcN m, mul_one]
  have hℓκ : ∀ i, ℓ i κ = 0 := by
    intro i
    set X : ℕ → ℝ≥0∞ := fun m => DbarRegularity.sobolevNorm 2 p (ball 0 1) (ηh (φ m) - κ) with hX
    have hXt : ∀ m, X m ≠ ⊤ := fun m =>
      (DbarRegularity.sobolevNorm_lt_top 2 p 0 1 one_pos _
        (((hηhs (φ m)).sub hκs).of_le ENat.LEInfty.out)).ne
    have hbd : ∀ m, |ℓ i κ| ≤ C * (CM * (X m).toReal) + C * (K * (2 * s (φ m)) * CM) := by
      intro m
      have h1 : |ℓ i (κ - ηh (φ m))| ≤ C * (CM * (X m).toReal) := by
        refine hℓ i _ _ fun z hz => ?_
        have := k2_sup_le p CM hCM0 hCM (ηh (φ m) - κ)
          (((hηhs (φ m)).sub hκs).of_le ENat.LEInfty.out) (hXt m) z hz
        rw [← norm_neg]
        simpa using this
      have h2 := hℓηh i (φ m)
      calc |ℓ i κ| = |ℓ i (κ - ηh (φ m)) + ℓ i (ηh (φ m))| := by rw [map_sub, sub_add_cancel]
        _ ≤ |ℓ i (κ - ηh (φ m))| + |ℓ i (ηh (φ m))| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
    have hXr : Tendsto (fun m => (X m).toReal) atTop (𝓝 0) := by
      have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim
      simpa [Function.comp_def] using this
    have hsφ : Tendsto (fun m => s (φ m)) atTop (𝓝 0) := hs_t.comp hφ.tendsto_atTop
    have hR : Tendsto (fun m => C * (CM * (X m).toReal) + C * (K * (2 * s (φ m)) * CM)) atTop
        (𝓝 0) := by
      have := ((hXr.const_mul CM).const_mul C).add
        ((((hsφ.const_mul 2).const_mul K).mul_const CM).const_mul C)
      simpa using this
    have := le_of_tendsto_of_tendsto' tendsto_const_nhds hR hbd
    exact abs_nonpos_iff.1 this
  have hκ0 := hsep κ hκs hκb hκL hℓκ
  -- contradiction with the normalization
  have hX1 : ∀ m, DbarRegularity.sobolevNorm 2 p (ball 0 1) (ηh (φ m) - κ) = 1 := by
    intro m
    rw [DbarRegularity.sobolevNorm_congr_of_eqOn 2 p _ isOpen_ball _ (ηh (φ m)) (fun z hz => by
      simp [hκ0 z (ball_subset_closedBall hz)]), hηhN]
  have := hlim
  simp only [hX1] at this
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds this)

theorem eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) {n : ℕ} (C : ℝ)
    (ℓ : Fin n → (ℂ → V 1) →ₗ[ℝ] ℝ)
    (hℓ : ∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hsep : ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      (∀ i, ℓ i κ = 0) → ∀ z ∈ closedBall (0 : ℂ) 1, κ z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z := by
  set s : ℝ := max 1 r with hsdef
  have h1s : 1 ≤ s := le_max_left _ _
  have hrs : r ≤ s := le_max_right _ _
  have hsρ : s < ρ := max_lt he.2.1 hr
  have hs0 : s ≠ 0 := by linarith
  obtain ⟨he', hz₀', hu', hc₀'⟩ :=
    isEmbeddedHoloDisk_rescale H J e ρ he z₀ hz₀ r u hu c₀ hc₀ s h1s hrs hsρ
  have hed : Differentiable ℝ e := he.1.differentiable (by simp)
  obtain ⟨δ, hδ, hmain⟩ := k2_unit H hH J hJ _ (ρ / s) he' (z₀ / s) hz₀' u hu' _ hc₀' C ℓ hℓ
    (fun κ hκ hκb hκL hκℓ => hsep κ hκ
      (fun t => by rw [← k2_range_rescale e hed s hs0 (c₀ t)]; exact hκb t) hκL hκℓ)
  refine ⟨δ, hδ, fun w w' hw hw' hcw hcw' hℓw => ?_⟩
  obtain ⟨cw, hcw0⟩ := hw.1.2.2.2.2.2
  obtain ⟨cw', hcw0'⟩ := hw'.1.2.2.2.2.2
  exact hmain w w'
    (isEmbeddedHoloDisk_rescale H J e ρ he z₀ hz₀ r w hw cw hcw0 s h1s hrs hsρ).2.2.1
    (isEmbeddedHoloDisk_rescale H J e ρ he z₀ hz₀ r w' hw' cw' hcw0' s h1s hrs hsρ).2.2.1
    hcw hcw' hℓw

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ) (r : ℝ) (hr : r < ρ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (u : ℂ → V 1)
    (hu : IsEmbeddedHoloDisk H J e z₀ (ball 0 r) u) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 r) u c₀) {n : ℕ} (C : ℝ)
    (ℓ : Fin n → (ℂ → V 1) →ₗ[ℝ] ℝ)
    (hℓ : ∀ i (f : ℂ → V 1) (b : ℝ), (∀ z ∈ closedBall (0 : ℂ) 1, ‖f z‖ ≤ b) → |ℓ i f| ≤ C * b)
    (hsep : ∀ κ : ℂ → V 1, ContDiffOn ℝ ∞ κ (closedBall 0 1) →
      (∀ t, κ (ccwLoop 1 t) ∈ Set.range (fderiv ℝ e (c₀ t))) →
      (∀ z ∈ ball (0 : ℂ) 1,
        deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J) (u + τ • κ) z) 0 = 0) →
      (∀ i, ℓ i κ = 0) → ∀ z ∈ closedBall (0 : ℂ) 1, κ z = 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ w w' : ℂ → V 1, IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w →
        IsEmbeddedHoloDisk H J e z₀ (ball 0 r) w' →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ z ∈ closedBall (0 : ℂ) 1, ‖w' z - u z‖ ≤ δ ∧
          ‖fderivWithin ℝ w' (closedBall 0 1) z - fderivWithin ℝ u (closedBall 0 1) z‖ ≤ δ) →
        (∀ i, ℓ i w = ℓ i w') → ∀ z ∈ closedBall (0 : ℂ) 1, w z = w' z :=
  eqOn_of_linearFunctionals_eq_of_separating_linearizationKernel_aux H hH J hJ e ρ he z₀ r hr hz₀ u hu c₀ hc₀ C ℓ hℓ hsep
