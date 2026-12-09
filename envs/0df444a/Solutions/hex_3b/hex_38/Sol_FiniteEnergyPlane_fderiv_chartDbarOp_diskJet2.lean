-- Prove2me | solution 1 for FiniteEnergyPlane.fderiv_chartDbarOp_diskJet2
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-09T21:22:41.371096+00:00
-- url     : https://prove2.me/submissions/91c77464-c349-4cba-bcbc-eb520eddb4c4

import Definitions.hex_9e.hex_c8.Def_FiniteEnergyPlane_DiskSobolevJets
import Mathlib
import Theorems.hex_3f.hex_d1.Thm_FiniteEnergyPlane_Lp_ae_eq_of_tendsto_of_ae_tendsto
import Theorems.hex_c4.hex_06.Thm_FiniteEnergyPlane_memLp_iteratedFDeriv_disk
import Theorems.hex_f3.hex_fe.Thm_FiniteEnergyPlane_chartDbarMap_diskJet2_eq
import Theorems.hex_21.hex_39.Thm_FiniteEnergyPlane_hasDerivAt_fderiv_comp_inr_of_contDiffAt
import Theorems.hex_ac.hex_45.Thm_FiniteEnergyPlane_hasDerivAt_dbar_expr
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff
import Theorems.hex_36.hex_16.Thm_DbarRegularity_exists_pos_forall_norm_le_ne_zero_of_continuousOn



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal

/-- `diskLpOrZero` only depends on the a.e. class on the disk. -/
theorem hdd_diskLpOrZero_congr_ae {X : Type*} [NormedAddCommGroup X] {f g : ℂ → X}
    (h : f =ᵐ[diskMeasure] g) : diskLpOrZero f = diskLpOrZero g := by
  unfold diskLpOrZero
  by_cases hf : MemLp f 4 diskMeasure
  · have hg : MemLp g 4 diskMeasure := hf.ae_eq h
    rw [dif_pos hf, dif_pos hg, MemLp.toLp_eq_toLp_iff]; exact h
  · have hg : ¬ MemLp g 4 diskMeasure := fun hg => hf (hg.ae_eq h.symm)
    rw [dif_neg hf, dif_neg hg]

/-- `diskLpOrZero` commutes with real scalars. -/
theorem hdd_diskLpOrZero_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (c : ℝ)
    (f : ℂ → X) : diskLpOrZero (c • f) = c • diskLpOrZero f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [zero_smul]
    unfold diskLpOrZero
    rw [dif_pos (MemLp.zero : MemLp (0 : ℂ → X) 4 diskMeasure)]
    exact MemLp.toLp_zero _
  unfold diskLpOrZero
  by_cases hf : MemLp f 4 diskMeasure
  · rw [dif_pos (hf.const_smul c), dif_pos hf, MemLp.toLp_const_smul]
  · have : ¬ MemLp (c • f) 4 diskMeasure := by
      intro h'
      apply hf
      have := h'.const_smul c⁻¹
      rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
    rw [dif_neg hf, dif_neg this, smul_zero]

/-- The representative of `diskLpOrZero f` is a.e. `f` when `f ∈ L⁴`. -/
theorem hdd_diskLpOrZero_ae_eq {X : Type*} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 diskMeasure) : (diskLpOrZero f : ℂ → X) =ᵐ[diskMeasure] f := by
  unfold diskLpOrZero; rw [dif_pos hf]; exact hf.coeFn_toLp

/-- An `L⁴` class equal a.e. to `h` is `diskLpOrZero h`. -/
theorem hdd_eq_diskLpOrZero_of_ae_eq {X : Type*} [NormedAddCommGroup X] (y : DiskLp X) {h : ℂ → X}
    (hy : (y : ℂ → X) =ᵐ[diskMeasure] h) : y = diskLpOrZero h := by
  have hm : MemLp h 4 diskMeasure := (Lp.memLp y).ae_eq hy
  unfold diskLpOrZero; rw [dif_pos hm]
  conv_lhs => rw [← Lp.toLp_coeFn y (Lp.memLp y)]
  rw [MemLp.toLp_eq_toLp_iff]; exact hy

instance hdd_isFiniteMeasure_disk : IsFiniteMeasure diskMeasure :=
  ⟨by simp [diskMeasure, measure_ball_lt_top]⟩

theorem hdd_uniqueDiffOn_closedBall : UniqueDiffOn ℝ (closedBall (0 : ℂ) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    (by rw [interior_closedBall 0 one_ne_zero]; exact ⟨0, by simp⟩)

theorem hdd_iteratedFDerivWithin_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℂ → X) (m : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    iteratedFDerivWithin ℝ m g (closedBall 0 1) z = iteratedFDeriv ℝ m g z := by
  have h : closedBall (0 : ℂ) 1 =ᶠ[𝓝 z] (univ : Set ℂ) :=
    Filter.eventuallyEq_univ.2 (closedBall_mem_nhds_of_mem hz)
  rw [(iteratedFDerivWithin_eventually_congr_set h m).self_of_nhds, iteratedFDerivWithin_univ]

theorem hdd_iteratedFDeriv_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : ℂ → X) (z : ℂ) :
    iteratedFDeriv ℝ 1 g z = (continuousMultilinearCurryFin1 ℝ ℂ X).symm (fderiv ℝ g z) := by
  ext m; simp [iteratedFDeriv_one_apply]

theorem hdd_nat_le_inf (n : ℕ) : (n : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast (le_top : (n : ℕ∞) ≤ ⊤)

theorem hdd_memLp_of_iteratedFDeriv_zero {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : ℂ → X} (h : MemLp (iteratedFDeriv ℝ 0 g) 4 diskMeasure) : MemLp g 4 diskMeasure := by
  have h2 : (fun z => (continuousMultilinearCurryFin0 ℝ ℂ X) (iteratedFDeriv ℝ 0 g z)) = g := by
    funext z; simp
  rw [← h2]
  exact (continuousMultilinearCurryFin0 ℝ ℂ X).toContinuousLinearEquiv.toContinuousLinearMap.comp_memLp' h

end FiniteEnergyPlane

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff ENNReal NNReal Real

set_option maxHeartbeats 8000000 in
theorem hdd_core (J : V 1 → V 1 →L[ℝ] V 1) (hJ : ContDiffOn ℝ ∞ J {y | y ≠ 0})
    (u₀ : ℂ → V 1) (hu0ne : ∀ z ∈ closedBall (0 : ℂ) 1, u₀ z ≠ 0) (e : ℂ → V 1) (c₀ : ℝ → ℂ)
    (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hdiff : DifferentiableAt ℝ (chartDbarOp e c₀ Φ J) 0)
    (η : ℂ → V 1) (hη : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀) :
    (fderiv ℝ (chartDbarOp e c₀ Φ J) 0 ⟨_, hmem⟩ : DiskJet1) =
      diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • η) z) 0 := by
  classical
  obtain ⟨k, hkdef⟩ : ∃ k : ℂ → V 1,
      k = fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ J (u₀ + τ • η) z) 0 := ⟨_, rfl⟩
  suffices hfin : (fderiv ℝ (chartDbarOp e c₀ Φ J) 0 ⟨_, hmem⟩ : DiskJet1) = diskJet1 k by
    subst hkdef; exact hfin
  have hJd : ∀ y : V 1, y ≠ 0 → DifferentiableAt ℝ J y := fun y hy =>
    (hJ.contDiffAt ((isOpen_compl_singleton (x := (0 : V 1))).mem_nhds hy)).differentiableAt
      (by simp)
  have hc : ContinuousOn Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r) := hΦ.continuousOn
  have h0' : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) ≠ 0 := fun z hz => by
    rw [(hΦ0 z hz).1]; exact hu0ne z hz
  have htube := DbarRegularity.exists_pos_forall_norm_le_ne_zero_of_continuousOn (X := ℂ)
    (E := V 1) (F := V 1) _ (isCompact_closedBall (0 : ℂ) 1) r hr Φ hc h0'
  obtain ⟨δ, hδ, hδr, hδne⟩ := htube
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hη.1.continuousOn
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : ℝ, τ₀ = δ / (|M| + 1) := ⟨_, rfl⟩
  have hM1 : 0 < |M| + 1 := by positivity
  have hτ₀pos : 0 < τ₀ := hτ₀ ▸ div_pos hδ hM1
  have hsmall : ∀ τ : ℝ, |τ| < τ₀ → ∀ z ∈ closedBall (0 : ℂ) 1, ‖τ • η z‖ < δ := by
    intro τ hτ z hz
    rw [norm_smul, Real.norm_eq_abs]
    calc |τ| * ‖η z‖ ≤ |τ| * (|M| + 1) :=
          mul_le_mul_of_nonneg_left ((hM z hz).trans ((le_abs_self M).trans (by linarith)))
            (abs_nonneg τ)
      _ < τ₀ * (|M| + 1) := mul_lt_mul_of_pos_right hτ hM1
      _ = δ := by rw [hτ₀]; field_simp
  -- the two-variable family `Ψ (τ, z) = Φ (z, τ η z)` and its `∂̄`
  obtain ⟨Ψ, hΨdef⟩ : ∃ Ψ : ℝ × ℂ → V 1, Ψ = fun p => Φ (p.2, p.1 • η p.2) := ⟨_, rfl⟩
  have hΨapp : ∀ t : ℝ, ∀ z : ℂ, Ψ (t, z) = Φ (z, t • η z) := fun t z => by rw [hΨdef]
  obtain ⟨W, hWdef⟩ : ∃ W : Set (ℝ × ℂ), W = {p | |p.1| < τ₀} ∩ Prod.snd ⁻¹' ball (0 : ℂ) 1 :=
    ⟨_, rfl⟩
  have hmemW : ∀ t z, (t, z) ∈ W ↔ |t| < τ₀ ∧ z ∈ ball (0 : ℂ) 1 := fun t z => by
    rw [hWdef]; rfl
  have hWo : IsOpen W := hWdef ▸
    (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).inter
      (isOpen_ball.preimage continuous_snd)
  have h0W : ∀ z ∈ ball (0 : ℂ) 1, ((0 : ℝ), z) ∈ W := fun z hz =>
    (hmemW 0 z).2 ⟨by simp [hτ₀pos], hz⟩
  have hW' : ∀ p ∈ W, |p.1| < τ₀ ∧ p.2 ∈ ball (0 : ℂ) 1 := fun p hp => (hmemW p.1 p.2).1 hp
  have hΨ : ContDiffOn ℝ ∞ Ψ W := by
    have hηb : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => η p.2) W :=
      hη.1.comp contDiff_snd.contDiffOn (fun p hp => ball_subset_closedBall (hW' p hp).2)
    have hin : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (p.2, p.1 • η p.2)) W :=
      contDiff_snd.contDiffOn.prodMk (contDiff_fst.contDiffOn.smul hηb)
    rw [hΨdef]
    exact hΦ.comp hin (fun p hp => ⟨ball_subset_closedBall (hW' p hp).2, mem_ball_zero_iff.2
      ((hsmall _ (hW' p hp).1 _ (ball_subset_closedBall (hW' p hp).2)).trans hδr)⟩)
  have hΨne : ∀ p ∈ W, Ψ p ≠ 0 := fun p hp => by
    obtain ⟨t, z⟩ := p
    rw [hΨapp]
    exact hδne z (ball_subset_closedBall (hW' _ hp).2) _
      (hsmall _ (hW' _ hp).1 _ (ball_subset_closedBall (hW' _ hp).2)).le
  have hΨd : ∀ p ∈ W, DifferentiableAt ℝ Ψ p := fun p hp =>
    (hΨ.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hp)
  obtain ⟨𝒜, h𝒜def⟩ : ∃ 𝒜 : ℝ × ℂ → V 1,
      𝒜 = fun p => fderiv ℝ Ψ p (0, 1) + J (Ψ p) (fderiv ℝ Ψ p (0, Complex.I)) := ⟨_, rfl⟩
  have h𝒜app : ∀ p, 𝒜 p = fderiv ℝ Ψ p (0, 1) + J (Ψ p) (fderiv ℝ Ψ p (0, Complex.I)) :=
    fun p => by rw [h𝒜def]
  have hDΨ : ContDiffOn ℝ ∞ (fderiv ℝ Ψ) W := hΨ.fderiv_of_isOpen hWo (m := ∞) (by simp)
  have h𝒜 : ContDiffOn ℝ ∞ 𝒜 W := h𝒜def ▸
    (hDΨ.clm_apply contDiffOn_const).add
      ((hJ.comp hΨ (fun p hp => hΨne p hp)).clm_apply (hDΨ.clm_apply contDiffOn_const))
  have h𝒜d : ∀ p ∈ W, DifferentiableAt ℝ 𝒜 p := fun p hp =>
    (h𝒜.differentiableOn (by simp)).differentiableAt (hWo.mem_nhds hp)
  have h2 : (2 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    (show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) by norm_num).le.trans (hdd_nat_le_inf 2)
  -- partial derivatives of `Ψ` at `τ = 0`
  have hpartial : ∀ p ∈ W, HasFDerivAt (fun z' => Ψ (p.1, z'))
      ((fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) p.2 := fun p hp =>
    (hΨd p hp).hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)
  have hτline : ∀ z : ℂ, HasDerivAt (fun t : ℝ => ((t, z) : ℝ × ℂ)) ((1 : ℝ), (0 : ℂ)) 0 :=
    fun z => (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const _ _)
  have hdτΨ : ∀ z ∈ ball (0 : ℂ) 1, fderiv ℝ Ψ (0, z) (1, 0) = η z := by
    intro z hz
    have h1 : HasDerivAt (fun t : ℝ => Ψ (t, z)) (fderiv ℝ Ψ (0, z) (1, 0)) 0 :=
      (hΨd _ (h0W z hz)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hτline z)
    have hO : (z, (0 : V 1)) ∈ ball (0 : ℂ) 1 ×ˢ ball (0 : V 1) r := ⟨hz, by simp [hr]⟩
    have hΦd : DifferentiableAt ℝ Φ (z, 0) :=
      ((hΦ.mono (prod_mono ball_subset_closedBall le_rfl)).differentiableOn (by simp)).differentiableAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds hO)
    have hw : DifferentiableAt ℝ (fun w => Φ (z, w)) 0 :=
      hΦd.comp (0 : V 1) (differentiableAt_const z |>.prodMk differentiableAt_id)
    have h2' : HasDerivAt (fun t : ℝ => Ψ (t, z)) (fderiv ℝ (fun w => Φ (z, w)) 0 (η z)) 0 := by
      have hl : HasDerivAt (fun t : ℝ => t • η z) ((1 : ℝ) • η z) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const (η z)
      rw [one_smul] at hl
      exact (hw.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t => hΨapp t z)
    rw [h1.unique h2', (hΦ0 z (ball_subset_closedBall hz)).2]
    rfl
  have hu0D : ∀ z ∈ ball (0 : ℂ) 1,
      HasFDerivAt u₀ ((fderiv ℝ Ψ (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z := by
    intro z hz
    refine (hpartial _ (h0W z hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with z' hz'
    rw [hΨapp, zero_smul]
    exact ((hΦ0 z' (ball_subset_closedBall hz')).1).symm
  -- the linearization at `z`
  have hK : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun t : ℝ => 𝒜 (t, z)) (k z) 0 := by
    intro z hz
    have hzc := ball_subset_closedBall hz
    have hηd : DifferentiableAt ℝ η z :=
      (hη.1.contDiffAt (closedBall_mem_nhds_of_mem hz)).differentiableAt (by simp)
    have hu0d : DifferentiableAt ℝ u₀ z := (hu0D z hz).differentiableAt
    have hΨ0z : Ψ (0, z) = u₀ z := by rw [hΨapp, zero_smul]; exact (hΦ0 z hzc).1
    -- the `Ψ` side
    have hA : HasDerivAt (fun t : ℝ => 𝒜 (t, z))
        (fderiv ℝ η z 1 + fderiv ℝ J (u₀ z) (η z) (fderiv ℝ u₀ z Complex.I) +
        J (u₀ z) (fderiv ℝ η z Complex.I)) 0 := by
      have hS := hasDerivAt_fderiv_comp_inr_of_contDiffAt Ψ z
        ((hΨ.contDiffAt (hWo.mem_nhds (h0W z hz))).of_le h2)
      have hL' : fderiv ℝ (fun z' => fderiv ℝ Ψ (0, z') (1, 0)) z = fderiv ℝ η z := by
        refine Filter.EventuallyEq.fderiv_eq ?_
        filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using hdτΨ z' hz'
      rw [hL'] at hS
      have hB : HasDerivAt (fun t : ℝ => Ψ (t, z)) (η z) 0 := by
        have h1 : HasDerivAt (fun t : ℝ => Ψ (t, z)) (fderiv ℝ Ψ (0, z) (1, 0)) 0 :=
          (hΨd _ (h0W z hz)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hτline z)
        rwa [hdτΨ z hz] at h1
      have hJB : DifferentiableAt ℝ J (Ψ (0, z)) := hJd _ (hΨne _ (h0W z hz))
      have := hasDerivAt_dbar_expr J hS hB hJB
      have hL0 : (fderiv ℝ Ψ (0, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ) = fderiv ℝ u₀ z :=
        (hu0D z hz).fderiv.symm
      rw [hL0, hΨ0z] at this
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      show 𝒜 (t, z) = _
      rw [h𝒜app]; rfl
    -- the `u₀ + τ η` side
    have hB' : HasDerivAt (fun t : ℝ => JHolomorphic.dbarJ J (u₀ + t • η) z)
        (fderiv ℝ η z 1 + fderiv ℝ J (u₀ z) (η z) (fderiv ℝ u₀ z Complex.I) +
        J (u₀ z) (fderiv ℝ η z Complex.I)) 0 := by
      have hL : HasDerivAt (fun t : ℝ => fderiv ℝ u₀ z + t • fderiv ℝ η z) (fderiv ℝ η z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (fderiv ℝ η z)).const_add (fderiv ℝ u₀ z)
      have hB : HasDerivAt (fun t : ℝ => u₀ z + t • η z) (η z) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (η z)).const_add (u₀ z)
      have hJB : DifferentiableAt ℝ J (u₀ z + (0 : ℝ) • η z) := by
        simpa using hJd _ (hu0ne z hzc)
      have := hasDerivAt_dbar_expr J hL hB hJB
      simp only [zero_smul, add_zero] at this
      refine this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
      have hf : (u₀ + t • η) = fun y => u₀ y + t • η y := rfl
      have hF : HasFDerivAt (fun y => u₀ y + t • η y) (fderiv ℝ u₀ z + t • fderiv ℝ η z) z :=
        hu0d.hasFDerivAt.add (hηd.hasFDerivAt.const_smul t)
      simp only [JHolomorphic.dbarJ, hf]
      rw [hF.fderiv]
    have hkz : k z =
        (fderiv ℝ η z 1 + fderiv ℝ J (u₀ z) (η z) (fderiv ℝ u₀ z Complex.I) +
        J (u₀ z) (fderiv ℝ η z Complex.I)) := by rw [hkdef]; exact hB'.deriv
    rw [hkz]; exact hA
  have hk𝒜 : ∀ z ∈ ball (0 : ℂ) 1, k z = fderiv ℝ 𝒜 (0, z) (1, 0) := by
    intro z hz
    exact (hK z hz).unique ((h𝒜d _ (h0W z hz)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hτline z))
  -- the chart operator along the line `τ • x`
  obtain ⟨x, hxdef⟩ : ∃ x : diskW2p e c₀, x = ⟨_, hmem⟩ := ⟨_, rfl⟩
  obtain ⟨gW, hgWdef⟩ : ∃ gW : ℝ → ℂ → V 1, gW = fun τ z =>
    fderivWithin ℝ (fun z' => Φ (z', (τ • η) z')) (closedBall 0 1) z 1 +
      J (Φ (z, (τ • η) z)) (fderivWithin ℝ (fun z' => Φ (z', (τ • η) z')) (closedBall 0 1) z
        Complex.I) := ⟨_, rfl⟩
  have hC5 : ∀ τ : ℝ, |τ| < τ₀ →
      chartDbarMap Φ J (diskJet2 (τ • η)) = diskJet1 (gW τ) ∧
        ContDiffOn ℝ ∞ (gW τ) (closedBall 0 1) ∧
        chartDbarMap Φ J (diskJet2 (τ • η)) ∈ diskW1p := fun τ hτ => by
    rw [hgWdef]
    exact chartDbarMap_diskJet2_eq Φ J r hΦ hJ (τ • η) (hη.1.const_smul τ)
      (fun z hz => mem_ball_zero_iff.2 ((hsmall τ hτ z hz).trans hδr))
      (fun z hz => hδne z hz _ (hsmall τ hτ z hz).le)
  have hgWball : ∀ τ : ℝ, |τ| < τ₀ → ∀ z ∈ ball (0 : ℂ) 1, gW τ z = 𝒜 (τ, z) := by
    intro τ hτ z hz
    have hp : (τ, z) ∈ W := (hmemW τ z).2 ⟨hτ, hz⟩
    rw [hgWdef]
    simp only [fderivWithin_of_mem_nhds (closedBall_mem_nhds_of_mem hz)]
    have : (fun z' => Φ (z', (τ • η) z')) = fun z' => Ψ (τ, z') := by
      funext z'; rw [hΨapp]; rfl
    rw [this, (hpartial _ hp).fderiv, h𝒜app, hΨapp]
    rfl
  have hgWD : ∀ τ : ℝ, |τ| < τ₀ → ∀ z ∈ ball (0 : ℂ) 1, iteratedFDeriv ℝ 1 (gW τ) z =
      (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
        ((fderiv ℝ 𝒜 (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) := by
    intro τ hτ z hz
    have hp : (τ, z) ∈ W := (hmemW τ z).2 ⟨hτ, hz⟩
    have hev : gW τ =ᶠ[𝓝 z] fun z' => 𝒜 (τ, z') := by
      filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using hgWball τ hτ z' hz'
    have hcomp : HasFDerivAt (fun z' => 𝒜 (τ, z'))
        ((fderiv ℝ 𝒜 (τ, z)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) z :=
      (h𝒜d _ hp).hasFDerivAt.comp z (hasFDerivAt_prodMk_right τ z)
    rw [hdd_iteratedFDeriv_one, hev.fderiv_eq, hcomp.fderiv]
  have hx : ∀ τ : ℝ, ((τ • x : diskW2p e c₀) : DiskJet2) = diskJet2 (τ • η) := by
    intro τ
    rw [Submodule.coe_smul, hxdef]
    show τ • diskJet2 η = diskJet2 (τ • η)
    have hD : ∀ i : ℕ, τ • diskLpOrZero (iteratedFDeriv ℝ i η) =
        diskLpOrZero (iteratedFDeriv ℝ i (τ • η)) := by
      intro i
      rw [← hdd_diskLpOrZero_smul]
      apply hdd_diskLpOrZero_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      rw [Pi.smul_apply, iteratedFDeriv_const_smul_apply
        ((hη.1.contDiffAt (closedBall_mem_nhds_of_mem hz)).of_le (hdd_nat_le_inf i))]
    simp only [diskJet2, Prod.smul_mk]
    rw [hD 1, hD 2, ← hdd_diskLpOrZero_smul]
  obtain ⟨F, hFdef⟩ : ∃ F : diskW2p e c₀ → diskW1p, F = chartDbarOp e c₀ Φ J := ⟨_, rfl⟩
  have hop : ∀ τ : ℝ, |τ| < τ₀ →
      ((F (τ • x) : diskW1p) : DiskJet1) = diskJet1 (gW τ) := by
    intro τ hτ
    have hm : chartDbarMap Φ J ((τ • x : diskW2p e c₀) : DiskJet2) ∈ diskW1p := by
      rw [hx τ]; exact (hC5 τ hτ).2.2
    rw [hFdef, chartDbarOp, dif_pos hm]
    show chartDbarMap Φ J ((τ • x : diskW2p e c₀) : DiskJet2) = _
    rw [hx τ]; exact (hC5 τ hτ).1
  -- derivative along the line
  have hdiffF : DifferentiableAt ℝ F 0 := hFdef ▸ hdiff
  have hline : HasDerivAt (fun τ : ℝ => τ • x) x 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const x
  have hcomp : HasDerivAt (fun τ : ℝ => F (τ • x)) (fderiv ℝ F 0 x) 0 :=
    hdiffF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)
  have hsub : HasDerivAt (fun τ : ℝ => (F (τ • x) : DiskJet1))
      ((fderiv ℝ F 0 x : diskW1p) : DiskJet1) 0 :=
    diskW1p.subtypeL.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hcomp
  have hslope := hasDerivAt_iff_tendsto_slope_zero.1 hsub
  have hsm : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < τ₀ :=
    (continuous_abs.tendsto (0 : ℝ)).eventually (gt_mem_nhds (by simpa using hτ₀pos))
  have hsm' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), |t| < τ₀ := nhdsWithin_le_nhds hsm
  have h0 : |(0 : ℝ)| < τ₀ := by simpa using hτ₀pos
  -- first component
  have c1 : (((fderiv ℝ F 0 x : diskW1p) : DiskJet1).1 : ℂ → V 1) =ᵐ[diskMeasure] k := by
    refine Lp_ae_eq_of_tendsto_of_ae_tendsto _ _ (fun t z => t⁻¹ • (gW t z - gW 0 z)) k
      ((continuous_fst.tendsto _).comp hslope) ?_ ?_
    · filter_upwards [hsm'] with t ht
      simp only [Function.comp_apply, zero_add, zero_smul]
      have h00 : ((F 0 : diskW1p) : DiskJet1) = diskJet1 (gW 0) := by
        rw [← hop 0 h0, zero_smul]
      rw [hop t ht, h00]
      simp only [Prod.smul_fst, Prod.fst_sub, diskJet1]
      filter_upwards [Lp.coeFn_smul t⁻¹ (diskLpOrZero (gW t) - diskLpOrZero (gW 0)),
        Lp.coeFn_sub (diskLpOrZero (gW t)) (diskLpOrZero (gW 0)),
        hdd_diskLpOrZero_ae_eq (hdd_memLp_of_iteratedFDeriv_zero (memLp_iteratedFDeriv_disk (hC5 t ht).2.1 (m := 0) (by simp))),
        hdd_diskLpOrZero_ae_eq (hdd_memLp_of_iteratedFDeriv_zero (memLp_iteratedFDeriv_disk (hC5 0 h0).2.1 (m := 0) (by simp)))] with z e1 e2 e3 e4
      rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      refine (hasDerivAt_iff_tendsto_slope_zero.1 (hK z hz)).congr' ?_
      filter_upwards [hsm'] with t ht
      simp only [zero_add]
      rw [hgWball t ht z hz, hgWball 0 h0 z hz]
  -- second component
  have c2 : (((fderiv ℝ F 0 x : diskW1p) : DiskJet1).2 : ℂ → ℂ [×1]→L[ℝ] V 1)
      =ᵐ[diskMeasure] iteratedFDeriv ℝ 1 k := by
    refine Lp_ae_eq_of_tendsto_of_ae_tendsto _ _
      (fun t z => t⁻¹ • (iteratedFDeriv ℝ 1 (gW t) z - iteratedFDeriv ℝ 1 (gW 0) z))
      (iteratedFDeriv ℝ 1 k) ((continuous_snd.tendsto _).comp hslope) ?_ ?_
    · filter_upwards [hsm'] with t ht
      simp only [Function.comp_apply, zero_add, zero_smul]
      have h00 : ((F 0 : diskW1p) : DiskJet1) = diskJet1 (gW 0) := by
        rw [← hop 0 h0, zero_smul]
      rw [hop t ht, h00]
      simp only [Prod.smul_snd, Prod.snd_sub, diskJet1]
      filter_upwards [Lp.coeFn_smul t⁻¹ (diskLpOrZero (iteratedFDeriv ℝ 1 (gW t)) -
          diskLpOrZero (iteratedFDeriv ℝ 1 (gW 0))),
        Lp.coeFn_sub (diskLpOrZero (iteratedFDeriv ℝ 1 (gW t)))
          (diskLpOrZero (iteratedFDeriv ℝ 1 (gW 0))),
        hdd_diskLpOrZero_ae_eq (memLp_iteratedFDeriv_disk (hC5 t ht).2.1 (m := 1) (hdd_nat_le_inf 1)),
        hdd_diskLpOrZero_ae_eq (memLp_iteratedFDeriv_disk (hC5 0 h0).2.1 (m := 1) (hdd_nat_le_inf 1))]
        with z e1 e2 e3 e4
      rw [e1, Pi.smul_apply, e2, Pi.sub_apply, e3, e4]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
      have hS := hasDerivAt_fderiv_comp_inr_of_contDiffAt 𝒜 z
        ((h𝒜.contDiffAt (hWo.mem_nhds (h0W z hz))).of_le h2)
      have hT := ((continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm.continuous.tendsto _).comp
        (hasDerivAt_iff_tendsto_slope_zero.1 hS)
      have hlimv : (continuousMultilinearCurryFin1 ℝ ℂ (V 1)).symm
          (fderiv ℝ (fun z' => fderiv ℝ 𝒜 (0, z') (1, 0)) z) = iteratedFDeriv ℝ 1 k z := by
        rw [hdd_iteratedFDeriv_one k z]
        congr 1
        refine (Filter.EventuallyEq.fderiv_eq ?_).symm
        filter_upwards [isOpen_ball.mem_nhds hz] with z' hz' using hk𝒜 z' hz'
      rw [hlimv] at hT
      refine hT.congr' ?_
      filter_upwards [hsm'] with t ht
      simp only [Function.comp_apply, zero_add]
      rw [hgWD t ht z hz, hgWD 0 h0 z hz, map_smul, map_sub]
  subst hFdef hxdef
  exact Prod.ext (hdd_eq_diskLpOrZero_of_ae_eq _ c1) (hdd_eq_diskLpOrZero_of_ae_eq _ c2)

theorem fderiv_chartDbarOp_diskJet2_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hdiff : DifferentiableAt ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0)
    (η : ℂ → V 1) (hη : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀) :
    (fderiv ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0 ⟨_, hmem⟩ : DiskJet1) =
      diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 :=
  hdd_core (Jtilde H J₀) (contDiffOn_jtilde_of_contDiff H hH J₀ hJ₀.1) u₀
    (fun z hz => hu₀.1.2.2.1 z (by simpa using hz)) e c₀ Φ r hr hΦ hΦ0 hdiff η hη hmem

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (J₀ : V 1 → V 1 →L[ℝ] V 1)
    (hJ₀ : IsCompatibleXiStructure H J₀) (u₀ : ℂ → V 1)
    (hu₀ : IsEmbeddedHoloDisk H J₀ e z₀ (ball 0 1) u₀) (c₀ : ℝ → ℂ)
    (hc₀ : HasDiskBoundary e z₀ (ball 0 1) u₀ c₀) (Φ : ℂ × V 1 → V 1) (r : ℝ) (hr : 0 < r)
    (hΦ : ContDiffOn ℝ ∞ Φ (closedBall (0 : ℂ) 1 ×ˢ ball (0 : V 1) r))
    (hΦ0 : ∀ z ∈ closedBall (0 : ℂ) 1, Φ (z, 0) = u₀ z ∧
      fderiv ℝ (fun v => Φ (z, v)) 0 = ContinuousLinearMap.id ℝ (V 1))
    (hdiff : DifferentiableAt ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0)
    (η : ℂ → V 1) (hη : η ∈ diskTangentSections e c₀) (hmem : diskJet2 η ∈ diskW2p e c₀) :
    (fderiv ℝ (chartDbarOp e c₀ Φ (Jtilde H J₀)) 0 ⟨_, hmem⟩ : DiskJet1) =
      diskJet1 fun z => deriv (fun τ : ℝ => JHolomorphic.dbarJ (Jtilde H J₀) (u₀ + τ • η) z) 0 :=
  fderiv_chartDbarOp_diskJet2_aux H hH e ρ he z₀ hz₀ J₀ hJ₀ u₀ hu₀ c₀ hc₀ Φ r hr hΦ hΦ0 hdiff η hη hmem
