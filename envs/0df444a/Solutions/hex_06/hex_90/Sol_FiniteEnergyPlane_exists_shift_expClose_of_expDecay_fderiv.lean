-- Prove2me | solution 1 for FiniteEnergyPlane.exists_shift_expClose_of_expDecay_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T08:16:25.951804+00:00
-- url     : https://prove2.me/submissions/0b522abb-6b39-4499-94e6-6747d55f8bb1

import Definitions.hex_98.hex_ce.Def_FiniteEnergyPlane_Asymptotics
import Theorems.hex_ff.hex_a2.Thm_FiniteEnergyPlane_exists_period_near_of_forall_shift_close
import Theorems.hex_b7.hex_91.Thm_FiniteEnergyPlane_isIsolated_of_isNondegenerate
import Theorems.hex_53.hex_ef.Thm_FiniteEnergyPlane_exists_lipschitzOnWith_reeb



set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

/-- A curve on a half-line whose derivative is exponentially small has a limit, with rate. -/
theorem deeplim_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f f' : ℝ → E) (s₀ K μ : ℝ) (hμ : 0 < μ) (hf : ∀ s > s₀, HasDerivAt f (f' s) s)
    (hb : ∀ s > s₀, ‖f' s‖ ≤ K * Real.exp (-(μ * (s - s₀)))) :
    ∃ l : E, Tendsto f atTop (𝓝 l) ∧
      ∀ s > s₀, ‖f s - l‖ ≤ K / μ * Real.exp (-(μ * (s - s₀))) := by
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hb (s₀ + 1) (by linarith))
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have key : ∀ s > s₀, ∀ σ ≥ s, ‖f σ - f s‖ ≤ K / μ * Real.exp (-(μ * (s - s₀))) := by
    intro s hs σ hσ
    have hB : ∀ y : ℝ, HasDerivAt (fun y => K / μ * Real.exp (-(μ * (s - s₀))) -
        K / μ * Real.exp (-(μ * (y - s₀)))) (K * Real.exp (-(μ * (y - s₀)))) y := by
      intro y
      have h1 : HasDerivAt (fun y => -(μ * (y - s₀))) (-(μ * 1)) y :=
        (((hasDerivAt_id y).sub_const s₀).const_mul μ).neg
      refine ((h1.exp.const_mul (K / μ)).const_sub _).congr_deriv ?_
      field_simp
    have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := s) (b := σ)
      (f := fun y => f y - f s) (f' := f')
      (fun y hy => ((hf y (by linarith [hy.1])).sub_const _).continuousAt.continuousWithinAt)
      (fun y hy => ((hf y (by linarith [hy.1])).sub_const _).hasDerivWithinAt)
      (B := fun y => K / μ * Real.exp (-(μ * (s - s₀))) - K / μ * Real.exp (-(μ * (y - s₀))))
      (by simp) hB (fun y hy => hb y (by linarith [hy.1])) (right_mem_Icc.2 hσ)
    refine h.trans ?_
    have : 0 ≤ K / μ * Real.exp (-(μ * (σ - s₀))) := by positivity
    linarith
  have hlim0 : Tendsto (fun s => K / μ * Real.exp (-(μ * (s - s₀)))) atTop (𝓝 0) := by
    rw [show (0:ℝ) = K / μ * 0 by ring]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _
    exact (tendsto_atTop_add_const_right _ (-s₀) tendsto_id).const_mul_atTop hμ
  have hC : Cauchy (map f atTop) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨s, hs1, hs2⟩ := ((hlim0.eventually (gt_mem_nhds (half_pos hε))).and
      (eventually_gt_atTop s₀)).exists
    refine ⟨f '' Ici s, image_mem_map (Ici_mem_atTop s), ?_⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    have h1 := key s hs2 a ha
    have h2 := key s hs2 b hb
    rw [← dist_eq_norm] at h1 h2
    exact (dist_triangle_right _ _ (f s)).trans_lt (by linarith)
  obtain ⟨l, hl⟩ := cauchy_map_iff_exists_tendsto.1 hC
  refine ⟨l, hl, fun s hs => ?_⟩
  rw [norm_sub_rev]
  exact le_of_tendsto (hl.sub_const _).norm ((eventually_ge_atTop s).mono fun σ hσ => key s hs σ hσ)

/-- The limit loop of one end. -/
theorem deeplim_end {n : ℕ} (H : V n → ℝ) (hH : IsStrictlyStarShapedLevel H) (T : ℝ)
    (L : NNReal) (hL : LipschitzOnWith L (reeb H) (energySurface H)) (K μ : ℝ) (hμ : 0 < μ)
    (s₀ : ℝ) (g : ℝ × ℝ → ℝ × V n) (hg : ContDiffOn ℝ ∞ g (Ioi s₀ ×ˢ univ))
    (hgp : ∀ s > s₀, ∀ t : ℝ, g (s, t + 1) = g (s, t) ∧ H (g (s, t)).2 = 1 ∧
          ‖fderiv ℝ g (s, t) (1, 0) - (-T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
          ‖fderiv ℝ g (s, t) (0, 1) - (0, (-T) • reeb H (g (s, t)).2)‖ ≤
            K * Real.exp (-(μ * (s - s₀)))) :
    ∃ (a : ℝ) (w : ℝ → V n), (∀ t, H (w t) = 1) ∧ (∀ t, w (t + 1) = w t) ∧
      (∀ t, HasDerivAt w ((-T) • reeb H (w t)) t) ∧
      (∀ t, Tendsto (fun s => g (s, t) - (-T * s, 0)) atTop (𝓝 (a, w t))) ∧
      ∀ s > s₀, ∀ t, ‖g (s, t) - (-T * s + a, w t)‖ ≤ K / μ * Real.exp (-(μ * (s - s₀))) := by
  have hO : IsOpen (Ioi s₀ ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hd : ∀ s > s₀, ∀ t, HasFDerivAt g (fderiv ℝ g (s, t)) (s, t) := fun s hs t =>
    ((hg.contDiffAt (hO.mem_nhds (mk_mem_prod (mem_Ioi.2 hs) (mem_univ t)))).differentiableAt (by simp)).hasFDerivAt
  have hs' : ∀ s > s₀, ∀ t, HasDerivAt (fun s => g (s, t) - (-T * s, 0))
      (fderiv ℝ g (s, t) (1, 0) - (-T, 0)) s := by
    intro s hs t
    have h1 : HasDerivAt (fun s : ℝ => (s, t)) ((1:ℝ), (0:ℝ)) s :=
      (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
    have h2 : HasDerivAt (fun s : ℝ => ((-T * s, 0) : ℝ × V n)) (-T * 1, 0) s :=
      ((hasDerivAt_id s).const_mul (-T)).prodMk (hasDerivAt_const s (0 : V n))
    rw [mul_one] at h2
    exact (HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s (hd s hs t) h1).sub h2
  have ht' : ∀ s > s₀, ∀ t, HasDerivAt (fun t => g (s, t) - (-T * s, 0))
      (fderiv ℝ g (s, t) (0, 1)) t := by
    intro s hs t
    have h1 : HasDerivAt (fun t : ℝ => (s, t)) ((0:ℝ), (1:ℝ)) t :=
      (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
    exact (HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (s, t)) t (hd s hs t) h1).sub_const _
  choose l hl hlb using fun t => deeplim_curve (fun s => g (s, t) - (-T * s, 0))
    (fun s => fderiv ℝ g (s, t) (1, 0) - (-T, 0)) s₀ K μ hμ (fun s hs => hs' s hs t)
    (fun s hs => (hgp s hs t).2.2.1)
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hgp (s₀ + 1) (by linarith) 0).2.2.1
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hHl : ∀ t, H (l t).2 = 1 := by
    intro t
    have h1 := (hH.1.continuous.tendsto _).comp ((continuous_snd.tendsto _).comp (hl t))
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_gt_atTop s₀] with s hs
    simp only [Function.comp_apply, Prod.snd_sub, sub_zero]
    exact (hgp s hs t).2.1.symm
  have hlp : ∀ t, l (t + 1) = l t := by
    intro t
    refine tendsto_nhds_unique (hl (t + 1)) ((hl t).congr' ?_)
    filter_upwards [eventually_gt_atTop s₀] with s hs
    rw [(hgp s hs t).1]
  have hlim0 : Tendsto (fun m : ℕ => (K + |T| * (L * (K / μ))) *
      Real.exp (-(μ * ((s₀ + 1 + m) - s₀)))) atTop (𝓝 0) := by
    rw [show (0:ℝ) = (K + |T| * (L * (K / μ))) * 0 by ring]
    refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_).const_mul _
    refine Tendsto.const_mul_atTop hμ ?_
    have := tendsto_atTop_add_const_left atTop (1:ℝ) (tendsto_natCast_atTop_atTop (R := ℝ))
    exact this.congr fun m => by ring
  have hld : ∀ t, HasDerivAt l (0, (-T) • reeb H (l t).2) t := by
    intro t
    refine hasDerivAt_of_tendstoUniformly (l := (atTop : Filter ℕ))
      (f := fun m t => g (s₀ + 1 + m, t) - (-T * (s₀ + 1 + m), 0))
      (f' := fun m t => fderiv ℝ g (s₀ + 1 + m, t) (0, 1))
      (g' := fun t => (0, (-T) • reeb H (l t).2)) ?_ ?_ ?_ t
    · rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [hlim0.eventually (gt_mem_nhds hε)] with m hm t
      have hs : s₀ + 1 + (m:ℝ) > s₀ := by have := m.cast_nonneg (α := ℝ); linarith
      obtain ⟨-, h1, -, h2⟩ := hgp _ hs t
      have h3 := hlb t _ hs
      have h4 : ‖(g (s₀ + 1 + m, t)).2 - (l t).2‖ ≤
          K / μ * Real.exp (-(μ * ((s₀ + 1 + m) - s₀))) := by
        refine le_trans ?_ h3
        have := norm_snd_le (g (s₀ + 1 + m, t) - (-T * (s₀ + 1 + m), 0) - l t)
        simpa using this
      have h5 := hL.dist_le_mul _ h1 _ (hHl t)
      rw [dist_eq_norm, dist_eq_norm] at h5
      rw [dist_comm, dist_eq_norm]
      have h6 : fderiv ℝ g (s₀ + 1 + m, t) (0, 1) - ((0:ℝ), (-T) • reeb H (l t).2) =
          (fderiv ℝ g (s₀ + 1 + m, t) (0, 1) - (0, (-T) • reeb H (g (s₀ + 1 + m, t)).2)) +
          (0, (-T) • (reeb H (g (s₀ + 1 + m, t)).2 - reeb H (l t).2)) := by
        refine Prod.ext ?_ ?_
        · simp
        · simp only [Prod.snd_sub, Prod.snd_add, smul_sub]; abel
      have h7 : ‖((0:ℝ), (-T) • (reeb H (g (s₀ + 1 + m, t)).2 - reeb H (l t).2))‖ ≤
          |T| * (L * (K / μ * Real.exp (-(μ * ((s₀ + 1 + m) - s₀))))) := by
        rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), norm_smul, norm_neg,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (h5.trans (mul_le_mul_of_nonneg_left h4 L.2))
          (abs_nonneg _)
      rw [h6]
      refine (norm_add_le _ _).trans_lt ((add_le_add h2 h7).trans_lt ?_)
      refine lt_of_eq_of_lt ?_ hm
      ring
    · refine Eventually.of_forall fun m t => ?_
      have hs : s₀ + 1 + (m:ℝ) > s₀ := by have := m.cast_nonneg (α := ℝ); linarith
      exact ht' _ hs t
    · intro t
      exact (hl t).comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
  have hfst : ∀ t, HasDerivAt (fun t => (l t).1) 0 t := fun t => by
    exact ((ContinuousLinearMap.fst ℝ ℝ (V n)).hasFDerivAt (x := l t)).comp_hasDerivAt t (hld t)
  have hsnd : ∀ t, HasDerivAt (fun t => (l t).2) ((-T) • reeb H (l t).2) t := fun t => by
    exact ((ContinuousLinearMap.snd ℝ ℝ (V n)).hasFDerivAt (x := l t)).comp_hasDerivAt t (hld t)
  have hcst : ∀ t, (l t).1 = (l 0).1 := fun t =>
    is_const_of_deriv_eq_zero (fun t => (hfst t).differentiableAt) (fun t => (hfst t).deriv) t 0
  refine ⟨(l 0).1, fun t => (l t).2, hHl, fun t => by simp only [hlp], hsnd, fun t => ?_,
    fun s hs t => ?_⟩
  · rw [← hcst t]; exact hl t
  · refine le_trans (le_of_eq ?_) (hlb t s hs)
    rw [← hcst t]
    congr 1
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp

theorem deeplim_opNorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ × ℝ →L[ℝ] E) : ‖A‖ ≤ ‖A (1, 0)‖ + ‖A (0, 1)‖ := by
  refine A.opNorm_le_bound (by positivity) fun q => ?_
  have h : A q = q.1 • A (1, 0) + q.2 • A (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]; congr 1; ext <;> simp
  rw [h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, add_mul, mul_comm ‖A (1, 0)‖, mul_comm ‖A (0, 1)‖]
  exact add_le_add (mul_le_mul_of_nonneg_right (norm_fst_le q) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (norm_snd_le q) (norm_nonneg _))

theorem exists_shift_expClose_of_expDecay_fderiv_aux {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (K μ : ℝ)
    (hμ : 0 < μ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧
      ∀ (s₀ d₀ c₀ : ℝ) (v v₀ : ℝ × ℝ → ℝ × V n),
      (∀ g ∈ ({v, v₀} : Set (ℝ × ℝ → ℝ × V n)), ContDiffOn ℝ ∞ g (Ioi s₀ ×ˢ univ) ∧
        ∀ s > s₀, ∀ t : ℝ, g (s, t + 1) = g (s, t) ∧ H (g (s, t)).2 = 1 ∧
          ‖fderiv ℝ g (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
          ‖fderiv ℝ g (s, t) (0, 1) - (0, (-P.T) • reeb H (g (s, t)).2)‖ ≤
            K * Real.exp (-(μ * (s - s₀)))) →
      TendstoZeroUnif (fun q : ℝ × ℝ => v₀ q - (-P.T * q.1 + d₀, P.x (-P.T * q.2 + c₀))) →
      (∀ s > s₀, ∀ t : ℝ, dist (v (s, t)) (v₀ (s, t)) ≤ η) →
      ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, s₀ + 1 ≤ q.1 →
        dist (v q) (v₀ (q + c)) ≤ K' * Real.exp (-(μ * (q.1 - s₀))) ∧
          ‖fderiv ℝ v q - fderiv ℝ (fun q' => v₀ (q' + c)) q‖ ≤
            K' * Real.exp (-(μ * (q.1 - s₀))) := by
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_reeb H hH
  obtain ⟨W, hWo, hPW, hWQ⟩ := isIsolated_of_isNondegenerate H hH P hP
  have hT := P.T_pos
  have hxc : Continuous P.x := continuous_iff_continuousAt.2 fun τ => (P.hasDerivAt τ).continuousAt
  have hcpt : IsCompact (range P.x) := by
    have h := (show Function.Periodic P.x P.T from P.periodic).image_Icc hT 0
    rw [← h]; exact isCompact_Icc.image hxc
  obtain ⟨r, hr, hrW⟩ := hcpt.exists_thickening_subset_open hWo hPW
  set M : ℝ := K / μ * (1 + Real.exp μ) with hM
  refine ⟨M + (2 * (K * (1 + Real.exp μ)) + P.T * (L * M)), fun κ hκ => ?_⟩
  set κ' : ℝ := min κ 1 with hκ'
  have hκ'0 : 0 < κ' := lt_min hκ one_pos
  obtain ⟨η₁, hη₁, hper⟩ := exists_period_near_of_forall_shift_close hT hxc P.periodic
    (P.T * κ') (by positivity)
  refine ⟨min (r / 2) (min η₁ (P.T * κ' / 2)), by positivity, ?_⟩
  intro s₀ d₀ c₀ v v₀ hvv hv₀lim hclose
  set η := min (r / 2) (min η₁ (P.T * κ' / 2)) with hη
  obtain ⟨hv, hvp⟩ := hvv v (by simp)
  obtain ⟨hv₀, hv₀p⟩ := hvv v₀ (by simp)
  obtain ⟨a, w, hwS, hw1, hwd, hwl, hwb⟩ := deeplim_end H hH P.T L hL K μ hμ s₀ v hv hvp
  obtain ⟨a₀, w₀, -, -, -, hwl₀, hwb₀⟩ := deeplim_end H hH P.T L hL K μ hμ s₀ v₀ hv₀ hv₀p
  have hK : 0 ≤ K := by
    have := (norm_nonneg _).trans (hvp (s₀ + 1) (by linarith) 0).2.2.1
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hid : ∀ t, (a₀, w₀ t) = (d₀, P.x (-P.T * t + c₀)) := by
    intro t
    refine tendsto_nhds_unique (hwl₀ t) ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨s₁, hs₁⟩ := hv₀lim (ε / 2) (by positivity)
    refine ⟨s₁, fun s hs => ?_⟩
    rw [dist_eq_norm]
    refine lt_of_le_of_lt (le_trans (le_of_eq ?_) (hs₁ s hs t)) (half_lt_self hε)
    congr 1
    refine Prod.ext ?_ ?_
    · simp; ring
    · simp
  have hlimclose : ∀ t, ‖(a, w t) - (d₀, P.x (-P.T * t + c₀))‖ ≤ η := by
    intro t
    rw [← hid t]
    refine le_of_tendsto ((hwl t).sub (hwl₀ t)).norm ?_
    filter_upwards [eventually_gt_atTop s₀] with s hs
    have := hclose s hs t
    rw [dist_eq_norm] at this
    rwa [sub_sub_sub_cancel_right]
  have hac : |a - d₀| ≤ η := (norm_fst_le _).trans (hlimclose 0)
  have hwc : ∀ t, ‖w t - P.x (-P.T * t + c₀)‖ ≤ η := fun t => (norm_snd_le _).trans (hlimclose t)
  -- the limit loop is a periodic orbit
  let Q : ReebOrbit H :=
    { x := fun τ => w (-τ / P.T)
      T := P.T
      T_pos := hT
      mem := fun τ => hwS _
      hasDerivAt := fun τ => by
        have h1 : HasDerivAt (fun τ : ℝ => -τ / P.T) (-1 / P.T) τ :=
          (hasDerivAt_id τ).neg.div_const _
        refine ((hwd (-τ / P.T)).scomp τ h1).congr_deriv ?_
        rw [smul_smul]
        rw [show -1 / P.T * -P.T = 1 by field_simp, one_smul]
      periodic := fun τ => by
        rw [← hw1 (-(τ + P.T) / P.T)]
        congr 1; field_simp; ring }
  have hQsub : range Q.x ⊆ range P.x := by
    refine hWQ Q rfl ⟨0, hrW ?_⟩
    rw [mem_thickening_iff]
    refine ⟨P.x (-P.T * (-0 / P.T) + c₀), mem_range_self _, ?_⟩
    rw [dist_eq_norm]
    refine (hwc (-0 / P.T)).trans_lt ((min_le_left _ _).trans_lt (by linarith))
  obtain ⟨τ₀, hτ₀⟩ := hQsub (mem_range_self 0)
  have hQP : ∀ σ, Q.x σ = P.x (σ + τ₀) := by
    have h := ODE_solution_unique_univ (v := fun _ => reeb H) (s := fun _ => energySurface H)
      (K := L) (f := Q.x) (g := fun σ => P.x (σ + τ₀)) (t₀ := 0) (fun _ => hL)
      (fun σ => ⟨Q.hasDerivAt σ, Q.mem σ⟩)
      (fun σ => ⟨(P.hasDerivAt (σ + τ₀)).comp_add_const σ τ₀, P.mem _⟩) (by simp [hτ₀])
    exact fun σ => congrFun h σ
  have hwx : ∀ t, w t = P.x (-P.T * t + τ₀) := by
    intro t
    rw [← hQP]
    show w t = w (-(-P.T * t) / P.T)
    congr 1; field_simp
  obtain ⟨p, hp, hpa⟩ := hper (τ₀ - c₀) (fun y => by
    have h := hwc ((c₀ - y) / P.T)
    rw [hwx] at h
    have e1 : -P.T * ((c₀ - y) / P.T) + τ₀ = y + (τ₀ - c₀) := by field_simp; ring
    have e2 : -P.T * ((c₀ - y) / P.T) + c₀ = y := by field_simp; ring
    rw [e1, e2] at h
    exact h.trans ((min_le_right _ _).trans (min_le_left _ _)))
  set c : ℝ × ℝ := ((d₀ - a) / P.T, (c₀ - τ₀ + p) / P.T) with hc
  have hc1 : |c.1| < κ' := by
    simp only [hc, abs_div, abs_of_pos hT]
    rw [div_lt_iff₀ hT, abs_sub_comm]
    have : η ≤ P.T * κ' / 2 := (min_le_right _ _).trans (min_le_right _ _)
    have : 0 < P.T * κ' := by positivity
    linarith
  have hc2 : |c.2| < κ' := by
    simp only [hc, abs_div, abs_of_pos hT]
    rw [div_lt_iff₀ hT, ← abs_neg]
    rw [show -(c₀ - τ₀ + p) = τ₀ - c₀ - p by ring, mul_comm]; exact hpa
  refine ⟨c, lt_of_lt_of_le (max_lt hc1 hc2) (min_le_left _ _), ?_⟩
  rintro ⟨s, t⟩ hq
  simp only at hq
  have hs : s > s₀ := by linarith
  have hc1' := abs_lt.1 (hc1.trans_le (min_le_right _ _))
  have hsc : s + c.1 > s₀ := by linarith [hc1'.1]
  have hqc : ((s, t) : ℝ × ℝ) + c = (s + c.1, t + c.2) := rfl
  set X : ℝ := Real.exp (-(μ * (s - s₀))) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hXc : Real.exp (-(μ * (s + c.1 - s₀))) ≤ Real.exp μ * X := by
    rw [hX, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [hc1'.1]
  have hlimeq : (-P.T * (s + c.1) + a₀, w₀ (t + c.2)) = (-P.T * s + a, w t) := by
    have h1 := congrArg Prod.fst (hid 0)
    have h2 := congrArg Prod.snd (hid (t + c.2))
    simp only at h1 h2
    refine Prod.ext ?_ ?_
    · simp only [h1, hc]; field_simp; ring
    · simp only [h2]
      rw [hwx, ← hp]
      congr 1; simp only [hc]; field_simp; ring
  have hD : ‖v (s, t) - v₀ (s + c.1, t + c.2)‖ ≤ M * X := by
    have h1 := hwb s hs t
    have h2 := hwb₀ _ hsc (t + c.2)
    rw [hlimeq] at h2
    rw [← dist_eq_norm] at h1 h2 ⊢
    refine (dist_triangle_right _ _ _).trans ((add_le_add h1 h2).trans ?_)
    have h3 := mul_le_mul_of_nonneg_left hXc (show 0 ≤ K / μ by positivity)
    rw [hM]; linarith
  have hM0 : 0 ≤ M := by positivity
  have hB0 : 0 ≤ 2 * (K * (1 + Real.exp μ)) + P.T * (L * M) := by positivity
  refine ⟨?_, ?_⟩
  · rw [hqc, dist_eq_norm]
    refine hD.trans (mul_le_mul_of_nonneg_right (by linarith) hX0.le)
  · have hfd : fderiv ℝ (fun q' => v₀ (q' + c)) (s, t) = fderiv ℝ v₀ (s + c.1, t + c.2) := by
      rw [fderiv_comp_add_right]; rfl
    rw [hfd]
    obtain ⟨-, a1, a2, a3⟩ := hvp s hs t
    obtain ⟨-, b1, b2, b3⟩ := hv₀p _ hsc (t + c.2)
    have hKX := mul_le_mul_of_nonneg_left hXc hK
    have e1 : ‖(fderiv ℝ v (s, t) - fderiv ℝ v₀ (s + c.1, t + c.2)) (1, 0)‖ ≤
        K * (1 + Real.exp μ) * X := by
      rw [ContinuousLinearMap.sub_apply]
      rw [← dist_eq_norm] at a2 b2 ⊢
      refine (dist_triangle_right _ _ _).trans ((add_le_add a2 b2).trans ?_)
      linarith
    have hRR := hL.dist_le_mul _ a1 _ b1
    rw [dist_eq_norm, dist_eq_norm] at hRR
    have e2 : ‖(fderiv ℝ v (s, t) - fderiv ℝ v₀ (s + c.1, t + c.2)) (0, 1)‖ ≤
        K * (1 + Real.exp μ) * X + P.T * (L * (M * X)) := by
      rw [ContinuousLinearMap.sub_apply]
      have e3 : ‖((0:ℝ), (-P.T) • reeb H (v (s, t)).2) -
          (0, (-P.T) • reeb H (v₀ (s + c.1, t + c.2)).2)‖ ≤ P.T * (L * (M * X)) := by
        rw [Prod.mk_sub_mk, sub_zero, ← smul_sub, Prod.norm_mk, norm_zero,
          max_eq_right (norm_nonneg _), norm_smul, norm_neg, Real.norm_eq_abs, abs_of_pos hT]
        refine mul_le_mul_of_nonneg_left (hRR.trans (mul_le_mul_of_nonneg_left ?_ L.2)) hT.le
        exact (norm_snd_le (v (s, t) - v₀ (s + c.1, t + c.2))).trans hD
      rw [← dist_eq_norm] at a3 b3 e3 ⊢
      refine (dist_triangle4_right _ _ _ _).trans ((add_le_add (add_le_add a3 b3) e3).trans ?_)
      linarith
    refine (deeplim_opNorm _).trans ((add_le_add e1 e2).trans ?_)
    nlinarith [mul_nonneg hM0 hX0.le]

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
open scoped ContDiff Real

theorem solution {n : ℕ} (H : V n → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (P : ReebOrbit H) (hP : P.IsNondegenerate) (K μ : ℝ)
    (hμ : 0 < μ) :
    ∃ K' : ℝ, ∀ κ : ℝ, 0 < κ → ∃ η : ℝ, 0 < η ∧
      ∀ (s₀ d₀ c₀ : ℝ) (v v₀ : ℝ × ℝ → ℝ × V n),
      (∀ g ∈ ({v, v₀} : Set (ℝ × ℝ → ℝ × V n)), ContDiffOn ℝ ∞ g (Ioi s₀ ×ˢ univ) ∧
        ∀ s > s₀, ∀ t : ℝ, g (s, t + 1) = g (s, t) ∧ H (g (s, t)).2 = 1 ∧
          ‖fderiv ℝ g (s, t) (1, 0) - (-P.T, 0)‖ ≤ K * Real.exp (-(μ * (s - s₀))) ∧
          ‖fderiv ℝ g (s, t) (0, 1) - (0, (-P.T) • reeb H (g (s, t)).2)‖ ≤
            K * Real.exp (-(μ * (s - s₀)))) →
      TendstoZeroUnif (fun q : ℝ × ℝ => v₀ q - (-P.T * q.1 + d₀, P.x (-P.T * q.2 + c₀))) →
      (∀ s > s₀, ∀ t : ℝ, dist (v (s, t)) (v₀ (s, t)) ≤ η) →
      ∃ c : ℝ × ℝ, ‖c‖ < κ ∧ ∀ q : ℝ × ℝ, s₀ + 1 ≤ q.1 →
        dist (v q) (v₀ (q + c)) ≤ K' * Real.exp (-(μ * (q.1 - s₀))) ∧
          ‖fderiv ℝ v q - fderiv ℝ (fun q' => v₀ (q' + c)) q‖ ≤
            K' * Real.exp (-(μ * (q.1 - s₀))) :=
  FiniteEnergyPlane.exists_shift_expClose_of_expDecay_fderiv_aux H hH P hP K μ hμ
