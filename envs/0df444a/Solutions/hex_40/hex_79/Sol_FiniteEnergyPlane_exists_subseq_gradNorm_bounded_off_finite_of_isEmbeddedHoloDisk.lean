-- Prove2me | solution 1 for FiniteEnergyPlane.exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-11T09:48:55.511578+00:00
-- url     : https://prove2.me/submissions/1e1f9aee-7e59-4eda-b3fb-3e22312e2486

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_36.hex_d5.Thm_FiniteEnergyPlane_exists_blowup_points_within
import Theorems.hex_b9.hex_06.Thm_FiniteEnergyPlane_jtilde_isAlmostComplexOn
import Theorems.hex_fb.hex_9b.Thm_FiniteEnergyPlane_false_of_blowup_at_boundary_scale
import Theorems.hex_94.hex_0b.Thm_FiniteEnergyPlane_exists_subseq_bounded_off_finite_of_concentration
import Theorems.hex_eb.hex_f4.Thm_FiniteEnergyPlane_exists_reebOrbit_frequently_dlambdaEnergy_ball_gt
import Theorems.hex_78.hex_4e.Thm_FiniteEnergyPlane_energy_le_diskArea
import Theorems.hex_d0.hex_43.Thm_FiniteEnergyPlane_diskArea_lt_top
import Theorems.hex_50.hex_cb.Thm_FiniteEnergyPlane_exists_period_lower_bound



/-! Child S of Q 49367b17: finitely many singular points of a sequence of normalized disks. -/

set_option autoImplicit false

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem gbqS_energy_mono {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {A B : Set ℂ} (h : A ⊆ B) :
    energy H A u ≤ energy H B u :=
  iSup₂_mono fun _ _ => lintegral_mono_set h

theorem gbqS_dlambda_mono {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) {A B : Set ℂ} (h : A ⊆ B) :
    dlambdaEnergy H A u ≤ dlambdaEnergy H B u :=
  lintegral_mono_set h

theorem gbqS_dlambda_le_energy {n : ℕ} (H : V n → ℝ) (u : ℂ → V n) (A : Set ℂ) :
    dlambdaEnergy H A u ≤ energy H A u := by
  have hadm : Admissible (fun _ : ℝ => (1 : ℝ)) :=
    ⟨contDiff_const, monotone_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  refine le_trans (le_of_eq ?_)
    (le_iSup₂ (f := fun (φ : ℝ → ℝ) (_ : Admissible φ) =>
      ∫⁻ z in A, ENNReal.ofReal (energyDensity H φ u z)) _ hadm)
  simp [dlambdaEnergy, energyDensity, dlambdaDensity]

/-- The radial retraction onto the closed unit disk. -/
noncomputable def gbqS_ret (z : ℂ) : ℂ := (((max 1 ‖z‖)⁻¹ : ℝ) : ℂ) * z

theorem gbqS_ret_continuous : Continuous gbqS_ret := by
  unfold gbqS_ret
  refine (Complex.continuous_ofReal.comp ?_).mul continuous_id
  exact (continuous_const.max continuous_norm).inv₀ fun z =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne'

theorem gbqS_ret_mem (z : ℂ) : gbqS_ret z ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, gbqS_ret, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.2 (lt_of_lt_of_le one_pos (le_max_left _ _)))]
  rw [inv_mul_le_iff₀ (lt_of_lt_of_le one_pos (le_max_left _ _)), mul_one]
  exact le_max_right _ _

theorem gbqS_ret_eq (z : ℂ) (hz : ‖z‖ ≤ 1) : gbqS_ret z = z := by
  rw [gbqS_ret, max_eq_left hz]; simp

/-- The cut-off factor, `1` on the closed disk and `0` at distance `≥ 1/k` outside. -/
noncomputable def gbqS_cut (k : ℕ) (z : ℂ) : ℝ := min 1 (max 0 (1 - (k : ℝ) * (‖z‖ - 1)))

theorem gbqS_cut_continuous (k : ℕ) : Continuous (gbqS_cut k) := by
  unfold gbqS_cut
  exact continuous_const.min (continuous_const.max
    (continuous_const.sub (continuous_const.mul (continuous_norm.sub continuous_const))))

theorem gbqS_cut_eq_one (k : ℕ) (z : ℂ) (hz : ‖z‖ ≤ 1) : gbqS_cut k z = 1 := by
  unfold gbqS_cut
  have : 0 ≤ (k : ℝ) * (1 - ‖z‖) := mul_nonneg (Nat.cast_nonneg k) (by linarith)
  rw [max_eq_right (by nlinarith), min_eq_left (by nlinarith)]

theorem gbqS_cut_nonneg (k : ℕ) (z : ℂ) : 0 ≤ gbqS_cut k z :=
  le_min zero_le_one (le_max_left _ _)

theorem gbqS_cut_le_one (k : ℕ) (z : ℂ) : gbqS_cut k z ≤ 1 := min_le_left _ _

theorem gbqS_cut_eq_zero (k : ℕ) (z : ℂ) (h : 1 ≤ (k : ℝ) * (‖z‖ - 1)) : gbqS_cut k z = 0 := by
  unfold gbqS_cut
  rw [max_eq_left (by linarith), min_eq_right zero_le_one]

theorem exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ Γ : Finset ℂ,
      (↑Γ : Set ℂ) ⊆ closedBall 0 1 ∧
      (∀ Kc : Set ℂ, IsCompact Kc → Kc ⊆ closedBall 0 1 \ ↑Γ →
        ∃ M : ℝ, ∀ j, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u (φ j)) z ≤ M) ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u (φ j)) := by
  classical
  obtain ⟨⟨ρ, hemb, -⟩, -, -, -, -, -⟩ := id he
  set Ω : Set ℂ := closedBall (0 : ℂ) 1 with hΩ
  obtain ⟨-, hprojs, haCs, -, -⟩ := jtilde_isAlmostComplexOn H hH J hJ
  have hud : UniqueDiffOn ℝ Ω :=
    uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall (0 : ℂ) one_ne_zero]; exact ⟨0, by simp⟩)
  -- data of each disk
  have hdisk : ∀ k, ContDiffOn ℝ ∞ (u k) Ω ∧ (∀ z ∈ Ω, u k z ≠ 0) ∧
      JHolomorphic.IsJHolomorphicOn (Jtilde H J) (ball 0 1) (u k) ∧
      energy H (ball 0 1) (u k) ≤ diskArea e := by
    intro k
    obtain ⟨⟨-, hsm, hne, hhol, hE, c', hbd⟩, -⟩ := hu k
    simp only [Finset.coe_empty, diff_empty] at hsm hne hhol hE
    refine ⟨hsm, hne, hhol, ?_⟩
    have hdc : IsDiskCurve H J e z₀ (closedBall 0 1) ∅ (u k) := by
      refine ⟨by simp, by simpa using hsm, by simpa using hne, by simpa using hhol,
        by simpa using hE, c k, ⟨fun t => ⟨hK₁ ((hc k).1 t).1, ((hc k).1 t).2⟩, (hc k).2⟩⟩
    have := energy_le_diskArea H hH J hJ P e z₀ he ∅ (u k) hdc (by simp)
    simpa using this
  have hFin : diskArea e < ⊤ := diskArea_lt_top e (hemb.1.of_le (by exact_mod_cast le_top))
  set T : ℝ := (diskArea e).toReal with hTdef
  have hTe : diskArea e = ENNReal.ofReal T := (ENNReal.ofReal_toReal hFin.ne).symm
  have hT0 : 0 ≤ T := ENNReal.toReal_nonneg
  obtain ⟨T₀, hT₀, hT₀P⟩ := exists_period_lower_bound H hH
  set γ : ℝ := T₀ / 2 with hγdef
  have hγ : 0 < γ := by positivity
  -- the gradient computed within the closed disk
  set G : ℕ → ℂ → ℝ := fun k x => ‖fderivWithin ℝ (fun z => aCoord H (u k z)) Ω x‖ +
    ‖fderivWithin ℝ (fun z => proj H (u k z)) Ω x‖ with hGdef
  have hGc : ∀ k, ContinuousOn (G k) Ω := fun k =>
    ((haCs.comp (hdisk k).1 (fun z hz => (hdisk k).2.1 z hz)).continuousOn_fderivWithin hud
      (by simp)).norm.add
      ((hprojs.comp (hdisk k).1 (fun z hz => (hdisk k).2.1 z hz)).continuousOn_fderivWithin hud
        (by simp)).norm
  have hG0 : ∀ k x, 0 ≤ G k x := fun k x => add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hGeq : ∀ k, ∀ x ∈ ball (0 : ℂ) 1, G k x = gradNorm H (u k) x := by
    intro k x hx
    have hn : Ω ∈ 𝓝 x := Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall
    simp only [hGdef, gradNorm, fderivWithin_of_mem_nhds hn]
  -- the data for the selection lemma
  set g : ℕ → ℂ → ℝ := fun k z => G k (gbqS_ret z) * gbqS_cut k z with hgdef
  have hgc : ∀ k, Continuous (g k) := fun k =>
    ((hGc k).comp_continuous gbqS_ret_continuous gbqS_ret_mem).mul (gbqS_cut_continuous k)
  have hgΩ : ∀ k, ∀ z ∈ Ω, g k z = G k z := by
    intro k z hz
    have hz' : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
    simp only [hgdef, gbqS_ret_eq z hz', gbqS_cut_eq_one k z hz', mul_one]
  have hgG : ∀ k z, g k z ≤ G k (gbqS_ret z) := fun k z =>
    mul_le_of_le_one_right (hG0 _ _) (gbqS_cut_le_one k z)
  set f : ℕ → ℂ → ℝ≥0∞ := fun k => (ball (0 : ℂ) 1).indicator
    (fun z => ENNReal.ofReal (dlambdaDensity H (u k) z)) with hfdef
  have hfball : ∀ k (z : ℂ) (δ : ℝ), ∫⁻ w in ball z δ, f k w =
      dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u k) := by
    intro k z δ
    simp only [hfdef, dlambdaEnergy]
    rw [setLIntegral_indicator measurableSet_ball]
  have hftot : ∀ k, ∫⁻ z, f k z ≤ ENNReal.ofReal T := by
    intro k
    simp only [hfdef]
    rw [lintegral_indicator measurableSet_ball]
    exact (gbqS_dlambda_le_energy H (u k) _).trans ((hdisk k).2.2.2.trans hTe.le)
  -- the concentration hypothesis
  have hQ : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ (ζ : ℕ → ℂ) (z : ℂ), Tendsto ζ atTop (𝓝 z) →
      Tendsto (fun k => g (ψ k) (ζ k)) atTop atTop →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < ∫⁻ w in ball z δ, f (ψ (φ j)) w := by
    intro ψ hψ ζ z hζz hblow
    have hψt : Tendsto ψ atTop atTop := hψ.tendsto_atTop
    -- `z` lies in the closed disk
    have hz1 : ‖z‖ ≤ 1 := by
      by_contra hz
      push_neg at hz
      set d : ℝ := (‖z‖ - 1) / 2 with hd
      have hdpos : 0 < d := by linarith
      have h1 : ∀ᶠ k in atTop, 1 + d < ‖ζ k‖ :=
        hζz.norm.eventually (lt_mem_nhds (by linarith))
      have h2 : ∀ᶠ k in atTop, 1 / d ≤ (ψ k : ℝ) :=
        (tendsto_natCast_atTop_atTop.comp hψt).eventually_ge_atTop _
      obtain ⟨k, hk1, hk2, hk3⟩ := (h1.and (h2.and (hblow.eventually_gt_atTop 0))).exists
      have hcut : gbqS_cut (ψ k) (ζ k) = 0 := by
        apply gbqS_cut_eq_zero
        have : 1 ≤ (ψ k : ℝ) * d := by rwa [div_le_iff₀ hdpos] at hk2
        nlinarith [Nat.cast_nonneg (α := ℝ) (ψ k)]
      simp only [hgdef, hcut, mul_zero] at hk3
      exact lt_irrefl _ hk3
    have hzΩ : z ∈ Ω := mem_closedBall_zero_iff.2 hz1
    -- the retracted points
    set y : ℕ → ℂ := fun k => gbqS_ret (ζ k) with hydef
    have hyz : Tendsto y atTop (𝓝 z) := by
      have := (gbqS_ret_continuous.tendsto z).comp hζz
      rwa [Function.comp_def, gbqS_ret_eq z hz1] at this
    have hGblow : Tendsto (fun k => G (ψ k) (y k)) atTop atTop :=
      tendsto_atTop_mono (fun k => hgG _ _) hblow
    obtain ⟨N, hN⟩ := (hGblow.eventually_gt_atTop 0).exists_forall_of_atTop
    -- shifted sequences
    set ψ' : ℕ → ℕ := fun k => ψ (k + N) with hψ'
    have hψ'm : StrictMono ψ' := hψ.comp (strictMono_id.add_const N)
    set y' : ℕ → ℂ := fun k => y (k + N) with hy'
    have hy'z : Tendsto y' atTop (𝓝 z) := hyz.comp (tendsto_add_atTop_nat N)
    have hy'Ω : ∀ k, y' k ∈ Ω := fun k => gbqS_ret_mem _
    have hpos : ∀ k, 0 < G (ψ' k) (y' k) := fun k => hN (k + N) (Nat.le_add_left _ _)
    have hblow' : Tendsto (fun k => G (ψ' k) (y' k)) atTop atTop :=
      hGblow.comp (tendsto_add_atTop_nat N)
    -- Hofer's lemma on the closed disk
    have hFc : ∀ k : ℕ, IsClosed ((fun _ : ℕ => Ω) k) := fun _ => isClosed_closedBall
    have hgc' : ∀ k, ContinuousOn ((fun k => G (ψ' k)) k)
        (closedBall (y' k) 1 ∩ (fun _ : ℕ => Ω) k) := fun k =>
      (hGc (ψ' k)).mono Set.inter_subset_right
    obtain ⟨ξ, ε, hε, hε0, hεR, hyξ, hRpos, hξΩ, -, hdbl⟩ :=
      exists_blowup_points_within (fun k => G (ψ' k)) (fun _ => Ω) y' 1 one_pos hFc hy'Ω hgc'
        (fun k w => hG0 _ _) hpos hblow'
    set R : ℕ → ℝ := fun k => G (ψ' k) (ξ k) with hRdef
    have hξz : Tendsto ξ atTop (𝓝 z) := by
      have h1 : Tendsto (fun k => y' k - ξ k) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 hyξ
      simpa using hy'z.sub h1
    have hloc : ∀ k, ∀ w ∈ ball (0 : ℂ) 1, ‖w - ξ k‖ ≤ ε k →
        gradNorm H (u (ψ' k)) w ≤ 2 * R k := by
      intro k w hw hwd
      rw [← hGeq _ w hw]
      exact hdbl k w ⟨by rw [mem_closedBall, dist_eq_norm]; exact hwd, ball_subset_closedBall hw⟩
    have hcont : ∀ k, ∃ δ > 0, ∀ w ∈ Ω, dist w (ξ k) < δ → R k / 2 < G (ψ' k) w := by
      intro k
      obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hGc (ψ' k) _ (hξΩ k)) (R k / 2)
        (by have := hRpos k; simp only [hRdef] at this ⊢; linarith)
      refine ⟨δ, hδ, fun w hw hwd => ?_⟩
      have := h hw hwd
      rw [Real.dist_eq, abs_lt] at this
      simp only [hRdef] at this ⊢
      linarith [this.1]
    choose δc hδc hδG using hcont
    set η : ℕ → ℝ := fun k => min (min (δc k / 2) (1 / R k)) (min 1 (ε k)) with hη
    have hηpos : ∀ k, 0 < η k := fun k =>
      lt_min (lt_min (by linarith [hδc k]) (one_div_pos.2 (hRpos k))) (lt_min one_pos (hε k))
    have hη1 : ∀ k, η k ≤ 1 := fun k => (min_le_right _ _).trans (min_le_left _ _)
    have hηε : ∀ k, η k ≤ ε k := fun k => (min_le_right _ _).trans (min_le_right _ _)
    set p : ℕ → ℂ := fun k => ((1 - η k : ℝ) : ℂ) * ξ k with hpdef
    have hξn : ∀ k, ‖ξ k‖ ≤ 1 := fun k => mem_closedBall_zero_iff.1 (hξΩ k)
    have hpξ : ∀ k, ‖p k - ξ k‖ ≤ η k := by
      intro k
      have : p k - ξ k = ((-η k : ℝ) : ℂ) * ξ k := by
        simp only [hpdef]; push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (hηpos k)]
      exact mul_le_of_le_one_right (hηpos k).le (hξn k)
    have hpb : ∀ k, p k ∈ ball (0 : ℂ) 1 := by
      intro k
      rw [mem_ball_zero_iff, hpdef]
      simp only
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hη1 k])]
      calc (1 - η k) * ‖ξ k‖ ≤ (1 - η k) * 1 :=
            mul_le_mul_of_nonneg_left (hξn k) (by linarith [hη1 k])
        _ < 1 := by linarith [hηpos k]
    have hp : ∀ k, p k ∈ ball (0 : ℂ) 1 ∧ ‖p k - ξ k‖ * R k ≤ 1 := by
      intro k
      refine ⟨hpb k, ?_⟩
      have h1 : η k ≤ 1 / R k := (min_le_left _ _).trans (min_le_right _ _)
      have hR := hRpos k
      calc ‖p k - ξ k‖ * R k ≤ η k * R k := mul_le_mul_of_nonneg_right (hpξ k) hR.le
        _ ≤ 1 / R k * R k := mul_le_mul_of_nonneg_right h1 hR.le
        _ = 1 := by rw [one_div, inv_mul_cancel₀ hR.ne']
    have hpR : ∀ k, R k ≤ 2 * gradNorm H (u (ψ' k)) (p k) := by
      intro k
      rw [← hGeq _ _ (hpb k)]
      have hd : dist (p k) (ξ k) < δc k := by
        rw [dist_eq_norm]
        have h2 : η k ≤ δc k / 2 := (min_le_left _ _).trans (min_le_left _ _)
        linarith [hpξ k, hδc k]
      have := hδG k (p k) (ball_subset_closedBall (hpb k)) hd
      linarith
    have hpgr : ∀ k, gradNorm H (u (ψ' k)) (p k) ≤ 2 * R k :=
      fun k => hloc k _ (hpb k) ((hpξ k).trans (hηε k))
    by_cases hcase : ∃ D : ℝ, ∃ᶠ k in atTop, (1 - ‖ξ k‖) * R k ≤ D
    · -- bounded boundary scale: impossible
      exfalso
      obtain ⟨D, hD⟩ := hcase
      obtain ⟨φ, hφ, hφD⟩ := Filter.extraction_of_frequently_atTop hD
      have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
      exact false_of_blowup_at_boundary_scale H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃
        h₁₂ h₂₃ h₁₃ (fun j => u (ψ' (φ j))) (fun j => c (ψ' (φ j))) (fun j => hu _)
        (fun j => hc _) (fun j => hc₁ _) (fun j => hc₂ _) (fun j => hc₃ _) (fun j => ξ (φ j))
        (fun j => hξΩ (φ j)) (fun j => R (φ j)) (fun j => ε (φ j)) (fun j => hε (φ j))
        (hε0.comp hφt) (hεR.comp hφt) (fun j => hloc (φ j)) (fun j => p (φ j))
        (fun j => hp (φ j)) (fun j => hpR (φ j)) D hφD
    · -- interior scale: a bubble
      push_neg at hcase
      have hint : Tendsto (fun k => (1 - ‖ξ k‖) * R k) atTop atTop :=
        tendsto_atTop.2 fun D => (hcase D).mono fun k hk => hk.le
      set s : ℕ → ℝ := fun k => min (ε k) (1 - ‖ξ k‖) with hsdef
      have hsR : Tendsto (fun k => s k * R k) atTop atTop := by
        refine tendsto_atTop.2 fun b => ?_
        filter_upwards [hεR.eventually_ge_atTop b, hint.eventually_ge_atTop b] with k h1 h2
        have hR := hRpos k
        simp only [hsdef]
        rw [min_mul_of_nonneg _ _ hR.le]
        exact le_min h1 h2
      obtain ⟨N₂, hN₂⟩ := ((hsR.eventually_ge_atTop 2).and
        (hε0.eventually (ge_mem_nhds one_pos))).exists_forall_of_atTop
      have hspos : ∀ k, N₂ ≤ k → 0 < s k := by
        intro k hk
        have h := (hN₂ k hk).1
        by_contra hs; push_neg at hs
        have : s k * R k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs (hRpos k).le
        linarith
      have hs1 : ∀ k, N₂ ≤ k → s k ≤ 1 := fun k hk => (min_le_left _ _).trans (hN₂ k hk).2
      have hsball : ∀ k, N₂ ≤ k → ball (ξ k) (s k) ⊆ ball (0 : ℂ) 1 := by
        intro k _ w hw
        rw [mem_ball, dist_eq_norm] at hw
        rw [mem_ball_zero_iff]
        have h1 : s k ≤ 1 - ‖ξ k‖ := min_le_right _ _
        calc ‖w‖ = ‖(w - ξ k) + ξ k‖ := by rw [sub_add_cancel]
          _ ≤ ‖w - ξ k‖ + ‖ξ k‖ := norm_add_le _ _
          _ < 1 := by linarith
      -- the bubble
      have hcurve : ∀ k, IsFiniteEnergyCurve H J (ball (ξ (k + N₂)) (s (k + N₂)))
          (u (ψ' (k + N₂))) := by
        intro k
        have hsub := hsball (k + N₂) (Nat.le_add_left _ _)
        obtain ⟨hsm, hne, hhol, hE⟩ := hdisk (ψ' (k + N₂))
        refine ⟨hsm.mono (hsub.trans ball_subset_closedBall),
          fun w hw => hne w (ball_subset_closedBall (hsub hw)), fun w hw => hhol w (hsub hw),
          lt_of_le_of_lt ((gbqS_energy_mono H _ hsub).trans hE) hFin⟩
      have hCb : ∀ k, energy H (ball (ξ (k + N₂)) (s (k + N₂))) (u (ψ' (k + N₂))) ≤
          ENNReal.ofReal T := fun k =>
        (gbqS_energy_mono H _ (hsball _ (Nat.le_add_left _ _))).trans
          ((hdisk _).2.2.2.trans hTe.le)
      have hpin : ∀ k, p (k + N₂) ∈ ball (ξ (k + N₂)) (s (k + N₂)) := by
        intro k
        have hk := hN₂ (k + N₂) (Nat.le_add_left _ _)
        have hR := hRpos (k + N₂)
        rw [mem_ball, dist_eq_norm]
        have h1 : ‖p (k + N₂) - ξ (k + N₂)‖ * R (k + N₂) ≤ 1 := (hp _).2
        by_contra hge; push_neg at hge
        have : s (k + N₂) * R (k + N₂) ≤ ‖p (k + N₂) - ξ (k + N₂)‖ * R (k + N₂) :=
          mul_le_mul_of_nonneg_right hge hR.le
        linarith [hk.1]
      have hbl : Tendsto (fun k => s (k + N₂) * gradNorm H (u (ψ' (k + N₂))) (p (k + N₂)))
          atTop atTop := by
        have h2 : Tendsto (fun k => s (k + N₂) * R (k + N₂) / 2) atTop atTop :=
          (hsR.comp (tendsto_add_atTop_nat N₂)).atTop_div_const (by norm_num)
        refine tendsto_atTop_mono (fun k => ?_) h2
        have hs := hspos (k + N₂) (Nat.le_add_left _ _)
        have := mul_le_mul_of_nonneg_left (hpR (k + N₂)) hs.le
        linarith
      have hBd : ∃ B : ℝ, ∀ k, ‖p (k + N₂) - ξ (k + N₂)‖ *
          gradNorm H (u (ψ' (k + N₂))) (p (k + N₂)) ≤ B := by
        refine ⟨2, fun k => ?_⟩
        have hR := hRpos (k + N₂)
        have h1 := (hp (k + N₂)).2
        have h2 := hpgr (k + N₂)
        calc ‖p (k + N₂) - ξ (k + N₂)‖ * gradNorm H (u (ψ' (k + N₂))) (p (k + N₂))
            ≤ ‖p (k + N₂) - ξ (k + N₂)‖ * (2 * R (k + N₂)) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
          _ = 2 * (‖p (k + N₂) - ξ (k + N₂)‖ * R (k + N₂)) := by ring
          _ ≤ 2 * 1 := by linarith
          _ = 2 := by norm_num
      obtain ⟨Q, -, hQf⟩ := exists_reebOrbit_frequently_dlambdaEnergy_ball_gt H hH J hJ
        (fun k => u (ψ' (k + N₂))) (fun k => ξ (k + N₂)) (fun k => s (k + N₂))
        (fun k => hspos _ (Nat.le_add_left _ _)) (fun k => hs1 _ (Nat.le_add_left _ _))
        hcurve T hCb (fun k => p (k + N₂)) hpin hbl hBd
      have hQT : T₀ ≤ Q.T := hT₀P Q
      have hfr : ∀ j : ℕ, ∃ᶠ k in atTop, ENNReal.ofReal γ <
          dlambdaEnergy H (ball (ξ (k + N₂)) (s (k + N₂)) ∩ ball (ξ (k + N₂)) (1 / ((j : ℝ) + 1)))
            (u (ψ' (k + N₂))) := by
        intro j
        refine (hQf (T₀ / 2) (half_pos hT₀) (1 / ((j : ℝ) + 1)) (by positivity)).mono fun k hk => ?_
        refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hk
        simp only [hγdef]; linarith
      obtain ⟨φ, hφ, hφP⟩ := Filter.extraction_forall_of_frequently hfr
      refine ⟨fun j => φ j + N₂ + N, ?_, fun δ hδ => ?_⟩
      · exact fun a b hab => by simp only; have := hφ hab; omega
      have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
      have hξφ : Tendsto (fun j => ξ (φ j + N₂)) atTop (𝓝 z) :=
        hξz.comp ((tendsto_add_atTop_nat N₂).comp hφt)
      have h1 : ∀ᶠ j in atTop, dist (ξ (φ j + N₂)) z < δ / 2 :=
        (Metric.tendsto_nhds.1 hξφ) _ (by linarith)
      have h2 : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) < δ / 2 :=
        tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by linarith))
      filter_upwards [h1, h2] with j hj1 hj2
      have hsub : ball (ξ (φ j + N₂)) (s (φ j + N₂)) ∩ ball (ξ (φ j + N₂)) (1 / ((j : ℝ) + 1)) ⊆
          ball 0 1 ∩ ball z δ := by
        intro w hw
        refine ⟨hsball _ (Nat.le_add_left _ _) hw.1, ?_⟩
        have := hw.2
        rw [mem_ball] at this ⊢
        calc dist w z ≤ dist w (ξ (φ j + N₂)) + dist (ξ (φ j + N₂)) z := dist_triangle _ _ _
          _ < δ := by linarith
      rw [hfball]
      have hidx : ψ (φ j + N₂ + N) = ψ' (φ j + N₂) := rfl
      rw [hidx]
      exact lt_of_lt_of_le (hφP j) (gbqS_dlambda_mono H _ hsub)
  -- the selection
  obtain ⟨φ, hφ, Γ, -, hbdd, hΓ⟩ :=
    exists_subseq_bounded_off_finite_of_concentration g hgc f T γ hγ hT0 hftot hQ
  refine ⟨φ, hφ, γ, hγ, Γ, ?_, ?_, ?_⟩
  · intro z hz
    by_contra hzn
    rw [mem_closedBall_zero_iff, not_le] at hzn
    obtain ⟨j, hj⟩ := ((hΓ z hz).2 (‖z‖ - 1) (by linarith)).exists
    rw [hfball] at hj
    have hempty : ball (0 : ℂ) 1 ∩ ball z (‖z‖ - 1) = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_ball, dist_zero_right, mem_empty_iff_false, iff_false, not_and]
      intro hw hwz
      have := norm_sub_norm_le z w
      rw [dist_eq_norm, norm_sub_rev] at hwz
      linarith
    rw [hempty] at hj
    simp [dlambdaEnergy] at hj
  · intro Kc hKc hsub
    obtain ⟨M, hM⟩ := hbdd Kc (fun w hw => (hsub hw).2) hKc
    refine ⟨M, fun j w hw => ?_⟩
    rw [← hGeq _ w hw.2, ← hgΩ _ w (hsub hw.1).1]
    exact hM j w hw.1
  · intro z hz δ hδ
    filter_upwards [(hΓ z hz).2 δ hδ] with j hj
    rwa [hfball] at hj

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H)
    (J : V 1 → V 1 →L[ℝ] V 1) (hJ : IsCompatibleXiStructure H J)
    (P : ReebOrbit H) (e : ℂ → V 1) (z₀ : ℂ) (he : IsSpecialSpanningDisk H P e z₀)
    (K : Set ℂ) (hK : IsCompact K) (hK₁ : K ⊆ closedBall 0 1) (hK₀ : z₀ ∉ K)
    (q₁ q₂ q₃ : ℂ) (hq₁ : q₁ ∈ sphere (0 : ℂ) 1) (hq₂ : q₂ ∈ sphere (0 : ℂ) 1)
    (hq₃ : q₃ ∈ sphere (0 : ℂ) 1) (h₁₂ : q₁ ≠ q₂) (h₂₃ : q₂ ≠ q₃) (h₁₃ : q₁ ≠ q₃)
    (u : ℕ → ℂ → V 1) (c : ℕ → ℝ → ℂ) (hu : ∀ k, IsEmbeddedHoloDisk H J e z₀ K (u k))
    (hc : ∀ k, HasDiskBoundary e z₀ K (u k) (c k)) (hc₁ : ∀ k, SameLeaf e (c k 0) q₁)
    (hc₂ : ∀ k, SameLeaf e (c k (1 / 4)) q₂) (hc₃ : ∀ k, SameLeaf e (c k (1 / 2)) q₃) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ Γ : Finset ℂ,
      (↑Γ : Set ℂ) ⊆ closedBall 0 1 ∧
      (∀ Kc : Set ℂ, IsCompact Kc → Kc ⊆ closedBall 0 1 \ ↑Γ →
        ∃ M : ℝ, ∀ j, ∀ z ∈ Kc ∩ ball (0 : ℂ) 1, gradNorm H (u (φ j)) z ≤ M) ∧
      ∀ z ∈ Γ, ∀ δ > 0, ∀ᶠ j in atTop,
        ENNReal.ofReal γ < dlambdaEnergy H (ball 0 1 ∩ ball z δ) (u (φ j)) :=
  exists_subseq_gradNorm_bounded_off_finite_of_isEmbeddedHoloDisk_aux H hH J hJ P e z₀ he K hK hK₁ hK₀ q₁ q₂ q₃ hq₁ hq₂ hq₃ h₁₂ h₂₃ h₁₃ u c hu hc hc₁ hc₂ hc₃
