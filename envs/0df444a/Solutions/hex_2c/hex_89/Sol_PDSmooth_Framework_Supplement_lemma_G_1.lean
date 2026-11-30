-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.lemma_G_1
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:32:45.452778+00:00
-- url     : https://prove2.me/submissions/bd690f57-e708-49e0-a44f-3eb8fbcf5372

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem
import Definitions.hex_f6.hex_1f.Def_PDSmooth_Framework_Supplement_FOA
import Definitions.hex_10.hex_20.Def_PDSmooth_Framework_Supplement_Alg2

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

/-- Lemma G.1, p. 40: for a run of Algorithm 2 whose oracle outputs `(ĥ_t, ĝ_t)` are
`(δ_t, L̄)`-FOAs of `h` at `u_t`, if `α₀ = 1` and `(A_tμ + L̄)A_{t+1} ≥ L̄α²_{t+1}` for all `t` (G.3),
then `ψ*_t ≥ A_t P(z_t) − E_t` for all `t` (G.4), where `ψ*_t = min_{x ∈ U} ψ_t(x)`; the bound is stated
against every `x ∈ U`. -/
theorem solution {UU : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    (Lbar : ℝ) (α δ hhat : ℕ → ℝ) (ghat s : ℕ → UU →L[ℝ] ℝ) (u ubar z w : ℕ → UU)
    (hrun : IsAlg2Run U Wo ζ ω μ Lh Lbar α δ hhat ghat s u ubar z w)
    (hfoa : ∀ t, IsFOA h U (δ t) Lbar (u t) (hhat t) (ghat t))
    (hα0 : α 0 = 1)
    (hG3 : ∀ t, Lbar * α (t + 1) ^ 2 ≤ (accW α t * μ + Lbar) * accW α (t + 1)) :
    ∀ t : ℕ, ∀ x ∈ U,
      accW α t * Pobj h ζ ω μ (z t) - errE α δ t ≤ psiEst ζ ω μ Lbar α hhat ghat u t x := by
        have deriv_lim : ∀ (p d : UU), DifferentiableAt ℝ ω p →
            Filter.Tendsto (fun r : ℝ => (ω (p + r • d) - ω p) / r) (nhdsWithin 0 (Set.Ioi 0))
              (nhds (fderiv ℝ ω p d)) := by
          intro p d hp
          have hline : HasDerivAt (fun r : ℝ => p + r • d) d 0 := by
            simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add p
          have hcomp : HasDerivAt (fun r : ℝ => ω (p + r • d)) (fderiv ℝ ω p d) 0 := by
            exact HasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hp.hasFDerivAt hline (by simp)
          have := (hasDerivAt_iff_tendsto_slope.mp hcomp).mono_left
            (nhdsWithin_mono _ (fun r (hr : r ∈ Set.Ioi (0:ℝ)) => ne_of_gt hr))
          refine this.congr (fun r => ?_)
          rw [slope_def_field]; simp
        have strong : ∀ p ∈ U ∩ Wo, ∀ x ∈ U, (1/2 : ℝ) * ‖x - p‖ ^ 2 ≤ bregman ω x p := by
          intro p hp x hx
          have hdiff := hS.ω_diff p hp.2
          have hT := (deriv_lim p (x - p) hdiff).sub
            ((Filter.tendsto_id.mono_left nhdsWithin_le_nhds).mul_const ((1/2:ℝ) * ‖x - p‖ ^ 2))
          simp only [id, zero_mul, sub_zero] at hT
          have hle : fderiv ℝ ω p (x - p) ≤ ω x - ω p - (1/2:ℝ) * ‖x - p‖ ^ 2 := by
            refine le_of_tendsto hT ?_
            filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
            obtain ⟨hr0, hr1⟩ := hr
            have key := hS.ω_strong.2 hp.1 hx (show (0:ℝ) ≤ 1 - r by linarith) hr0.le (show (1 - r) + r = 1 by ring)
            have heq : (1 - r) • p + r • x = p + r • (x - p) := by
              rw [smul_sub, sub_smul, one_smul]; abel
            rw [heq] at key
            simp only [smul_eq_mul] at key
            have hn : ‖p - x‖ = ‖x - p‖ := norm_sub_rev _ _
            rw [hn] at key
            rw [div_sub' (ne_of_gt hr0), div_le_iff₀ hr0]
            nlinarith [sq_nonneg ‖x - p‖]
          unfold bregman; linarith
        have three : ∀ (g : UU → ℝ) (c : ℝ) (p : UU), ConvexOn ℝ U g → p ∈ U ∩ Wo →
            (∀ x ∈ U, g p + c * ω p ≤ g x + c * ω x) →
            ∀ x ∈ U, g p + c * ω p + c * bregman ω x p ≤ g x + c * ω x := by
          intro g c p hg hp hmin x hx
          have hdiff := hS.ω_diff p hp.2
          have hT := (deriv_lim p (x - p) hdiff).const_mul c
          have hle : g p - g x ≤ c * fderiv ℝ ω p (x - p) := by
            refine ge_of_tendsto hT ?_
            filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with r hr
            obtain ⟨hr0, hr1⟩ := hr
            have heq : (1 - r) • p + r • x = p + r • (x - p) := by
              rw [smul_sub, sub_smul, one_smul]; abel
            have hq : p + r • (x - p) ∈ U := by
              rw [← heq]; exact hS.U_convex hp.1 hx (by linarith) hr0.le (by ring)
            have key := hg.2 hp.1 hx (show (0:ℝ) ≤ 1 - r by linarith) hr0.le (show (1 - r) + r = 1 by ring)
            rw [heq] at key
            simp only [smul_eq_mul] at key
            have hm := hmin _ hq
            rw [mul_div_assoc', le_div_iff₀ hr0]
            nlinarith
          unfold bregman; linarith
        have hA_succ : ∀ t, accW α (t+1) = accW α t + α (t+1) := by
          intro t; unfold accW; rw [Finset.sum_range_succ]
        have hA0 : accW α 0 = 1 := by simp [accW, hα0]
        have hA_pos : ∀ t, 0 < accW α t := fun t =>
          Finset.sum_pos (fun i _ => hrun.α_pos i) ⟨0, by simp⟩
        have hE_succ : ∀ t, errE α δ (t+1) = errE α δ t + accW α (t+1) * δ (t+1) := by
          intro t; unfold errE; rw [Finset.sum_range_succ]
        have hE0 : errE α δ 0 = δ 0 := by simp [errE, hA0]
        have hs : ∀ t, s t = ∑ i ∈ Finset.range (t+1), α i • ghat i := by
          intro t
          induction t with
          | zero => simp [hrun.s_zero, hα0]
          | succ n ih => rw [hrun.s_succ n, ih, Finset.sum_range_succ (n := n + 1)]
        have hpsi_succ : ∀ t x, psiEst ζ ω μ Lbar α hhat ghat u (t+1) x
            = psiEst ζ ω μ Lbar α hhat ghat u t x
              + α (t+1) * (hhat (t+1) + ghat (t+1) (x - u (t+1)) + ζ x + μ * ω x) := by
          intro t x; unfold psiEst; rw [Finset.sum_range_succ]; ring
        have hpsi_form : ∀ t x, psiEst ζ ω μ Lbar α hhat ghat u t x
            = (∑ i ∈ Finset.range (t+1), α i * (hhat i - ghat i (u i))) + s t x
              + accW α t * (ζ x + μ * ω x) + Lbar * bregman ω x (u 0) := by
          intro t x
          unfold psiEst accW
          rw [hs t, ContinuousLinearMap.sum_apply, Finset.sum_mul, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl (fun i _ => ?_)
          simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, map_sub]
          ring
        have main : ∀ t, z t ∈ U ∧ ∀ x ∈ U,
            accW α t * Pobj h ζ ω μ (z t) - errE α δ t ≤ psiEst ζ ω μ Lbar α hhat ghat u t x := by
          intro t
          induction t with
          | zero =>
            obtain ⟨hz0, hz0min⟩ := hrun.z_zero
            refine ⟨hz0.1, fun x hx => ?_⟩
            rw [hA0, hE0]
            have hm := hz0min x hx
            rw [hrun.s_zero] at hm
            have hst := strong (u 0) hrun.u0_mem (z 0) hz0.1
            have hup := (hfoa 0 (z 0) hz0.1).2
            have hpr := mul_le_mul_of_nonneg_left hst hrun.Lbar_pos.le
            unfold psiEst Pobj
            simp only [zero_add, Finset.range_one, Finset.sum_singleton, hα0, one_mul, map_sub] at hup hm ⊢
            linarith
          | succ t ih =>
            obtain ⟨hzU, IH⟩ := ih
            obtain ⟨hubU, hubmin⟩ := hrun.ubar_succ t
            obtain ⟨hwU, hwmin⟩ := hrun.w_succ t
            have hA := hA_pos t
            have hA' := hA_pos (t+1)
            have ha := hrun.α_pos (t+1)
            have hτ : accW α (t+1) * avgW α (t+1) = α (t+1) := by
              unfold avgW; field_simp
            have hτ1 : accW α (t+1) * (1 - avgW α (t+1)) = accW α t := by
              rw [mul_sub, hτ, hA_succ]; ring
            have hτ0 : 0 ≤ avgW α (t+1) := div_nonneg ha.le hA'.le
            have hτle : avgW α (t+1) ≤ 1 := by
              unfold avgW; rw [div_le_one hA', hA_succ]; linarith
            have hz'U : z (t+1) ∈ U := by
              rw [hrun.z_succ t]
              exact hS.U_convex hzU hwU.1 (by linarith) hτ0 (by ring)
            have hdz : z (t+1) - u (t+1) = avgW α (t+1) • (w (t+1) - ubar (t+1)) := by
              rw [hrun.z_succ t, hrun.u_succ t, smul_sub]; abel
            refine ⟨hz'U, fun x hx => ?_⟩
            -- three point inequality for ψ_t at ū_{t+1}
            have hconv : ConvexOn ℝ U (fun y => (∑ i ∈ Finset.range (t+1), α i * (hhat i - ghat i (u i)))
                + s t y + accW α t * ζ y - Lbar * ω (u 0) - Lbar * fderiv ℝ ω (u 0) (y - u 0)) := by
              refine ⟨hS.U_convex, fun y hy y' hy' a b ha hb hab => ?_⟩
              have hζ := hS.ζ_convex.2 hy hy' ha hb hab
              have e1 : a • y + b • y' - u 0 = a • (y - u 0) + b • (y' - u 0) := by
                rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
              have hζ' := mul_le_mul_of_nonneg_left hζ hA.le
              simp only [smul_eq_mul] at hζ' ⊢
              rw [e1]
              simp only [map_add, map_smul, smul_eq_mul]
              obtain rfl : b = 1 - a := by linarith
              nlinarith
            have h1 := three (fun y => psiEst ζ ω μ Lbar α hhat ghat u t y
                - (accW α t * μ + Lbar) * ω y) (accW α t * μ + Lbar) (ubar (t+1))
              (by
                refine hconv.congr (fun y _ => ?_)
                simp only [hpsi_form t y, bregman]
                ring)
              hubU (by
                intro y hy
                simp only [sub_add_cancel]
                rw [hpsi_form, hpsi_form]
                have := hubmin y hy
                linarith) x hx
            simp only [sub_add_cancel] at h1
            have h2 := IH (ubar (t+1)) hubU.1
            have h3 := (hfoa (t+1) (z t) hzU).1
            have h4 := hwmin x hx
            have h5 := strong (ubar (t+1)) hubU (w (t+1)) hwU.1
            have h6ζ := hS.ζ_convex.2 hzU hwU.1 (show (0:ℝ) ≤ 1 - avgW α (t+1) by linarith) hτ0
              (show 1 - avgW α (t+1) + avgW α (t+1) = 1 by ring)
            have h6ω := (hS.ω_strong.convexOn (fun r => by positivity)).2 hzU hwU.1
              (show (0:ℝ) ≤ 1 - avgW α (t+1) by linarith) hτ0
              (show 1 - avgW α (t+1) + avgW α (t+1) = 1 by ring)
            rw [← hrun.z_succ t] at h6ζ h6ω
            simp only [smul_eq_mul] at h6ζ h6ω
            have h7 := (hfoa (t+1) (z (t+1)) hz'U).2
            rw [hdz, map_smul, norm_smul, Real.norm_of_nonneg hτ0, map_sub, smul_eq_mul] at h7
            have hGu : ghat (t+1) (u (t+1)) = (1 - avgW α (t+1)) * ghat (t+1) (z t)
                + avgW α (t+1) * ghat (t+1) (ubar (t+1)) := by
              rw [hrun.u_succ t, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
            rw [map_sub] at h3
            have h9 : accW α (t+1) * avgW α (t+1) ^ 2 * Lbar ≤ accW α t * μ + Lbar := by
              have := hG3 t
              have e : accW α (t+1) * avgW α (t+1) ^ 2 * Lbar
                  = Lbar * α (t+1) ^ 2 / accW α (t+1) := by
                rw [← hτ]; field_simp
              rw [e, div_le_iff₀ hA']; linarith
            rw [hpsi_succ, hE_succ]
            unfold Pobj at h2 ⊢
            rw [map_sub]
            -- name things
            set A := accW α t
            set A' := accW α (t+1)
            set a := α (t+1)
            set τ := avgW α (t+1)
            set c := A * μ + Lbar
            set N := ‖w (t+1) - ubar (t+1)‖
            have hN := sq_nonneg N
            have p7 := mul_le_mul_of_nonneg_left h7 hA'.le
            have p6ζ := mul_le_mul_of_nonneg_left h6ζ hA'.le
            have p6ω := mul_le_mul_of_nonneg_left h6ω (mul_nonneg hA'.le hS.μ_nonneg)
            have p3 := mul_le_mul_of_nonneg_left h3 hA.le
            have p5 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ c from add_nonneg (mul_nonneg hA.le hS.μ_nonneg) hrun.Lbar_pos.le)
            have p9 := mul_le_mul_of_nonneg_right h9 (show 0 ≤ N ^ 2 / 2 by positivity)
            have e1 : A' * (τ * (ghat (t+1) (w (t+1)) - ghat (t+1) (ubar (t+1))))
                = a * ghat (t+1) (w (t+1)) - a * ghat (t+1) (ubar (t+1)) := by
              linear_combination (ghat (t+1) (w (t+1)) - ghat (t+1) (ubar (t+1))) * hτ
            have e2 : A' * ((1 - τ) * ζ (z t) + τ * ζ (w (t+1))) = A * ζ (z t) + a * ζ (w (t+1)) := by
              linear_combination ζ (z t) * hτ1 + ζ (w (t+1)) * hτ
            have e3 : A' * μ * ((1 - τ) * ω (z t) + τ * ω (w (t+1)))
                = μ * (A * ω (z t)) + μ * (a * ω (w (t+1))) := by
              linear_combination μ * ω (z t) * hτ1 + μ * ω (w (t+1)) * hτ
            have e4 : A' * ghat (t+1) (u (t+1))
                = A * ghat (t+1) (z t) + a * ghat (t+1) (ubar (t+1)) := by
              rw [hGu]; linear_combination ghat (t+1) (z t) * hτ1 + ghat (t+1) (ubar (t+1)) * hτ
            have hA'eq : A' = A + a := hA_succ t
            have e5 : A' * (Lbar / 2 * (τ * N) ^ 2) = A' * τ ^ 2 * Lbar * (N ^ 2 / 2) := by ring
            have e6 : A * ghat (t+1) (u (t+1)) + a * ghat (t+1) (u (t+1))
                = A * ghat (t+1) (z t) + a * ghat (t+1) (ubar (t+1)) := by
              rw [← e4, hA'eq]; ring
            have e7 : A' * hhat (t+1) = A * hhat (t+1) + a * hhat (t+1) := by rw [hA'eq]; ring
            linarith
        exact fun t => (main t).2
