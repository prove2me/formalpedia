-- Prove2me | solution 1 for PDSmooth.Framework.Supplement.lemma_5_2
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:34:11.389677+00:00
-- url     : https://prove2.me/submissions/77ee3337-e6e3-442b-b465-505b8dcc1772

import Mathlib
import Definitions.hex_71.hex_80.Def_PDSmooth_Framework_Supplement_Problem

open PDSmooth
open PDSmooth.Framework
open PDSmooth.Framework.Supplement

open PDSmooth.Framework

/-- Lemma 5.2, p. 26 (§5.4, `μ > 0`): for `u, ū ∈ U°`, a step `λ > 0`, a gradient error `e ∈ 𝕌*` and
`u⁺ ∈ U°` minimizing `⟨∇h(ū) + e, u'⟩ + ζ(u') + μω(u') + λ⁻¹D(u',u)` over `U` (5.34), with
`G = L_h(u⁺ − ū)` and `Ḡ = λ⁻¹(∇ω(u) − ∇ω(u⁺))` (5.35),
`P(u⁺) − P* ≤ 3(‖Ḡ‖²_* + ‖G‖² + ‖e‖²_*)/(2μ)` (5.36); `P*` is the minimum of `P` on `U`, and the bound
is stated against every `x ∈ U`. -/
theorem solution {UU : Type*} [NormedAddCommGroup UU] [NormedSpace ℝ UU] [FiniteDimensional ℝ UU]
    {U U' Wo : Set UU} {h ζ ω : UU → ℝ} {Lh μ : ℝ} (hS : Sec5Setting U U' Wo h ζ ω Lh μ)
    (hμ : 0 < μ) (u ubar uplus : UU) (hu : u ∈ U ∩ Wo) (hubar : ubar ∈ U ∩ Wo)
    (lamStep : ℝ) (hlam : 0 < lamStep) (e : UU →L[ℝ] ℝ)
    (huplus : uplus ∈ U ∩ Wo ∧ ∀ x ∈ U,
      (fderiv ℝ h ubar + e) uplus + ζ uplus + μ * ω uplus + lamStep⁻¹ * bregman ω uplus u
        ≤ (fderiv ℝ h ubar + e) x + ζ x + μ * ω x + lamStep⁻¹ * bregman ω x u) :
    ∀ x ∈ U, Pobj h ζ ω μ uplus - Pobj h ζ ω μ x
      ≤ 3 * (‖lamStep⁻¹ • (fderiv ℝ ω u - fderiv ℝ ω uplus)‖ ^ 2 + ‖Lh • (uplus - ubar)‖ ^ 2
          + ‖e‖ ^ 2) / (2 * μ) := by
            intro x hx
            obtain ⟨hupU, hupW⟩ := huplus.1
            have hmin := huplus.2
            have hlim : ∀ f : UU → ℝ, DifferentiableAt ℝ f uplus →
                Filter.Tendsto (fun t : ℝ => t⁻¹ * (f (uplus + t • (x - uplus)) - f uplus))
                  (nhdsWithin 0 (Set.Ioi 0)) (nhds (fderiv ℝ f uplus (x - uplus))) := by
              intro f hf
              have h1 := (hf.hasFDerivAt.hasLineDerivAt (x - uplus)).tendsto_slope_zero_right
              simpa [smul_eq_mul] using h1
            have hIoo : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
              Ioo_mem_nhdsGT one_pos
            have hz : ∀ t : ℝ, uplus + t • (x - uplus) = (1 - t) • uplus + t • x := by
              intro t
              module
            have hzU : ∀ t ∈ Set.Ioo (0:ℝ) 1, uplus + t • (x - uplus) ∈ U := by
              intro t ht
              rw [hz]
              exact hS.U_convex hupU hx (by linarith [ht.2]) ht.1.le (by ring)
            -- gradient inequality for `h`
            have hgrad : fderiv ℝ h uplus (x - uplus) ≤ h x - h uplus := by
              refine le_of_tendsto (hlim h (hS.h_diff _ (hS.U_sub hupU))) ?_
              filter_upwards [hIoo] with t ht
              have h1 := hS.h_convex.2 hupU hx (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) ht.1.le (by ring)
              rw [← hz, smul_eq_mul, smul_eq_mul] at h1
              rw [inv_mul_le_iff₀ ht.1]
              linarith
            -- variational inequality at `uplus`
            set L : UU →L[ℝ] ℝ := fderiv ℝ h ubar + e with hL
            have hvi : 0 ≤ L (x - uplus) + (ζ x - ζ uplus) + μ * (ω x - ω uplus)
                - μ * ((1 - 0) / 2 * ‖x - uplus‖ ^ 2)
                + lamStep⁻¹ * (fderiv ℝ ω uplus (x - uplus) - fderiv ℝ ω u (x - uplus)) := by
              have hT : Filter.Tendsto (fun t : ℝ =>
                  L (x - uplus) + (ζ x - ζ uplus) + μ * (ω x - ω uplus)
                  - μ * ((1 - t) / 2 * ‖x - uplus‖ ^ 2)
                  + lamStep⁻¹ * (t⁻¹ * (ω (uplus + t • (x - uplus)) - ω uplus)
                    - fderiv ℝ ω u (x - uplus)))
                  (nhdsWithin 0 (Set.Ioi 0))
                  (nhds (L (x - uplus) + (ζ x - ζ uplus) + μ * (ω x - ω uplus)
                    - μ * ((1 - 0) / 2 * ‖x - uplus‖ ^ 2)
                    + lamStep⁻¹ * (fderiv ℝ ω uplus (x - uplus) - fderiv ℝ ω u (x - uplus)))) := by
                refine Filter.Tendsto.add ?_ (((hlim ω (hS.ω_diff _ hupW)).sub_const _).const_mul _)
                have hc : Continuous (fun t : ℝ =>
                  L (x - uplus) + (ζ x - ζ uplus) + μ * (ω x - ω uplus)
                  - μ * ((1 - t) / 2 * ‖x - uplus‖ ^ 2)) := by fun_prop
                exact (hc.tendsto 0).mono_left nhdsWithin_le_nhds
              refine ge_of_tendsto hT ?_
              filter_upwards [hIoo] with t ht
              have h0 := hmin _ (hzU t ht)
              have hζ := hS.ζ_convex.2 hupU hx (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) ht.1.le (by ring)
              have hω := hS.ω_strong.2 hupU hx (by linarith [ht.2] : (0:ℝ) ≤ 1 - t) ht.1.le (by ring)
              rw [← hz, smul_eq_mul, smul_eq_mul] at hζ hω
              rw [norm_sub_rev uplus x] at hω
              have hωμ := mul_le_mul_of_nonneg_left hω hμ.le
              have hLz : L (uplus + t • (x - uplus)) = L uplus + t * L (x - uplus) := by
                rw [map_add, map_smul, smul_eq_mul]
              have hDz : fderiv ℝ ω u (uplus + t • (x - uplus) - u)
                  = fderiv ℝ ω u (uplus - u) + t * fderiv ℝ ω u (x - uplus) := by
                rw [show uplus + t • (x - uplus) - u = (uplus - u) + t • (x - uplus) by abel,
                  map_add, map_smul, smul_eq_mul]
              unfold bregman at h0
              rw [hLz, hDz] at h0
              refine nonneg_of_mul_nonneg_right (a := t) ?_ ht.1
              have hti : t * t⁻¹ = 1 := mul_inv_cancel₀ ht.1.ne'
              have hexp : t * (L (x - uplus) + (ζ x - ζ uplus) + μ * (ω x - ω uplus)
                  - μ * ((1 - t) / 2 * ‖x - uplus‖ ^ 2)
                  + lamStep⁻¹ * (t⁻¹ * (ω (uplus + t • (x - uplus)) - ω uplus)
                    - fderiv ℝ ω u (x - uplus)))
                  = t * (L (x - uplus) + (ζ x - ζ uplus) + μ * (ω x - ω uplus)
                  - μ * ((1 - t) / 2 * ‖x - uplus‖ ^ 2))
                  + lamStep⁻¹ * ((t * t⁻¹) * (ω (uplus + t • (x - uplus)) - ω uplus)
                    - t * fderiv ℝ ω u (x - uplus)) := by ring
              rw [hexp, hti]
              nlinarith [h0, hζ, hωμ]
            -- norm bounds
            set n := ‖x - uplus‖ with hn
            have hn0 : 0 ≤ n := norm_nonneg _
            have hG : lamStep⁻¹ * (fderiv ℝ ω uplus (x - uplus) - fderiv ℝ ω u (x - uplus))
                ≤ ‖lamStep⁻¹ • (fderiv ℝ ω u - fderiv ℝ ω uplus)‖ * n := by
              have h1 := (lamStep⁻¹ • (fderiv ℝ ω u - fderiv ℝ ω uplus)).le_opNorm (x - uplus)
              have h2 := neg_le_of_abs_le (by rwa [Real.norm_eq_abs] at h1)
              simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, smul_eq_mul] at h2
              linarith
            have hE : e (x - uplus) ≤ ‖e‖ * n := le_trans (le_abs_self _) (e.le_opNorm (x - uplus))
            have hH : fderiv ℝ h ubar (x - uplus) - fderiv ℝ h uplus (x - uplus)
                ≤ ‖Lh • (uplus - ubar)‖ * n := by
              have h1 := le_trans (le_abs_self _)
                ((fderiv ℝ h ubar - fderiv ℝ h uplus).le_opNorm (x - uplus))
              rw [ContinuousLinearMap.sub_apply] at h1
              refine h1.trans (mul_le_mul_of_nonneg_right ?_ hn0)
              refine (hS.h_lip _ hubar.1 _ hupU).trans ?_
              rw [norm_smul, Real.norm_eq_abs, norm_sub_rev uplus ubar]
              exact mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
            have hLd : L (x - uplus) = fderiv ℝ h ubar (x - uplus) + e (x - uplus) := rfl
            set a := ‖lamStep⁻¹ • (fderiv ℝ ω u - fderiv ℝ ω uplus)‖
            set b := ‖Lh • (uplus - ubar)‖
            set c := ‖e‖
            have hP : Pobj h ζ ω μ uplus - Pobj h ζ ω μ x ≤ (a + b + c) * n - μ / 2 * n ^ 2 := by
              unfold Pobj
              rw [hLd] at hvi
              linarith
            rw [le_div_iff₀ (by positivity)]
            have hP2 := mul_le_mul_of_nonneg_right hP (by positivity : (0:ℝ) ≤ 2 * μ)
            nlinarith [sq_nonneg (a + b + c - μ * n), sq_nonneg (a - b), sq_nonneg (b - c),
              sq_nonneg (a - c)]
