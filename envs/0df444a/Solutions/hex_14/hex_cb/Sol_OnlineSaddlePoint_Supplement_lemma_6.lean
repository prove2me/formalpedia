-- Prove2me | solution 1 for OnlineSaddlePoint.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @Iris Ye
-- created : 2026-12-07T01:02:55.734367+00:00
-- url     : https://prove2.me/submissions/4d394dc5-2d71-4d9f-b6e5-2089d0019901

import Mathlib
import Definitions.hex_06.hex_6a.Def_OnlineSaddlePoint_cumPayoff
import Definitions.hex_8a.hex_79.Def_OnlineSaddlePoint_minimaxValue
import Definitions.hex_ef.hex_97.Def_OnlineSaddlePoint_IsConvexConcaveOn
import Definitions.hex_9b.hex_61.Def_OnlineSaddlePoint_IsLipschitzPayoff
import Definitions.hex_1d.hex_c2.Def_OnlineSaddlePoint_Supplement_restrictedSimplex

open OnlineSaddlePoint
open OnlineSaddlePoint.Supplement

open OnlineSaddlePoint

/-- **Lemma 6 (restricting to `Δ_θ` changes the game value little).** Rivera Cardoso, Wang, Xu,
arXiv:1806.08301v3, Lemma 6, p.17: "Let `{𝓛̄_t(x, y)}_{t=1}^T` be an arbitrary sequence of
convex-concave functions, `𝓛̄_t : Δ_X × Δ_Y → ℝ`, that are `G_𝓛̄`-Lipschitz with respect to `‖·‖₁`. It
holds that `−G_𝓛̄ T ‖x*_p − x*‖₁ ≤ min_{x∈Δ_X} max_{y∈Δ_Y} ∑_{t=1}^T 𝓛̄_t(x, y) −
min_{x∈Δ_{X,θ}} max_{y∈Δ_{Y,θ}} ∑_{t=1}^T 𝓛̄_t(x, y) ≤ G_𝓛̄ T ‖y*_p − y*‖₁`."
In the proof (p.17), `(x*, y*)` is "any saddle point pair for `∑_{t=1}^T 𝓛̄_t(x, y)` with
`x* ∈ Δ_X`, `y* ∈ Δ_Y`" and `x*_p`, `y*_p` are its projections onto `Δ_{X,θ}`, `Δ_{Y,θ}`.

**Formalization Note.** The bound is stated for every saddle point `(x*, y*)` of `∑ 𝓛̄_t` on
`Δ_X × Δ_Y` and for every `x_p ∈ Δ_{X,θ}`, `y_p ∈ Δ_{Y,θ}`; the projections of the proof are such
points (the proof uses only this membership). `θ ≥ 0` is the range of (10), p.16, and makes
`Δ_{·,θ} ⊆ Δ`. Simplexes are `restrictedSimplex d θ` in `PiLp 1 (fun _ : Fin d => ℝ)` (`ℓ₁` norm); the
Lipschitz hypothesis is `IsLipschitzPayoff` on `Δ_X × Δ_Y`, the `ℓ₁` norm of the stacked vector. -/
theorem solution {d₁ d₂ : ℕ} (θ Gbar : ℝ) (T : ℕ)
    (Lbar : ℕ → PiLp 1 (fun _ : Fin d₁ => ℝ) → PiLp 1 (fun _ : Fin d₂ => ℝ) → ℝ)
    (xs xp : PiLp 1 (fun _ : Fin d₁ => ℝ)) (ys yp : PiLp 1 (fun _ : Fin d₂ => ℝ))
    (hθ : 0 ≤ θ)
    (hcc : ∀ t ∈ Finset.Icc 1 T,
      IsConvexConcaveOn (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) (Lbar t))
    (hlip : ∀ t ∈ Finset.Icc 1 T,
      IsLipschitzPayoff (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) Gbar (Lbar t))
    (hxs : xs ∈ restrictedSimplex d₁ 0) (hys : ys ∈ restrictedSimplex d₂ 0)
    (hsp : IsSaddlePointOn (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) (cumPayoff Lbar T)
      xs ys)
    (hxp : xp ∈ restrictedSimplex d₁ θ) (hyp : yp ∈ restrictedSimplex d₂ θ) :
    -(Gbar * T * ‖xp - xs‖) ≤
        minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) (cumPayoff Lbar T) -
          minimaxValue (restrictedSimplex d₁ θ) (restrictedSimplex d₂ θ) (cumPayoff Lbar T) ∧
      minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) (cumPayoff Lbar T) -
          minimaxValue (restrictedSimplex d₁ θ) (restrictedSimplex d₂ θ) (cumPayoff Lbar T) ≤
        Gbar * T * ‖yp - ys‖ := by
          classical
          set f := cumPayoff Lbar T with hf
          have hlipf : ∀ x₁ ∈ restrictedSimplex d₁ 0, ∀ x₂ ∈ restrictedSimplex d₁ 0,
              ∀ y₁ ∈ restrictedSimplex d₂ 0, ∀ y₂ ∈ restrictedSimplex d₂ 0,
              |f x₁ y₁ - f x₂ y₂| ≤ Gbar * T * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
            intro x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂
            simp only [hf, cumPayoff]
            rw [← Finset.sum_sub_distrib]
            calc |∑ τ ∈ Finset.Icc 1 T, (Lbar τ x₁ y₁ - Lbar τ x₂ y₂)|
                ≤ ∑ τ ∈ Finset.Icc 1 T, |Lbar τ x₁ y₁ - Lbar τ x₂ y₂| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ τ ∈ Finset.Icc 1 T, Gbar * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
                  Finset.sum_le_sum (fun t ht => (hlip t ht).2 x₁ hx₁ x₂ hx₂ y₁ hy₁ y₂ hy₂)
              _ = Gbar * T * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
                  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
                  simp only [Nat.add_sub_cancel]
                  ring
          have hsub1 : ∀ z ∈ restrictedSimplex d₁ θ, z ∈ restrictedSimplex d₁ 0 :=
            fun z hz => ⟨hz.1, fun i => le_trans hθ (hz.2 i)⟩
          have hsub2 : ∀ z ∈ restrictedSimplex d₂ θ, z ∈ restrictedSimplex d₂ 0 :=
            fun z hz => ⟨hz.1, fun i => le_trans hθ (hz.2 i)⟩
          have hsp' : ∀ x ∈ restrictedSimplex d₁ 0, ∀ y ∈ restrictedSimplex d₂ 0, f xs y ≤ f x ys := hsp
          have hub : ∀ x ∈ restrictedSimplex d₁ 0, ∀ y ∈ restrictedSimplex d₂ 0,
              f x y ≤ f xs ys + Gbar * T * ‖x - xs‖ := by
            intro x hx y hy
            have h1 := (abs_le.mp (hlipf x hx xs hxs y hy y hy)).2
            have h2 := hsp' xs hxs y hy
            simp only [sub_self, norm_zero, add_zero] at h1
            linarith
          have hlb : ∀ x ∈ restrictedSimplex d₁ 0, ∀ y ∈ restrictedSimplex d₂ 0,
              f xs ys - Gbar * T * ‖y - ys‖ ≤ f x y := by
            intro x hx y hy
            have h1 := (abs_le.mp (hlipf x hx x hx y hy ys hys)).1
            have h2 := hsp' x hx ys hys
            simp only [sub_self, norm_zero, zero_add] at h1
            linarith
          have hbdd : ∀ x ∈ restrictedSimplex d₁ 0, ∀ Y ⊆ restrictedSimplex d₂ 0,
              BddAbove ((fun y => f x y) '' Y) := by
            intro x hx Y hY
            refine ⟨f xs ys + Gbar * T * ‖x - xs‖, ?_⟩
            rintro _ ⟨y, hy, rfl⟩
            exact hub x hx y (hY hy)
          have hsupxs : sSup ((fun y => f xs y) '' restrictedSimplex d₂ 0) = f xs ys := by
            apply le_antisymm
            · apply csSup_le (Set.Nonempty.image _ ⟨ys, hys⟩)
              rintro _ ⟨y, hy, rfl⟩
              exact hsp' xs hxs y hy
            · exact le_csSup (hbdd xs hxs _ subset_rfl) ⟨ys, hys, rfl⟩
          have hsupge : ∀ x ∈ restrictedSimplex d₁ 0,
              f xs ys ≤ sSup ((fun y => f x y) '' restrictedSimplex d₂ 0) := by
            intro x hx
            exact le_trans (hsp' x hx ys hys) (le_csSup (hbdd x hx _ subset_rfl) ⟨ys, hys, rfl⟩)
          have hV0 : minimaxValue (restrictedSimplex d₁ 0) (restrictedSimplex d₂ 0) f = f xs ys := by
            unfold minimaxValue
            apply le_antisymm
            · rw [← hsupxs]
              apply csInf_le
              · refine ⟨f xs ys, ?_⟩
                rintro _ ⟨x, hx, rfl⟩
                exact hsupge x hx
              · exact ⟨xs, hxs, rfl⟩
            · apply le_csInf (Set.Nonempty.image _ ⟨xs, hxs⟩)
              rintro _ ⟨x, hx, rfl⟩
              exact hsupge x hx
          have hinner : ∀ x ∈ restrictedSimplex d₁ θ,
              f xs ys - Gbar * T * ‖yp - ys‖ ≤ sSup ((fun y => f x y) '' restrictedSimplex d₂ θ) := by
            intro x hx
            exact le_trans (hlb x (hsub1 x hx) yp (hsub2 yp hyp))
              (le_csSup (hbdd x (hsub1 x hx) _ hsub2) ⟨yp, hyp, rfl⟩)
          have hVθl : f xs ys - Gbar * T * ‖yp - ys‖ ≤
              minimaxValue (restrictedSimplex d₁ θ) (restrictedSimplex d₂ θ) f := by
            unfold minimaxValue
            apply le_csInf (Set.Nonempty.image _ ⟨xp, hxp⟩)
            rintro _ ⟨x, hx, rfl⟩
            exact hinner x hx
          have hVθu : minimaxValue (restrictedSimplex d₁ θ) (restrictedSimplex d₂ θ) f ≤
              f xs ys + Gbar * T * ‖xp - xs‖ := by
            unfold minimaxValue
            refine le_trans (csInf_le ?_ ⟨xp, hxp, rfl⟩) ?_
            · refine ⟨f xs ys - Gbar * T * ‖yp - ys‖, ?_⟩
              rintro _ ⟨x, hx, rfl⟩
              exact hinner x hx
            · apply csSup_le (Set.Nonempty.image _ ⟨yp, hyp⟩)
              rintro _ ⟨y, hy, rfl⟩
              exact hub xp (hsub1 xp hxp) y (hsub2 y hy)
          rw [hV0]
          constructor <;> linarith
