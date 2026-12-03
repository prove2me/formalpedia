-- Prove2me | solution 1 for WassMMSE.FW.eq_6_9
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:40:06.246439+00:00
-- url     : https://prove2.me/submissions/bcad3cfe-e9da-49cb-97de-901fb5501e3a

import Definitions.hex_02.hex_2f.Def_WassMMSE_FW_Setting
open scoped RealInnerProductSpace
open WassMMSE.FW

private theorem fw_smooth_generic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {δ β : ℝ}
    (hf : IsConvexDiffObjective S f) (hF : IsInexactOracle S f F δ)
    (hβ : IsSmoothOn S f β) {s : E} (hs : s ∈ S) :
    0 ≤ fwGap f F s ∧
      ∀ η ∈ Set.Icc (0 : ℝ) 1,
        f (s + η • fwDirection F s)
          ≤ f s - η * fwGap f F s + η ^ 2 * β / 2 * ‖fwDirection F s‖ ^ 2 := by
  have ho := hF.2.2 s hs
  constructor
  · have hh := ho.2 s hs
    simp only [sub_self, inner_zero_left, mul_zero] at hh
    exact neg_nonneg.mpr hh
  intro η hη
  let v := fwDirection F s
  let x : ℝ → E := fun t => s + t • v
  have hx (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x t ∈ S := by
    have hb := hf.1.1 hs ho.1 (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel (1 : ℝ) t)
    convert hb using 1
    dsimp [x, v, fwDirection]
    rw [sub_smul, one_smul, smul_sub]
    abel
  let c := ⟪v, gradient f s⟫
  let C := β * ‖v‖ ^ 2
  let R : ℝ → ℝ := fun t => f (x t) - t * c - C / 2 * t ^ 2
  have hd (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun a => f (x a)) ⟪v, gradient f (x t)⟫ t := by
    have hline : HasDerivAt x v t := by
      simpa [x] using ((hasDerivAt_id t).smul_const v).const_add s
    have hfg := (hf.2 (x t) (hx t ht)).hasGradientAt
    have hcomp := hfg.hasFDerivAt.comp_hasDerivAt t hline
    change HasDerivAt (fun a => f (x a)) ⟪gradient f (x t), v⟫ t at hcomp
    rwa [real_inner_comm] at hcomp
  have hR (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt R (⟪v, gradient f (x t)⟫ - c - C * t) t := by
    have hh := ((hd t ht).sub ((hasDerivAt_id t).mul_const c)).sub
      (((hasDerivAt_id t).fun_pow 2).const_mul (C / 2))
    change HasDerivAt R _ t at hh
    convert hh using 1 <;> norm_num [id] <;> ring
  have hbound (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ⟪v, gradient f (x t)⟫ - c - C * t ≤ 0 := by
    have hb := hβ.2 (x t) (hx t ht) s hs
    have hdist : ‖x t - s‖ = t * ‖v‖ := by
      dsimp [x]
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    rw [hdist] at hb
    have hinner := real_inner_le_norm v (gradient f (x t) - gradient f s)
    rw [inner_sub_right] at hinner
    have hm := mul_le_mul_of_nonneg_left hb (norm_nonneg v)
    dsimp [c, C]
    nlinarith only [hinner, hm]
  have hanti : AntitoneOn R (Set.Icc (0 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · intro t ht
      exact (hR t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hR t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hR t (interior_subset ht)).deriv]
      exact hbound t (interior_subset ht)
  have hr := hanti (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩) hη hη.1
  change f (s + η • v) - η * c - C / 2 * η ^ 2 ≤
    f (s + (0 : ℝ) • v) - 0 * c - C / 2 * (0 : ℝ)^2 at hr
  simp only [zero_smul, add_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0),
    mul_zero, sub_zero] at hr
  dsimp only [c, C] at hr
  change f (s + η • v) ≤ f s - η * (-⟪v, gradient f s⟫) + η ^ 2 * β / 2 * ‖v‖ ^ 2
  nlinarith only [hr]

theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {β : ℝ} (hβ : IsSmoothOn S f β) {s : BlockSpace K d} (hs : s ∈ S) :
    0 ≤ fwGap f F s ∧
      ∀ η ∈ Set.Icc (0 : ℝ) 1,
        f (s + η • fwDirection F s)
          ≤ f s - η * fwGap f F s + η ^ 2 * β / 2 * ‖fwDirection F s‖ ^ 2 :=
  fw_smooth_generic hf hF hβ hs

#print axioms solution
