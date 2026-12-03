-- Prove2me | solution 1 for WassMMSE.FW.beta_le_betaBar
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T22:42:26.13679+00:00
-- url     : https://prove2.me/submissions/5c971163-363f-479e-b265-7459bc3d2b80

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

private theorem fw_accept_of_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {δ β b : ℝ}
    (hf : IsConvexDiffObjective S f) (hF : IsInexactOracle S f F δ)
    (hβ : IsSmoothOn S f β) {s : E} (hs : s ∈ S) (hb : β ≤ b) :
    LineSearchAccepts f F s b := by
  obtain ⟨hg, hstep⟩ := fw_smooth_generic hf hF hβ hs
  let a := fwStep f F s b
  have ha : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (div_nonneg hg
      (mul_nonneg (hβ.1.le.trans hb) (sq_nonneg _))), min_le_left ..⟩
  have hh := hstep a ha
  have hcoeff := mul_le_mul_of_nonneg_left hb (sq_nonneg a)
  have hcoef := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hcoeff (by norm_num : (0 : ℝ) ≤ 2))
    (sq_nonneg ‖fwDirection F s‖)
  exact hh.trans (add_le_add_right hcoef _)

private theorem fw_gap_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {δ : ℝ}
    (hF : IsInexactOracle S f F δ) {s : E} (hs : s ∈ S) : 0 ≤ fwGap f F s := by
  have h := (hF.2.2 s hs).2 s hs
  simp only [sub_self, inner_zero_left, mul_zero] at h
  exact neg_nonneg.mpr h

private theorem fw_mem_segment {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS : Convex ℝ S) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    x + a • (y - x) ∈ S := by
  have h := hS hx hy (sub_nonneg.mpr ha.2) ha.1 (sub_add_cancel (1 : ℝ) a)
  convert h using 1
  rw [sub_smul, one_smul, smul_sub]
  abel

private theorem fw_run_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {b τ ζ : ℝ}
    {s : ℕ → E} {β η : ℕ → ℝ} (h : IsFAFWRun S f F b τ ζ s β η) :
    ∀ t, 0 < β t := by
  have hz : 0 < ζ := lt_trans zero_lt_one h.2.2.1
  have hτ : 0 < τ := lt_trans zero_lt_one h.2.1
  intro t
  induction t with
  | zero =>
    obtain ⟨j, hj, _, _⟩ := (h.2.2.2.2 0).1
    rw [hj]
    exact mul_pos (div_pos h.1 hz) (pow_pos hτ _)
  | succ t ih =>
    obtain ⟨j, hj, _, _⟩ := (h.2.2.2.2 (t+1)).1
    rw [hj]
    exact mul_pos (div_pos ih hz) (pow_pos hτ _)

private theorem fw_run_mem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} {f : E → ℝ} {F : E → E} {b τ ζ δ : ℝ}
    {s : ℕ → E} {β η : ℕ → ℝ} (h : IsFAFWRun S f F b τ ζ s β η)
    (hS : Convex ℝ S) (hF : IsInexactOracle S f F δ) :
    ∀ t, s t ∈ S := by
  intro t
  induction t with
  | zero => exact h.2.2.2.1
  | succ t ih =>
    obtain ⟨_, hs, hn⟩ := h.2.2.2.2 t
    have hstep : η t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [hs]
      exact ⟨le_min zero_le_one (div_nonneg (fw_gap_nonneg hF ih)
        (mul_nonneg (fw_run_pos h t).le (sq_nonneg _))), min_le_left ..⟩
    rw [hn]
    exact fw_mem_segment hS ih (hF.2.2 (s t) ih).1 hstep


theorem solution
    {K : ℕ} {d : Fin K → ℕ} {S : Set (BlockSpace K d)}
    {Sk : (k : Fin K) → Set (EuclideanSpace ℝ (Fin (d k)))}
    {f : BlockSpace K d → ℝ} {F : BlockSpace K d → BlockSpace K d} {δ : ℝ}
    (hS : IsBlockFeasibleSet S Sk) (hf : IsConvexDiffObjective S f)
    (hF : IsInexactOracle S f F δ)
    {β : ℝ} (hβ : IsSmoothOn S f β)
    {βm1 τ ζ : ℝ} {s : ℕ → BlockSpace K d} {βt ηt : ℕ → ℝ}
    (hrun : IsFAFWRun S f F βm1 τ ζ s βt ηt) :
    ∀ t : ℕ, βt t ≤ max (τ * β) βm1 := by
  have hmem := fw_run_mem hrun hf.1.1 hF
  have hpos := fw_run_pos hrun
  let B := max (τ * β) βm1
  intro t
  have hsingle (i : ℕ) (hi : prevBeta βm1 βt i ≤ B)
      (hp : 0 < prevBeta βm1 βt i) : βt i ≤ B := by
    obtain ⟨j, hj, _, hmin⟩ := (hrun.2.2.2.2 i).1
    cases j with
    | zero =>
      rw [hj, pow_zero, mul_one]
      exact ((div_le_iff₀ (lt_trans zero_lt_one hrun.2.2.1)).2
        (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr hrun.2.2.1.le)])).trans hi
    | succ k =>
      have hk := hmin k (Nat.lt_succ_self k)
      have hlt : prevBeta βm1 βt i / ζ * τ ^ k < β :=
        lt_of_not_ge (fun hge => hk (fw_accept_of_ge hf hF hβ (hmem i) hge))
      rw [hj, pow_succ, ← mul_assoc]
      exact (mul_le_mul_of_nonneg_right hlt.le (lt_trans zero_lt_one hrun.2.1).le).trans
        (by dsimp [B]; rw [mul_comm β τ]; exact le_max_left ..)
  induction t with
  | zero => exact hsingle 0 (le_max_right ..) hrun.1
  | succ t ih => exact hsingle (t+1) ih (hpos t)

#print axioms solution
