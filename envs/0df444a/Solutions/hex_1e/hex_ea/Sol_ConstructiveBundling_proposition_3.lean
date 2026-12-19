-- Prove2me | solution 1 for ConstructiveBundling.proposition_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:59:07.709008+00:00
-- url     : https://prove2.me/submissions/47ce804e-f73a-4ca6-9357-bd4246054e2a

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions

open ConstructiveBundling

variable {n : ℕ} {L H : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}

private lemma leftMin {x y : ℝ} {z : ℝ → ℝ} {d : ℝ} (hxy : x < y)
    (hd : HasDerivWithinAt z d (Set.Icc x y) x) (h : IsMinOn z (Set.Icc x y) x) : 0 ≤ d := by
  have hT : y - x ∈ posTangentConeAt (Set.Icc x y) x :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_eq_Icc hxy.le])
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr hxy)
  simpa using! h.localize.hasFDerivWithinAt_nonneg hd hT

private lemma cdfStrict (hf : IsTypeDensity L H f) : StrictMonoOn (cdf L f) (typeSpace L H) := by
  intro x hx y hy hxy
  have hsub := Set.Icc_subset_Icc hx.1 hy.2
  have hi : ContinuousOn f (Set.Icc x y) := hf.2.1.mono hsub
  have hp := intervalIntegral.integral_pos hxy hi
    (fun t ht => (hf.2.2.1 t (hsub ⟨ht.1.le, ht.2⟩)).le)
    ⟨x, Set.left_mem_Icc.mpr hxy.le, hf.2.2.1 x hx⟩
  have hleft : ContinuousOn f (Set.Icc L x) := hf.2.1.mono (Set.Icc_subset_Icc le_rfl hx.2)
  unfold cdf
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hleft.intervalIntegrable_of_Icc hx.1) (hi.intervalIntegrable_of_Icc hxy.le)]
  exact lt_add_of_pos_right _ hp

private lemma tailPos (hf : IsTypeDensity L H f) {x : ℝ} (hx : x ∈ typeSpace L H) (h : x < H) :
    0 < (1 - cdf L f x) / f x := by
  have htop : cdf L f H = 1 := hf.2.2.2
  have hp := cdfStrict hf hx (Set.right_mem_Icc.mpr hf.1.le) h
  exact div_pos (sub_pos.mpr (hp.trans_eq htop)) (hf.2.2.1 x hx)

private lemma monoV (hS : Standing L H f v) (b c : Bundle n)
    (h : MonotoneOn (fun t => virtualValue L H f v b t - virtualValue L H f v c t)
      (typeSpace L H)) : MonotoneOn (fun t => v b t - v c t) (typeSpace L H) := by
  let T := typeSpace L H
  let g := v b - v c
  let F := fun t => virtualValue L H f v b t - virtualValue L H f v c t
  have hg : ContDiffOn ℝ 1 g T := (hS.2.1.2 b).sub (hS.2.1.2 c)
  have he (x : ℝ) (hx : x ∈ T) : F x = g x - (1 - cdf L f x) / f x * derivWithin g T x := by
    unfold F g T virtualValue
    rw [derivWithin_sub ((hS.2.1.2 b).differentiableOn one_ne_zero x hx)
      ((hS.2.1.2 c).differentiableOn one_ne_zero x hx), Pi.sub_apply]
    ring
  change MonotoneOn g T
  refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) hg.continuousOn
    ((hg.differentiableOn one_ne_zero).mono interior_subset) ?_
  intro x hx
  have hx' : x ∈ T := interior_subset hx
  have hxn := mem_interior_iff_mem_nhds.mp hx
  have hxH : x < H := ((show x ∈ Set.Ioo L H by simpa [T, typeSpace, interior_Icc] using hx)).2
  by_contra! hn
  have hfx : g x < F x := by
    rw [he x hx', derivWithin_of_mem_nhds hxn]
    linarith only [mul_neg_of_pos_of_neg (tailPos hS.1 hx' hxH) hn]
  have hsub : Set.Icc x H ⊆ T := Set.Icc_subset_Icc hx'.1 le_rfl
  obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hxH.le)
    (hg.continuousOn.mono hsub)
  have hlt : g y < F y := (hmin (Set.left_mem_Icc.mpr hxH.le)).trans_lt
    (hfx.trans_le (h hx' (hsub hy) hy.1))
  rw [he y (hsub hy)] at hlt
  rcases hy.2.eq_or_lt with htop | htop
  · have hF : cdf L f H = 1 := hS.1.2.2.2
    simp [htop, hF] at hlt
  have hdy : 0 ≤ derivWithin g T y := by
    rcases hy.1.eq_or_lt with hxy | hxy
    · subst y
      exact leftMin hxH (((hg.differentiableOn one_ne_zero) x hx').hasDerivWithinAt.mono hsub) hmin
    · have hny := Icc_mem_nhds hxy htop
      rw [derivWithin_of_mem_nhds (Filter.mem_of_superset hny hsub),
        (hmin.isLocalMin hny).deriv_eq_zero]
  exact (not_lt.mpr (sub_le_self _ (mul_nonneg (tailPos hS.1 (hsub hy) htop).le hdy))) hlt

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v)
    (h : ∀ b b' : Bundle n, MonotonicOn (fun t => virtualValue tlo thi f v b t - virtualValue tlo thi f v b' t) (typeSpace tlo thi)) :
    ∀ b b' : Bundle n, MonotonicOn (fun t => v b t - v b' t) (typeSpace tlo thi) := by
  intro b c
  rcases h b c with hbc | hbc
  · exact Or.inl (monoV hS b c hbc)
  · have hcb : MonotoneOn (fun t => virtualValue tlo thi f v c t - virtualValue tlo thi f v b t)
        (typeSpace tlo thi) := by
      intro s hs t ht hst
      have he := hbc hs ht hst
      dsimp only at he ⊢
      linarith
    right
    intro s hs t ht hst
    have he := monoV hS c b hcb hs ht hst
    dsimp only at he ⊢
    linarith
