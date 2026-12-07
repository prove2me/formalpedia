-- Prove2me | solution 1 for SConvexGS.proof_thm6_argmax_nonempty_closed
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:45:55.887054+00:00
-- url     : https://prove2.me/submissions/344ad669-a5f2-4137-aa35-df5b50c3e6e5

import Mathlib
import Definitions.hex_62.hex_cd.Def_SConvexGS_IsConcaveFn
import Definitions.hex_22.hex_4b.Def_SConvexGS_IsCoercive
import Definitions.hex_2a.hex_3a.Def_SConvexGS_concaveConj
import Definitions.hex_c4.hex_c1.Def_SConvexGS_argMaxTilt

open Matrix SConvexGS

lemma sconvexgs_abs_le_sqrt {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ Real.sqrt (x ⬝ᵥ x) := by
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  simp only [dotProduct]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have : 0 ≤ ∑ j ∈ Finset.univ.erase i, x j * x j :=
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (x j))
  nlinarith

lemma sconvexgs_dot_le {n : ℕ} (q x : Fin n → ℝ) :
    |q ⬝ᵥ x| ≤ (∑ i, |q i|) * Real.sqrt (x ⬝ᵥ x) := by
  simp only [dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (sconvexgs_abs_le_sqrt x i) (abs_nonneg _)

theorem solution {n : ℕ} (f : (Fin n → ℝ) → EReal)
    (hf_top : ∀ x, f x ≠ ⊤) (hf_usc : UpperSemicontinuous f) (hf_concave : IsConcaveFn f)
    (hf_coercive : IsCoercive f) (hf_dom : (dom f).Nonempty) (q : Fin n → ℝ) :
    q ∈ dom (concaveConj f) ∧ (argMaxTilt f q).Nonempty ∧ IsClosed (argMaxTilt f q) := by
  set g : (Fin n → ℝ) → EReal := fun x => f x - ((q ⬝ᵥ x : ℝ) : EReal) with hg
  have hg_usc : UpperSemicontinuous g := by
    have h2 : UpperSemicontinuous (fun x : Fin n → ℝ => (((-(q ⬝ᵥ x)) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.comp (by fun_prop)).upperSemicontinuous
    have := hf_usc.add' h2 (fun x => EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _))
      (Or.inr (EReal.coe_ne_top _)))
    convert this using 2 with x
    simp [hg, sub_eq_add_neg]
  obtain ⟨x0, hx0⟩ := hf_dom
  set C : ℝ := ∑ i, |q i|
  obtain ⟨R, hR⟩ := hf_coercive (-C - 1)
  set v0 : ℝ := (f x0).toReal - q ⬝ᵥ x0
  have hgx0 : g x0 = (v0 : EReal) := by
    simp only [hg, v0, EReal.coe_sub, EReal.coe_toReal hx0.1 hx0.2]
  set ρ : ℝ := max R (|v0| + 1)
  -- outside the sup-norm ball of radius ρ, g is below g x0
  have hout : ∀ x, x ∉ Metric.closedBall (0 : Fin n → ℝ) ρ → g x < g x0 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hnorm : ‖x‖ ≤ Real.sqrt (x ⬝ᵥ x) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 (fun i => ?_)
      rw [Real.norm_eq_abs]; exact sconvexgs_abs_le_sqrt x i
    have hs : ρ < Real.sqrt (x ⬝ᵥ x) := hx.trans_le hnorm
    have hfx := hR x ((le_max_left _ _).trans hs.le)
    have hdot := (abs_le.1 (sconvexgs_dot_le q x)).1
    have hlt : (-C - 1) * Real.sqrt (x ⬝ᵥ x) - q ⬝ᵥ x < v0 := by
      have : |v0| + 1 < Real.sqrt (x ⬝ᵥ x) := (le_max_right _ _).trans_lt hs
      have := neg_abs_le v0
      nlinarith
    rw [hgx0]
    calc g x ≤ (((-C - 1) * Real.sqrt (x ⬝ᵥ x) : ℝ) : EReal) - ((q ⬝ᵥ x : ℝ) : EReal) :=
          EReal.sub_le_sub hfx le_rfl
      _ = (((-C - 1) * Real.sqrt (x ⬝ᵥ x) - q ⬝ᵥ x : ℝ) : EReal) := by rw [EReal.coe_sub]
      _ < (v0 : EReal) := EReal.coe_lt_coe_iff.2 hlt
  have hx0_mem : x0 ∈ Metric.closedBall (0 : Fin n → ℝ) ρ := by
    by_contra h; exact lt_irrefl _ (hout x0 h)
  obtain ⟨xs, hxs_mem, hxs⟩ := UpperSemicontinuousOn.exists_isMaxOn ⟨x0, hx0_mem⟩
    (isCompact_closedBall 0 ρ) (hg_usc.upperSemicontinuousOn _)
  have hmax : ∀ z, g z ≤ g xs := by
    intro z
    by_cases hz : z ∈ Metric.closedBall (0 : Fin n → ℝ) ρ
    · exact hxs hz
    · exact (hout z hz).le.trans (hxs hx0_mem)
  have hargmax : argMaxTilt f q = {x | g xs ≤ g x} := by
    ext x
    simp only [argMaxTilt, Set.mem_ofPred_eq]
    exact ⟨fun h => h xs, fun h z => (hmax z).trans h⟩
  have hxs_arg : xs ∈ argMaxTilt f q := by rw [hargmax]; exact show g xs ≤ g xs from le_rfl
  refine ⟨?_, ⟨xs, hxs_arg⟩, ?_⟩
  · -- the conjugate is finite
    have hfxs_bot : f xs ≠ ⊥ := by
      intro h; have := hmax x0
      rw [hgx0] at this
      simp only [hg, h, EReal.bot_sub] at this
      exact EReal.coe_ne_bot _ (le_bot_iff.1 this)
    set m : ℝ := (f xs).toReal - q ⬝ᵥ xs
    have hm : g xs = (m : EReal) := by
      simp only [hg, m, EReal.coe_sub, EReal.coe_toReal (hf_top xs) hfxs_bot]
    refine ⟨?_, ?_⟩
    · intro h
      have hle : concaveConj f q ≤ ((q ⬝ᵥ x0 : ℝ) : EReal) - f x0 :=
        biInf_le (fun x => ((q ⬝ᵥ x : ℝ) : EReal) - f x) hx0
      rw [h, top_le_iff, ← EReal.coe_toReal hx0.1 hx0.2, ← EReal.coe_sub] at hle
      exact EReal.coe_ne_top _ hle
    · have hlow : ((-m : ℝ) : EReal) ≤ concaveConj f q := by
        refine le_iInf₂ (fun x hx => ?_)
        have h1 := hmax x
        rw [hm] at h1
        simp only [hg] at h1
        rw [← EReal.coe_toReal hx.1 hx.2, ← EReal.coe_sub] at h1 ⊢
        rw [EReal.coe_le_coe_iff] at h1 ⊢
        linarith
      intro h
      rw [h, le_bot_iff] at hlow
      exact EReal.coe_ne_bot _ hlow
  · rw [hargmax]
    exact hg_usc.isClosed_preimage (g xs)
