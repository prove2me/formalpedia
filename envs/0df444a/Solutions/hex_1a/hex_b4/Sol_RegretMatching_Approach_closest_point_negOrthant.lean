-- Prove2me | solution 1 for RegretMatching.Approach.closest_point_negOrthant
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:48:43.532435+00:00
-- url     : https://prove2.me/submissions/a038daf7-eef7-46d9-a61b-417e8e7d131f

import Mathlib
import Definitions.hex_f1.hex_fe.Def_RegretMatching_Approach_Setting

open scoped BigOperators

open RegretMatching.Approach

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (i : ι) :
    (∀ (t : ℕ) (h : Fin (t + 1) → (∀ i, S i)) (l : OffDiag (S i)),
        avgPay u i h l = RegretMatching.Main.regretD u h i l.1.1 l.1.2) ∧
      (∀ x : EuclideanSpace ℝ (OffDiag (S i)),
        negPart x ∈ negOrthant (OffDiag (S i)) ∧
          (∀ c ∈ negOrthant (OffDiag (S i)), dist x (negPart x) ≤ dist x c) ∧
          (∀ c ∈ negOrthant (OffDiag (S i)), dist x c ≤ dist x (negPart x) → c = negPart x)) ∧
      (∀ x : EuclideanSpace ℝ (OffDiag (S i)), x - negPart x = posPart x) ∧
      (∀ (t : ℕ) (h : Fin (t + 1) → (∀ i, S i)) (l : OffDiag (S i)),
        posPart (avgPay u i h) l = RegretMatching.Main.regretR u h i l.1.1 l.1.2) := by
  classical
  have hpay (t : ℕ) (h : Fin (t + 1) → (∀ i, S i)) (l : OffDiag (S i)) :
      avgPay u i h l = RegretMatching.Main.regretD u h i l.1.1 l.1.2 := by
    let ev : EuclideanSpace ℝ (OffDiag (S i)) →+ ℝ :=
      { toFun := fun z => z l, map_zero' := rfl, map_add' := fun _ _ => rfl }
    unfold RegretMatching.Main.regretD
    change (1 / ((t + 1 : ℕ) : ℝ)) * ev (∑ τ, vecPay u i (h τ i) (h τ)) = _
    rw [map_sum, Finset.sum_filter]
    apply congrArg (fun z : ℝ => (1 / ((t + 1 : ℕ) : ℝ)) * z)
    apply Finset.sum_congr rfl
    intro τ _
    change (if h τ i = l.1.1 then
        u i (Function.update (h τ) i l.1.2) - u i (Function.update (h τ) i l.1.1)
      else 0) = _
    by_cases ha : h τ i = l.1.1
    · have hself : Function.update (h τ) i l.1.1 = h τ := by rw [← ha, Function.update_eq_self]
      simp only [if_pos ha, hself]
    · simp only [if_neg ha]
  refine ⟨hpay, ?_, ?_, ?_⟩
  · intro x
    have distSq (v w : EuclideanSpace ℝ (OffDiag (S i))) :
        dist v w ^ 2 = ∑ l, (v l - w l) ^ 2 := by
      rw [dist_eq_norm]
      change ‖v - w‖ ^ 2 = ∑ l, ((v - w) l) ^ 2
      first
      | simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq (v - w))
      | rw [← real_inner_self_eq_norm_sq]
        change (∑ l, ((v - w) l) * ((v - w) l)) = _
        simp only [pow_two]
    have bound (c : EuclideanSpace ℝ (OffDiag (S i))) (hc : c ∈ negOrthant _) :
        dist x (negPart x) ^ 2 + dist (negPart x) c ^ 2 ≤ dist x c ^ 2 := by
      simp only [distSq, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro l _
      change (x l - min (x l) 0) ^ 2 + (min (x l) 0 - c l) ^ 2 ≤ (x l - c l) ^ 2
      rcases le_total (x l) 0 with hx | hx
      · simp [min_eq_left hx]
      · rw [min_eq_right hx]
        nlinarith only [mul_nonpos_of_nonneg_of_nonpos hx (hc l)]
    refine ⟨fun l => min_le_right (x l) 0, ?_, ?_⟩
    · intro c hc
      apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      linarith only [bound c hc, sq_nonneg (dist (negPart x) c)]
    · intro c hc hclose
      have hs := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hclose
      have hz : dist (negPart x) c ^ 2 = 0 := by
        linarith only [bound c hc, hs, sq_nonneg (dist (negPart x) c)]
      exact (dist_eq_zero.mp (show dist (negPart x) c = 0 by simpa using hz)).symm
  · intro x
    ext l
    change x l - min (x l) 0 = max (x l) 0
    rcases le_total (x l) 0 with hx | hx
    · simp [min_eq_left hx, max_eq_right hx]
    · simp [min_eq_right hx, max_eq_left hx]
  · intro t h l
    exact congrArg (fun z : ℝ => max z 0) (hpay t h l)
