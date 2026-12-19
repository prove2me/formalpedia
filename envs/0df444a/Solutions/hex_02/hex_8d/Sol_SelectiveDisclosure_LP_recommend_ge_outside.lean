-- Prove2me | solution 1 for SelectiveDisclosure.LP.recommend_ge_outside
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T14:19:25.899908+00:00
-- url     : https://prove2.me/submissions/5d1b24ea-bdfd-46e9-abe5-7e485d8bf390

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

open SelectiveDisclosure in
theorem solution {Θ A : Type*} [Fintype Θ] [Fintype A] (E : Environment Θ A)
    {v : ℝ} {b : Θ → ℝ} {J : Θ → Option A → ℝ} (hJ : J ∈ LP.jointSet E b)
    (hopt : LP.lpObj E v J = LP.lpVal E v b) (a : A) (hm : 0 < ∑ θ, J θ (some a)) :
    v ≤ E.uBar (fun θ => J θ (some a) / ∑ θ', J θ' (some a)) := by
  classical
  set P := ∑ θ, J θ (some a) with hP
  -- the receiver obeys `a` at the posterior
  have hA : a ∈ E.Astar (fun θ => J θ (some a) / P) := by
    intro a'
    unfold Environment.recvPayoff
    have h := hJ.2.2 a a'
    have e : ∀ c : A, ∑ θ, J θ (some a) / P * E.ur θ c = (∑ θ, J θ (some a) * E.ur θ c) / P := by
      intro c; rw [Finset.sum_div]; congr 1; ext θ; ring
    rw [e, e, div_le_div_iff_of_pos_right hm]
    have : ∑ θ, J θ (some a) * (E.ur θ a - E.ur θ a') =
        ∑ θ, J θ (some a) * E.ur θ a - ∑ θ, J θ (some a) * E.ur θ a' := by
      rw [← Finset.sum_sub_distrib]; congr 1; ext θ; ring
    linarith
  have hus : E.us a ≤ E.uBar (fun θ => J θ (some a) / P) :=
    le_csSup ((Set.toFinite _).image _ |>.bddAbove) ⟨a, hA, rfl⟩
  refine le_trans ?_ hus
  -- move the mass recommending `a` to concealment
  let J' : Θ → Option A → ℝ := fun θ o =>
    if o = some a then 0 else if o = none then J θ none + J θ (some a) else J θ o
  have hmem : J' ∈ LP.jointSet E b := by
    refine ⟨fun θ o => ?_, fun θ => ?_, fun a1 a2 => ?_⟩
    · simp only [J']
      split_ifs
      · exact le_rfl
      · exact add_nonneg (hJ.1 θ _) (hJ.1 θ _)
      · exact hJ.1 θ o
    · rw [← hJ.2.1 θ, Fintype.sum_option, Fintype.sum_option]
      simp only [J', if_neg (Option.some_ne_none a).symm, if_pos rfl]
      have h1 : ∀ x : A, (if some x = some a then (0 : ℝ) else if some x = (none : Option A) then
          J θ none + J θ (some a) else J θ (some x)) = if x = a then 0 else J θ (some x) := by
        intro x; by_cases hx : x = a
        · simp [hx]
        · simp [hx]
      simp only [h1]
      rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]
      have h2 : ∑ x, J θ (some x) = J θ (some a) + ∑ x ∈ Finset.univ.filter (fun x => ¬ x = a),
          J θ (some x) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x => x = a)]
        congr 1
        rw [Finset.filter_eq' Finset.univ a, if_pos (Finset.mem_univ a), Finset.sum_singleton]
      rw [h2, if_pos trivial]; ring
    · simp only [J', Option.some_ne_none, if_false, Option.some.injEq]
      by_cases h1 : a1 = a
      · simp [h1]
      · simp only [h1, if_false]; exact hJ.2.2 a1 a2
  have hbdd : BddAbove (LP.lpObj E v '' LP.jointSet E b) := by
    refine ⟨∑ θ, ∑ o, b θ * |LP.val E v o|, ?_⟩
    rintro _ ⟨K, hK, rfl⟩
    unfold LP.lpObj
    refine Finset.sum_le_sum fun θ _ => Finset.sum_le_sum fun o _ => ?_
    have hle : K θ o ≤ b θ := by
      rw [← hK.2.1 θ]
      exact Finset.single_le_sum (f := fun o => K θ o) (fun o _ => hK.1 θ o) (Finset.mem_univ o)
    calc K θ o * LP.val E v o ≤ K θ o * |LP.val E v o| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (hK.1 θ o)
      _ ≤ b θ * |LP.val E v o| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
  have hle : LP.lpObj E v J' ≤ LP.lpObj E v J := by
    rw [hopt]; exact le_csSup hbdd ⟨J', hmem, rfl⟩
  have hobj : LP.lpObj E v J' = LP.lpObj E v J + P * (v - E.us a) := by
    unfold LP.lpObj
    rw [hP, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [Fintype.sum_option, Fintype.sum_option]
    simp only [J', if_neg (Option.some_ne_none a).symm, if_pos rfl, LP.val]
    have h1 : ∀ x : A, (if some x = some a then (0 : ℝ) else if some x = (none : Option A) then
        J θ none + J θ (some a) else J θ (some x)) * E.us x =
        J θ (some x) * E.us x - if x = a then J θ (some a) * E.us a else 0 := by
      intro x; by_cases hx : x = a
      · subst hx; simp
      · simp [hx]
    simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  rw [hobj] at hle
  have : P * (v - E.us a) ≤ 0 := by linarith
  have := (mul_nonpos_iff.1 this)
  rcases this with ⟨_, h⟩ | ⟨h, _⟩
  · linarith
  · linarith

