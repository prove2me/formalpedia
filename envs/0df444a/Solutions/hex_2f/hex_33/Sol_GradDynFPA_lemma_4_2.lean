-- Prove2me | solution 1 for GradDynFPA.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:09:46.508095+00:00
-- url     : https://prove2.me/submissions/8f7ab7a0-1821-46b2-8df8-484594f31a62

import Mathlib
import Definitions.hex_d8.hex_c2.Def_GradDynFPA_mixedUtil
import Definitions.hex_ef.hex_53.Def_GradDynFPA_EliminatesViaPotential
import Definitions.hex_05.hex_3f.Def_GradDynFPA_gS
import Theorems.hex_49.hex_48.Thm_GradDynFPA_vgrad_gS

open GradDynFPA Finset

namespace L42

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)]

/-- Shifting player `i`'s action inside a sum over a fibre. -/
lemma shift (x : Profile A) (i : ι) (b b' : A i) (f : (∀ j, A j) → ℝ) :
    ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b),
        (∏ j ∈ univ.erase i, x j (a j)) * f (Function.update a i b') =
      ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b'),
        (∏ j ∈ univ.erase i, x j (a j)) * f a := by
  refine sum_nbij' (fun a => Function.update a i b') (fun a => Function.update a i b)
    ?_ ?_ ?_ ?_ ?_
  · intro a ha; simp
  · intro a ha; simp
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    funext j; by_cases hj : j = i
    · subst hj; simp [ha]
    · simp [Function.update_of_ne hj]
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    funext j; by_cases hj : j = i
    · subst hj; simp [ha]
    · simp [Function.update_of_ne hj]
  · intro a _
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]

end L42

open L42 in
theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] (u : ι → (∀ i, A i) → ℝ) (i : ι)
    (S : Finset (A i)) (hS' : S ⊂ univ) (c : A i → ℝ) (hc : ∀ a ∈ S, c a = 0)
    (x : Profile A) (hx : x ∈ mixedProfiles A) (hpos : 0 < ∑ a ∈ S, x i a) :
    dotp (vgrad (gS S c) (x i)) (utilGrad u i x) =
      ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i ∈ S), (∏ j, x j (a j)) *
        (∑ a' ∈ univ \ S, u i (Function.update a i a') *
            ((1 - ∑ b, c b * x i b) / ((univ \ S).card : ℝ) -
              c a' * hS S (x i) / ∑ b ∈ S, x i b) -
          u i a * (1 - ∑ b, c b * x i b)) := by
  set σ := ∑ b ∈ S, x i b with hσ
  set m : ℝ := ((univ \ S).card : ℝ) with hm
  set K := 1 - ∑ b, c b * x i b with hK
  set H := hS S (x i) with hH
  set U := utilGrad u i x with hU
  set P : (∀ j, A j) → ℝ := fun a => ∏ j ∈ univ.erase i, x j (a j) with hP
  have hσ' : 1 - ∑ b ∈ univ \ S, x i b = σ := by
    have := sum_sdiff (subset_univ S) (f := x i)
    rw [(hx i).2] at this; linarith
  set k : A i → ℝ := fun a' => K / m - c a' * H / σ with hk
  -- left-hand side
  have hL : dotp (vgrad (gS S c) (x i)) U =
      -K * ∑ b ∈ S, x i b * U b + K * (σ / m) * ∑ b ∈ univ \ S, U b -
        H * ∑ b ∈ univ \ S, c b * U b := by
    unfold dotp
    simp only [(vgrad_gS S c (x i)).2, hσ']
    rw [← sum_sdiff (subset_univ S)]
    have h1 : ∑ b ∈ S, (K * (if b ∈ S then -x i b else σ / m) - H * c b) * U b =
        -K * ∑ b ∈ S, x i b * U b := by
      rw [mul_sum]
      refine sum_congr rfl fun b hb => ?_
      rw [if_pos hb, hc b hb]; ring
    have h2 : ∑ b ∈ univ \ S, (K * (if b ∈ S then -x i b else σ / m) - H * c b) * U b =
        K * (σ / m) * ∑ b ∈ univ \ S, U b - H * ∑ b ∈ univ \ S, c b * U b := by
      rw [mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun b hb => ?_
      rw [if_neg (mem_sdiff.1 hb).2]; ring
    rw [h1, h2]; ring
  rw [hL]
  -- right-hand side, fibre by fibre
  have hfib : ∀ b ∈ S, ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b), (∏ j, x j (a j)) *
      (∑ a' ∈ univ \ S, u i (Function.update a i a') * k a' - u i a * K) =
      x i b * (∑ a' ∈ univ \ S, k a' * U a' - K * U b) := by
    intro b _
    have hprod : ∀ a ∈ univ.filter (fun a : (∀ j, A j) => a i = b),
        (∏ j, x j (a j)) = x i b * P a := by
      intro a ha
      rw [(mem_filter.1 ha).2.symm, ← mul_prod_erase univ _ (mem_univ i)]
    rw [sum_congr rfl (fun a ha => by rw [hprod a ha]), mul_sub, mul_sum]
    simp only [mul_sub, mul_sum, sum_sub_distrib]
    congr 1
    · rw [sum_comm]
      refine sum_congr rfl fun a' _ => ?_
      have := shift x i b a' (fun a => u i a)
      simp only [hU, utilGrad]
      rw [← this, mul_sum, mul_sum]
      exact sum_congr rfl fun a _ => by simp only [hP]; ring
    · simp only [hU, utilGrad, mul_sum]
      exact sum_congr rfl fun a _ => by simp only [hP]; ring
  have hR : ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i ∈ S), (∏ j, x j (a j)) *
        (∑ a' ∈ univ \ S, u i (Function.update a i a') * k a' - u i a * K) =
      ∑ b ∈ S, x i b * (∑ a' ∈ univ \ S, k a' * U a' - K * U b) := by
    rw [← sum_fiberwise_of_maps_to (g := fun a : (∀ j, A j) => a i) (t := S)
      (fun a ha => (mem_filter.1 ha).2)]
    refine sum_congr rfl fun b hb => ?_
    rw [← hfib b hb]
    congr 1
    ext a; simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨h ▸ hb, h⟩
  have hR' : ∑ a ∈ univ.filter (fun a : (∀ j, A j) => a i ∈ S), (∏ j, x j (a j)) *
        (∑ a' ∈ univ \ S, u i (Function.update a i a') * (K / m - c a' * H / σ) - u i a * K) =
      ∑ b ∈ S, x i b * (∑ a' ∈ univ \ S, k a' * U a' - K * U b) := hR
  rw [hR']
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  have hσ0 : σ ≠ 0 := hpos.ne'
  have : ∑ a' ∈ univ \ S, k a' * U a' =
      K / m * ∑ b ∈ univ \ S, U b - H / σ * ∑ b ∈ univ \ S, c b * U b := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by simp only [hk]; ring
  rw [this, ← hσ]
  have e1 : ∑ b ∈ S, x i b * (K * U b) = K * ∑ b ∈ S, x i b * U b := by
    rw [mul_sum]; exact sum_congr rfl fun b _ => by ring
  rw [e1]
  field_simp
  ring
