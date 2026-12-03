-- Prove2me | solution 1 for CSPSubsample.claim_4_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:47:53.762956+00:00
-- url     : https://prove2.me/submissions/85b5b6bc-fd70-45d2-824e-b3bce898998c

import Mathlib
import Definitions.hex_af.hex_41.Def_CSPSubsample_multinomialExp


/-!
Induction on `N`, generalizing `g`. Split off the first draw `a`: the counts of `cons a s` are
`c + e_a`. Using `(c+1)_g = (c)_g + g (c)_{g-1}`,
`∏_j (c_j + [a=j])_{g_j} = ∏_j (c_j)_{g_j} + g_a ∏_j (c_j)_{g'_j}` with `g' = update g a (g_a - 1)`.
By the IH, the sum is `Σ_a y_a ((N)_G ∏ y^g + g_a (N)_{G-1} ∏ y^{g'})`, and
`y_a g_a ∏ y^{g'} = g_a ∏ y^g`, `Σ y = 1`, `Σ g_a = G` give `((N)_G + G (N)_{G-1}) ∏ y^g`
`= (N+1)_G ∏ y^g`.
-/

open CSPSubsample

lemma csp43_desc_succ (c g : ℕ) :
    (c + 1).descFactorial g = c.descFactorial g + g * c.descFactorial (g - 1) := by
  cases g with
  | zero => simp
  | succ k =>
    rw [Nat.succ_descFactorial_succ, Nat.descFactorial_succ, Nat.add_sub_cancel]
    rcases Nat.lt_or_ge c k with h | h
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · have : c + 1 = (c - k) + (k + 1) := by omega
      rw [this, add_mul]

lemma csp43_count_cons {N d : ℕ} (a : Fin d) (s : Fin N → Fin d) (j : Fin d) :
    countOf (Fin.cons a s : Fin (N + 1) → Fin d) j = countOf s j + if a = j then 1 else 0 := by
  unfold countOf
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp [add_comm]

lemma csp43_prod_step {d : ℕ} (c g : Fin d → ℕ) (a : Fin d) :
    ∏ j, (((c j + if a = j then 1 else 0).descFactorial (g j) : ℕ) : ℝ) =
      ∏ j, ((c j).descFactorial (g j) : ℝ) +
        (g a : ℝ) * ∏ j, ((c j).descFactorial (Function.update g a (g a - 1) j) : ℝ) := by
  rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a,
    Fintype.prod_eq_mul_prod_compl a (fun j => ((c j).descFactorial _ : ℝ))]
  have hrest : ∀ j ∈ ({a}ᶜ : Finset (Fin d)),
      (((c j + if a = j then 1 else 0).descFactorial (g j) : ℕ) : ℝ) =
        ((c j).descFactorial (g j) : ℝ) := by
    intro j hj
    have : a ≠ j := fun h => by simp [h] at hj
    simp [this]
  have hrest' : ∀ j ∈ ({a}ᶜ : Finset (Fin d)),
      ((c j).descFactorial (Function.update g a (g a - 1) j) : ℝ) =
        ((c j).descFactorial (g j) : ℝ) := by
    intro j hj
    have : j ≠ a := fun h => by simp [h] at hj
    simp [Function.update_of_ne this]
  rw [Finset.prod_congr rfl hrest, Finset.prod_congr rfl hrest']
  simp only [↓reduceIte, Function.update_self]
  rw [csp43_desc_succ]
  push_cast
  ring

lemma csp43_key {d : ℕ} (y : Fin d → ℝ) (g : Fin d → ℕ) (a : Fin d) (N : ℕ) :
    y a * ((g a : ℝ) * ((N.descFactorial (∑ j, Function.update g a (g a - 1) j) : ℝ) *
        ∏ i, y i ^ Function.update g a (g a - 1) i)) =
      (g a : ℝ) * ((N.descFactorial (∑ j, g j - 1) : ℝ) * ∏ i, y i ^ g i) := by
  rcases Nat.eq_zero_or_pos (g a) with h | h
  · simp [h]
  have hs : ∑ j, Function.update g a (g a - 1) j = ∑ j, g j - 1 := by
    rw [Fintype.sum_eq_add_sum_compl a, Fintype.sum_eq_add_sum_compl a g, Function.update_self,
      Finset.sum_congr rfl (fun j hj => Function.update_of_ne
        (fun h' : j = a => by simp [h'] at hj) _ _)]
    omega
  have hp : y a * ∏ i, y i ^ Function.update g a (g a - 1) i = ∏ i, y i ^ g i := by
    rw [Fintype.prod_eq_mul_prod_compl a, Fintype.prod_eq_mul_prod_compl a (fun i => y i ^ g i),
      Function.update_self,
      Finset.prod_congr rfl (fun j hj => by
        rw [Function.update_of_ne (fun h' : j = a => by simp [h'] at hj)])]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h]
  rw [hs, ← hp]; ring

lemma csp43_main (d N : ℕ) (y : Fin d → ℝ) (hy1 : ∑ j, y j = 1) :
    ∀ g : Fin d → ℕ,
    multinomialExp d N y (fun c => ∏ j, ((c j).descFactorial (g j) : ℝ)) =
      (N.descFactorial (∑ j, g j) : ℝ) * ∏ i, y i ^ g i := by
  induction N with
  | zero =>
    intro g
    unfold multinomialExp
    rw [Fintype.sum_unique]
    have hc : ∀ s : Fin 0 → Fin d, ∀ j, countOf s j = 0 := fun s j => by simp [countOf]
    simp only [hc, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    by_cases h : ∀ j, g j = 0
    · simp [h]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have h1 : ∏ i, ((Nat.descFactorial 0 (g i) : ℕ) : ℝ) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj
          simp [hk])
      have h2 : 0 < ∑ i, g i :=
        lt_of_lt_of_le (Nat.pos_of_ne_zero hj) (Finset.single_le_sum (by simp) (Finset.mem_univ j))
      rw [h1, Nat.descFactorial_eq_zero_iff_lt.mpr h2]; simp
  | succ N ih =>
    intro g
    unfold multinomialExp at ih ⊢
    rw [← (Fin.consEquiv fun _ : Fin (N + 1) => Fin d).sum_comp, Fintype.sum_prod_type]
    have hce : ∀ (a : Fin d) (s : Fin N → Fin d),
        (Fin.consEquiv fun _ : Fin (N + 1) => Fin d) (a, s) = Fin.cons a s := fun _ _ => rfl
    simp only [hce, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, csp43_count_cons,
      csp43_prod_step]
    have step : ∀ a : Fin d, ∑ s : Fin N → Fin d, (y a * ∏ t, y (s t)) *
        (∏ j, ((countOf s j).descFactorial (g j) : ℝ) + (g a : ℝ) *
          ∏ j, ((countOf s j).descFactorial (Function.update g a (g a - 1) j) : ℝ)) =
        y a * ((N.descFactorial (∑ j, g j) : ℝ) * ∏ i, y i ^ g i) +
          (g a : ℝ) * ((N.descFactorial (∑ j, g j - 1) : ℝ) * ∏ i, y i ^ g i) := by
      intro a
      rw [← csp43_key, ← ih g, ← ih (Function.update g a (g a - 1)), Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [Finset.sum_congr rfl fun a _ => step a, Finset.sum_add_distrib, ← Finset.sum_mul,
      hy1, ← Finset.sum_mul, ← Nat.cast_sum, csp43_desc_succ]
    push_cast; ring

theorem solution (d N : ℕ) (y : Fin d → ℝ) (hy0 : ∀ j, 0 ≤ y j) (hy1 : ∑ j, y j = 1)
    (g : Fin d → ℕ) :
    multinomialExp d N y (fun c => ∏ j, ((c j).descFactorial (g j) : ℝ)) =
      (N.descFactorial (∑ j, g j) : ℝ) * ∏ i, y i ^ g i :=
  csp43_main d N y hy1 g
