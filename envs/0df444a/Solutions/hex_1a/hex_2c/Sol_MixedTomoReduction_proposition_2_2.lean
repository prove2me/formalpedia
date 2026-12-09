-- Prove2me | solution 1 for MixedTomoReduction.proposition_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T18:04:12.787737+00:00
-- url     : https://prove2.me/submissions/86787839-70e0-4013-882b-854951811c1f

import Mathlib
import Definitions.hex_a6.hex_cd.Def_MixedTomoReduction_Tensor

namespace MixedTomoReduction

/-- `Σ π` over the permutations fixing every point `x` with `t ≤ x`. -/
noncomputable def mt22S (n t : ℕ) : SymAlg n :=
  ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin n) => ∀ x : Fin n, t ≤ x.val → π x = x),
    perm π

/-- The factor `e + X_{i+1}` (registers indexed from `0`), and `e` out of range. -/
noncomputable def mt22g (n i : ℕ) : SymAlg n :=
  if h : i < n then 1 + jm n ⟨i, h⟩ else 1

lemma mt22_perm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : perm σ * perm τ = perm (σ * τ) := by
  unfold perm; rw [← map_mul]

lemma mt22_step (n t : ℕ) (ht : t < n) :
    (1 + jm n ⟨t, ht⟩) * mt22S n t = mt22S n (t + 1) := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Fin n, T = ⟨t, ht⟩ := ⟨_, rfl⟩
  have hTv : T.val = t := by rw [hT]
  rw [← hT]
  have h1 : (1 : SymAlg n) + jm n T =
      ∑ j ∈ insert T (Finset.univ.filter (· < T)), perm (Equiv.swap j T) := by
    rw [Finset.sum_insert (by simp), Equiv.swap_self]
    rfl
  rw [h1, mt22S, mt22S, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun p => Equiv.swap p.1 T * p.2)
    (fun π => (π T, Equiv.swap (π T) T * π)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and] at hp ⊢
    obtain ⟨hj, hσ⟩ := hp
    have hjv : j.val ≤ t := by
      rcases hj with rfl | hj
      · exact hTv.le
      · exact (Fin.lt_def.1 hj).le.trans hTv.le
    intro x hx
    rw [Equiv.Perm.mul_apply, hσ x (by omega)]
    exact Equiv.swap_apply_of_ne_of_ne (fun h => by subst h; omega)
      (fun h => by subst h; omega)
  · intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    have hπT : (π T).val ≤ t := by
      by_contra hc
      push Not at hc
      have h2 := hπ (π T) (by omega)
      have h3 : π T = T := π.injective h2
      rw [h3] at hc; omega
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨?_, ?_⟩
    · rcases Nat.lt_or_ge (π T).val t with h | h
      · right; exact Fin.lt_def.2 (by omega)
      · left; exact Fin.ext (by omega)
    · intro x hx
      rw [Equiv.Perm.mul_apply]
      rcases Nat.lt_or_ge t x.val with h | h
      · rw [hπ x (by omega)]
        exact Equiv.swap_apply_of_ne_of_ne (fun h' => by rw [h'] at h; omega)
          (fun h' => by rw [h'] at h; omega)
      · have hxT : x = T := Fin.ext (by omega)
        rw [hxT, Equiv.swap_apply_left]
  · rintro ⟨j, σ⟩ hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp
    have hσT : σ T = T := hp.2 T (by omega)
    simp only [Equiv.Perm.mul_apply, hσT, Equiv.swap_apply_right, Equiv.swap_mul_self_mul]
  · intro π _
    simp only [Equiv.swap_mul_self_mul]
  · rintro ⟨j, σ⟩ _
    exact mt22_perm_mul _ _

lemma mt22_list (n : ℕ) : ∀ t, t ≤ n →
    (List.ofFn fun k : Fin t => mt22g n (t - 1 - k.val)).prod = mt22S n t := by
  intro t
  induction t with
  | zero =>
    intro _
    have hS : Finset.univ.filter
        (fun π : Equiv.Perm (Fin n) => ∀ x : Fin n, 0 ≤ x.val → π x = x) = {1} := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; ext x; simp [h x (Nat.zero_le _)]
      · rintro rfl x _; rfl
    rw [mt22S, hS, Finset.sum_singleton]
    rfl
  | succ t ih =>
    intro ht
    rw [List.ofFn_succ, List.prod_cons]
    have e : (fun i : Fin t => mt22g n (t + 1 - 1 - (Fin.succ i).val)) =
        fun k : Fin t => mt22g n (t - 1 - k.val) := by
      funext i; congr 1; simp only [Fin.val_succ]; omega
    rw [e, ih (by omega)]
    simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    rw [mt22g, dif_pos (by omega)]
    exact mt22_step n t (by omega)

end MixedTomoReduction

open Matrix MeasureTheory MixedCloning.Optimal MixedTomoReduction
open scoped Matrix ComplexConjugate ComplexOrder

set_option linter.unusedVariables false in
theorem solution (n : ℕ) (hn : 1 ≤ n) : jmProduct n = symSum n := by
  have h1 : jmProduct n = (List.ofFn fun k : Fin n => mt22g n (n - 1 - k.val)).prod := by
    unfold jmProduct
    congr 2
    funext k
    rw [mt22g, dif_pos (by omega)]
    congr 2
    ext
    simp only [Fin.val_rev]
    omega
  rw [h1, mt22_list n n le_rfl, mt22S, symSum]
  congr 1
  apply Finset.filter_true_of_mem
  intro π _ x hx
  exact absurd x.isLt (by omega)
