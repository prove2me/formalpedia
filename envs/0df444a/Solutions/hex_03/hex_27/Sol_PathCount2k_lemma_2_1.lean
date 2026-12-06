-- Prove2me | solution 1 for PathCount2k.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T07:18:00.094036+00:00
-- url     : https://prove2.me/submissions/8209fe8f-1edc-4a4d-9e4a-be6d09e56869

import Mathlib
import Definitions.hex_31.hex_01.Def_PathCount2k_Graph
import Definitions.hex_90.hex_9a.Def_PathCount2k_Exterior

set_option autoImplicit false

namespace PC21
open Finset PathCount2k

/-- number of inversions of a tuple -/
def invc {p k : ℕ} (f : Fin p → Fin k) : ℕ :=
  ∑ b : Fin p, ∑ a : Fin p, if a < b ∧ f b < f a then 1 else 0

lemma invc_snoc {p k : ℕ} (f : Fin p → Fin k) (j : Fin k) :
    invc (Fin.snoc f j : Fin (p+1) → Fin k) =
      invc f + ∑ a : Fin p, if j < f a then 1 else 0 := by
  unfold invc
  have h1 : ∀ a : Fin p, ¬ (Fin.last p < Fin.castSucc a) :=
    fun a h => absurd h (not_lt.2 (Fin.castSucc_lt_last a).le)
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.castSucc_lt_castSucc_iff, Fin.castSucc_lt_last, true_and, lt_irrefl, false_and,
    if_false, add_zero, h1]

lemma inv_img {p k : ℕ} (f : Fin p → Fin k) (hf : Function.Injective f) (j : Fin k) :
    inv (univ.image f) {j} = ∑ a : Fin p, if j < f a then 1 else 0 := by
  unfold inv
  rw [card_filter, sum_product, sum_image (fun x _ y _ h => hf h)]
  simp only [sum_singleton]

lemma img_snoc {p k : ℕ} (f : Fin p → Fin k) (j : Fin k) :
    univ.image (Fin.snoc f j : Fin (p+1) → Fin k) = insert j (univ.image f) := by
  ext x; simp [Fin.exists_fin_succ', or_comm, eq_comm]

lemma inj_snoc {p k : ℕ} (f : Fin p → Fin k) (j : Fin k) :
    Function.Injective (Fin.snoc f j : Fin (p+1) → Fin k) ↔
      Function.Injective f ∧ j ∉ univ.image f := by
  rw [← Set.injOn_univ, ← Set.injOn_univ]
  constructor
  · intro h
    refine ⟨fun a _ b _ hab => ?_, ?_⟩
    · have := h (Set.mem_univ (Fin.castSucc a)) (Set.mem_univ (Fin.castSucc b)) (by simpa using hab)
      exact Fin.castSucc_injective _ this
    · simp only [mem_image, mem_univ, true_and, not_exists]
      intro a ha
      have := h (Set.mem_univ (Fin.castSucc a)) (Set.mem_univ (Fin.last p)) (by simpa using ha)
      exact (Fin.castSucc_lt_last a).ne this
  · rintro ⟨h1, h2⟩ a _ b _ hab
    simp only [mem_image, mem_univ, true_and, not_exists] at h2
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp_all [h1.eq_iff]


lemma fold_eq {R : Type*} [CommRing R] {k : ℕ} : ∀ (p : ℕ) (ys : Fin p → Fin k → R)
    (S : Finset (Fin k)),
    (List.ofFn fun i : Fin p => vec (ys i)).foldl wedge (basis ∅) S =
      ∑ f : Fin p → Fin k, if Function.Injective f ∧ univ.image f = S then
        (-1 : R) ^ (invc f) * ∏ i, ys i (f i) else 0
  | 0, ys, S => by
    simp [basis, invc, eq_comm, Function.injective_of_subsingleton]
  | p+1, ys, S => by
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have IH : (List.ofFn fun i : Fin p => vec (ys (Fin.castSucc i))).foldl wedge (basis ∅) =
        fun S => ∑ f : Fin p → Fin k, if Function.Injective f ∧ univ.image f = S then
          (-1 : R) ^ (invc f) * ∏ i, ys (Fin.castSucc i) (f i) else 0 :=
      funext (fold_eq p (fun i => ys (Fin.castSucc i)))
    rw [IH]
    rw [← (Fin.snocEquiv (fun _ => Fin k)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, inj_snoc, img_snoc, invc_snoc,
      Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
    unfold wedge vec
    beta_reduce
    set y := ys (Fin.last p)
    set c : (Fin p → Fin k) → R := fun f => (-1 : R) ^ (invc f) * ∏ i, ys (Fin.castSucc i) (f i)
      with hc
    have step1 : ∀ A B : Finset (Fin k),
        (if Disjoint A B ∧ A ∪ B = S then
          (-1 : R) ^ inv A B *
            (∑ f : Fin p → Fin k, if Function.Injective f ∧ univ.image f = A then c f else 0) *
            ∑ j, (if B = {j} then y j else 0) else 0) =
        ∑ j, ∑ f : Fin p → Fin k, if B = {j} then (if A = univ.image f then
          (if Disjoint A B ∧ A ∪ B = S ∧ Function.Injective f then
            (-1 : R) ^ inv A B * c f * y j else 0) else 0) else 0 := by
      intro A B
      by_cases hD : Disjoint A B ∧ A ∪ B = S
      · rw [if_pos hD, Finset.mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun f _ => ?_
        by_cases h1 : B = {j}
        · subst h1
          by_cases h2 : A = univ.image f
          · subst h2
            by_cases h3 : Function.Injective f <;> simp [hD, h3]
          · have h2' : ¬ univ.image f = A := fun h => h2 h.symm
            simp [h2, h2']
        · simp [h1]
      · rw [if_neg hD]
        symm
        refine sum_eq_zero fun j _ => sum_eq_zero fun f _ => ?_
        have : ¬(Disjoint A B ∧ A ∪ B = S ∧ Function.Injective f) := fun h => hD ⟨h.1, h.2.1⟩
        simp [this]
    refine (sum_congr rfl fun A _ => sum_congr rfl fun B _ => step1 A B).trans ?_
    have sw : ∀ A : Finset (Fin k), ∀ F : Finset (Fin k) → Fin k → (Fin p → Fin k) → R,
        ∑ B, ∑ j, ∑ f, F B j f = ∑ j, ∑ f, ∑ B, F B j f := fun A F => by
      rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
    rw [sum_congr rfl fun A _ => sw A _, sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    simp only [sum_ite_eq', mem_univ, if_true]
    by_cases hf : Function.Injective f
    · rw [inv_img f hf j, hc]
      have e1 : Disjoint (univ.image f) {j} ↔ j ∉ univ.image f := disjoint_singleton_right
      have e2 : univ.image f ∪ {j} = insert j (univ.image f) := by
        rw [union_comm]; rfl
      simp only [e1, e2, hf, true_and, and_true, pow_add]
      split_ifs <;> ring
    · simp [hf]

lemma sign_eq_signAux' {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign σ = Equiv.Perm.signAux σ := by
  refine Equiv.Perm.swap_induction_on σ (by simp) ?_
  intro f x y hxy ih
  rw [Equiv.Perm.sign_mul, Equiv.Perm.signAux_mul, ih, Equiv.Perm.sign_swap hxy,
    Equiv.Perm.signAux_swap hxy]

lemma sign_eq_pow {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Equiv.Perm.sign σ : ℤˣ) : ℤ) = (-1) ^ (invc ⇑σ) := by
  rw [sign_eq_signAux', Equiv.Perm.signAux, Units.coe_prod]
  have : ∀ x : (Σ _ : Fin n, Fin n),
      (((if σ x.1 ≤ σ x.2 then -1 else 1 : ℤˣ)) : ℤ) = if σ x.1 ≤ σ x.2 then -1 else 1 := by
    intro x; split_ifs <;> simp
  rw [prod_congr rfl fun x _ => this x, prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  have hset : (Equiv.Perm.finPairsLT n).filter (fun x => σ x.1 ≤ σ x.2) =
      univ.filter (fun x : (Σ _ : Fin n, Fin n) => x.2 < x.1 ∧ σ x.1 < σ x.2) := by
    ext x
    simp only [mem_filter, Equiv.Perm.mem_finPairsLT, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, lt_of_le_of_ne h2 (fun h => h1.ne (σ.injective h).symm)⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, h2.le⟩
  rw [hset, card_filter, ← univ_sigma_univ, sum_sigma]
  rfl

theorem main {R : Type*} [CommRing R] {n k : ℕ} (g : Fin n → Fin k → R) (P : Fin k → Fin n) :
    Phi g P = Delta g P • (basis Finset.univ : Ext R k) := by
  funext S
  unfold Phi
  rw [fold_eq k (fun i => g (P i)) S]
  have himg : ∀ f : Fin k → Fin k, Function.Injective f → univ.image f = univ := fun f hf =>
    image_univ_of_surjective (Finite.injective_iff_surjective.1 hf)
  simp only [Pi.smul_apply, basis, smul_eq_mul]
  by_cases hS : S = univ
  · subst hS
    simp only [if_true, mul_one]
    have e : ∀ f : Fin k → Fin k, (Function.Injective f ∧ univ.image f = univ) ↔
        Function.Injective f := fun f => ⟨fun h => h.1, fun h => ⟨h, himg f h⟩⟩
    simp only [e]
    rw [Delta, Matrix.det_apply', ← sum_filter]
    symm
    refine sum_bij (fun σ _ => ⇑σ) (fun σ _ => by simpa using σ.injective)
      (fun a _ b _ h => Equiv.ext (congrFun h)) (fun f hf => ?_) (fun σ _ => ?_)
    · simp only [mem_filter, mem_univ, true_and] at hf
      exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), mem_univ _, rfl⟩
    · simp only [Matrix.of_apply]
      congr 1
      rw [sign_eq_pow]; push_cast; rfl
  · rw [if_neg hS, mul_zero]
    refine sum_eq_zero fun f _ => ?_
    rw [if_neg]
    rintro ⟨hf, h⟩
    exact hS (h ▸ himg f hf)

end PC21

open PC21 in
theorem solution {R : Type*} [CommRing R] (n : ℕ) (E : Finset (Fin n × Fin n)) (k : ℕ)
    (g : Fin n → Fin k → R) (P : Fin k → Fin n) (hP : P ∈ PathCount2k.paths n E k) :
    PathCount2k.Phi g P = PathCount2k.Delta g P • (PathCount2k.basis Finset.univ : PathCount2k.Ext R k) :=
  main g P

#print axioms solution
