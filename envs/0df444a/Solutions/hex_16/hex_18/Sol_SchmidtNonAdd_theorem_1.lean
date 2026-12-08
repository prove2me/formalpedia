-- Prove2me | solution 1 for SchmidtNonAdd.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:20:57.575891+00:00
-- url     : https://prove2.me/submissions/ae0c84d0-a934-4033-a840-f4c98d310c58

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Theorems.hex_72.hex_98.Thm_SchmidtNonAdd_eq_18

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

open SchmidtNonAdd

private lemma omega_apply (α : ℝ) (a b : Fin 2) :
    omega α a b = if a = b then ((1 / 2 : ℝ) : ℂ) else ((α / 2 : ℝ) : ℂ) := by
  have hsqrt : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmax : maxCoh 2 a b = ((1 / 2 : ℝ) : ℂ) := by
    simp only [maxCoh, proj, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hsqrt
  simp only [omega, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hmax]
  split_ifs
  · push_cast; ring
  · push_cast; ring

private lemma coherenceRankVec_comp_equiv {ι κ : Type*} (e : κ ≃ ι) (v : ι → ℂ) :
    coherenceRankVec (v ∘ e) = coherenceRankVec v := by
  simp only [coherenceRankVec]
  have hsupp : Function.support (v ∘ e) = e ⁻¹' Function.support v := by
    ext x
    simp [Function.mem_support]
  rw [hsupp, ← e.image_symm_eq_preimage]
  exact Set.ncard_image_of_injective _ e.symm.injective

private lemma coherenceNumber_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (ρ : Matrix ι ι ℂ) :
    coherenceNumber (ρ.reindex e e) = coherenceNumber ρ := by
  unfold coherenceNumber
  congr 1
  ext k
  constructor
  · rintro ⟨m, v, hrank, hdecomp⟩
    refine ⟨m, fun a => v a ∘ e, fun a => ?_, ?_⟩
    · rw [coherenceRankVec_comp_equiv]
      exact hrank a
    · ext i j
      have h := congr_fun (congr_fun hdecomp (e i)) (e j)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, proj] using h
  · rintro ⟨m, v, hrank, hdecomp⟩
    refine ⟨m, fun a => v a ∘ e.symm, fun a => ?_, ?_⟩
    · rw [coherenceRankVec_comp_equiv]
      exact hrank a
    · ext i j
      have h := congr_fun (congr_fun hdecomp (e.symm i)) (e.symm j)
      simpa [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply, proj] using h

private lemma tensorPow_omega_eq (n : ℕ) (α : ℝ) (x y : Fin n → Fin 2) :
    tensorPow (omega α) n x y =
      ((∏ k : Fin n, (if x k = y k then (1 / 2 : ℝ) else α / 2) : ℝ) : ℂ) := by
  simp only [tensorPow, Matrix.of_apply, omega_apply, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro k _
  split_ifs <;> rfl

private lemma tensorPow_omega_real_nonneg (n : ℕ) (α : ℝ) (hα0 : 0 ≤ α) (x y : Fin n → Fin 2) :
    0 ≤ ∏ k : Fin n, (if x k = y k then (1 / 2 : ℝ) else α / 2) := by
  apply Finset.prod_nonneg
  intro k _
  split_ifs <;> linarith

private lemma tensorPow_omega_symm (n : ℕ) (α : ℝ) (x y : Fin n → Fin 2) :
    (∏ k : Fin n, (if x k = y k then (1 / 2 : ℝ) else α / 2)) =
      (∏ k : Fin n, (if y k = x k then (1 / 2 : ℝ) else α / 2)) := by
  apply Finset.prod_congr rfl
  intro k _
  by_cases h : x k = y k
  · simp [h]
  · simp [h, Ne.symm h]

private lemma sum_tensorPow_omega_row (n : ℕ) (α : ℝ) (x : Fin n → Fin 2) :
    ∑ y : Fin n → Fin 2, (∏ k : Fin n, (if x k = y k then (1 / 2 : ℝ) else α / 2)) =
      ((1 + α) / 2) ^ n := by
  rw [← Fintype.prod_sum (fun k (b : Fin 2) => if x k = b then (1 / 2 : ℝ) else α / 2)]
  have hterm : ∀ k : Fin n,
      (∑ b : Fin 2, if x k = b then (1 / 2 : ℝ) else α / 2) = (1 + α) / 2 := by
    intro k
    rw [Fin.sum_univ_two]
    match h : x k with
    | ⟨0, _⟩ => simp; ring
    | ⟨1, _⟩ => simp; ring
  simp_rw [hterm]
  simp [div_pow]

private lemma coherenceNumber_tensorPow_omega_eq_two (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α)
    (hα : α ≤ (2 : ℝ) ^ ((1 : ℝ) / n) - 1) :
    coherenceNumber (tensorPow (omega α) n) = 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1α_pos : 0 < 1 + α := by linarith
  have hpow_le : (1 + α) ^ n ≤ 2 := by
    have h1 : 1 + α ≤ (2 : ℝ) ^ ((1 : ℝ) / n) := by linarith
    calc (1 + α) ^ n
        ≤ ((2 : ℝ) ^ ((1 : ℝ) / n)) ^ n := pow_le_pow_left₀ h1α_pos.le h1 n
      _ = (2 : ℝ) ^ (((1 : ℝ) / n) * (n : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      _ = (2 : ℝ) ^ (1 : ℝ) := by rw [one_div_mul_cancel hn_pos.ne']
      _ = 2 := Real.rpow_one 2
  have hα1 : α ≤ 1 := by
    have h1n : (1 : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) hn_pos.le
    have h2le : (2 : ℝ) ^ ((1 : ℝ) / n) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1n
    rw [Real.rpow_one] at h2le
    linarith
  -- Lower bound from eq_18
  have hlb : 2 ≤ coherenceNumber (tensorPow (omega α) n) := by
    have h18 := (SchmidtNonAdd.eq_18 n α hα0.le hα1).2
    have hgt1 : (1 : ℝ) < (1 + α) ^ n := one_lt_pow₀ (by linarith) (by omega)
    have hgt1' : (1 : ℝ) < (coherenceNumber (tensorPow (omega α) n) : ℝ) := lt_of_lt_of_le hgt1 h18
    have hnat : 1 < coherenceNumber (tensorPow (omega α) n) := by exact_mod_cast hgt1'
    omega
  -- Upper bound via explicit coherence-rank-2 decomposition
  have hub : coherenceNumber (tensorPow (omega α) n) ≤ 2 := by
    apply Nat.sInf_le
    let I := Fin n → Fin 2
    let f : I → I → ℝ := fun x y => ∏ k : Fin n, (if x k = y k then (1 / 2 : ℝ) else α / 2)
    let rem : ℝ := (2 - (1 + α) ^ n) / 2 ^ n
    have hrem_nonneg : 0 ≤ rem := div_nonneg (by linarith) (by positivity)
    let idxEquiv : (I × I ⊕ I) ≃ Fin (Fintype.card (I × I ⊕ I)) := Fintype.equivFin (I × I ⊕ I)
    let w : (I × I ⊕ I) → I → ℂ := fun s x =>
      match s with
      | Sum.inl (a, b) =>
          if a = b then 0
          else if x = a ∨ x = b then ((Real.sqrt (f a b / 2) : ℝ) : ℂ) else 0
      | Sum.inr a =>
          if x = a then ((Real.sqrt rem : ℝ) : ℂ) else 0
    refine ⟨Fintype.card (I × I ⊕ I), fun t => w (idxEquiv.symm t), ?_, ?_⟩
    · intro t
      dsimp only
      cases h : idxEquiv.symm t with
      | inl p =>
        rcases p with ⟨a, b⟩
        by_cases hab : a = b
        · have hsupp : Function.support (w (Sum.inl (a, b))) = ∅ := by
            ext x; simp [w, hab]
          rw [coherenceRankVec, hsupp, Set.ncard_empty]
          omega
        · have hsub : Function.support (w (Sum.inl (a, b))) ⊆ ({a, b} : Set I) := by
            intro x hx
            simp only [Function.mem_support, w, hab, ↓reduceIte] at hx
            by_contra hnot
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
            simp [hnot] at hx
          calc coherenceRankVec (w (Sum.inl (a, b)))
              ≤ ({a, b} : Set I).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
            _ ≤ 2 := by
                calc ({a, b} : Set I).ncard
                    ≤ ({a} : Set I).ncard + ({b} : Set I).ncard := by
                      rw [← Set.singleton_union]; exact Set.ncard_union_le _ _
                  _ = 2 := by simp
      | inr a =>
        have hsub : Function.support (w (Sum.inr a)) ⊆ ({a} : Set I) := by
          intro x hx
          simp only [Function.mem_support, w] at hx
          by_contra hnot
          simp only [Set.mem_singleton_iff] at hnot
          simp [hnot] at hx
        calc coherenceRankVec (w (Sum.inr a))
            ≤ ({a} : Set I).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ = 1 := Set.ncard_singleton a
          _ ≤ 2 := by omega
    · ext x y
      rw [tensorPow_omega_eq, Matrix.sum_apply]
      rw [Fintype.sum_equiv idxEquiv.symm _ (fun s => proj (w s) x y) (fun _ => rfl)]
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have hsq_f : ∀ a b : I,
          ((Real.sqrt (f a b / 2) : ℝ) : ℂ) * star ((Real.sqrt (f a b / 2) : ℝ) : ℂ) =
            ((f a b / 2 : ℝ) : ℂ) := by
        intro a b
        simp only [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        exact Real.mul_self_sqrt (div_nonneg (tensorPow_omega_real_nonneg n α hα0.le a b) (by norm_num))
      have hsq_rem : ((Real.sqrt rem : ℝ) : ℂ) * star ((Real.sqrt rem : ℝ) : ℂ) = (rem : ℂ) := by
        simp only [Complex.star_def, Complex.conj_ofReal]
        norm_cast
        exact Real.mul_self_sqrt hrem_nonneg
      by_cases hxy : x = y
      · subst hxy
        -- Diagonal entry (x, x)
        have hinr : (∑ a : I, proj (w (Sum.inr a)) x x) = (rem : ℂ) := by
          trans (∑ a : I, if x = a then (rem : ℂ) else 0)
          · apply Finset.sum_congr rfl
            intro a _
            simp only [proj, Matrix.of_apply, w]
            split_ifs
            · exact hsq_rem
            · simp
          · simp
        have hinl : (∑ a : I, ∑ b : I, proj (w (Sum.inl (a, b))) x x) =
            ∑ a : I, ∑ b : I, if a ≠ b ∧ (x = a ∨ x = b) then ((f a b / 2 : ℝ) : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          simp only [proj, Matrix.of_apply, w]
          by_cases hab : a = b
          · simp [hab]
          · by_cases hmem : x = a ∨ x = b
            · simp only [hab, ↓reduceIte, hmem, ne_eq, not_false_eq_true, and_self]
              exact hsq_f a b
            · simp [hab, hmem]
        have hpart : ∀ a b : I,
            (if a ≠ b ∧ (x = a ∨ x = b) then ((f a b / 2 : ℝ) : ℂ) else 0) =
              (if a = x ∧ b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0) +
              (if b = x ∧ a ≠ x then ((f a x / 2 : ℝ) : ℂ) else 0) := by
          intro a b
          by_cases hax : a = x <;> by_cases hbx : b = x
          · subst hax; subst hbx; simp
          · subst hax; simp [Ne.symm hbx, hbx]
          · subst hbx; simp [hax, Ne.symm hax]
          · simp [Ne.symm hax, Ne.symm hbx, hax, hbx]
        rw [hinl, hinr]
        simp_rw [hpart, Finset.sum_add_distrib]
        have hsum1 : (∑ a : I, ∑ b : I, if a = x ∧ b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0) =
            ∑ b : I, if b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0 := by
          trans (∑ a : I, if a = x then ∑ b : I, if b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0 else 0)
          · apply Finset.sum_congr rfl
            intro a _
            by_cases hax : a = x
            · simp [hax]
            · simp [hax]
          · simp
        have hsum2 : (∑ a : I, ∑ b : I, if b = x ∧ a ≠ x then ((f a x / 2 : ℝ) : ℂ) else 0) =
            ∑ a : I, if a ≠ x then ((f x a / 2 : ℝ) : ℂ) else 0 := by
          rw [Finset.sum_comm]
          trans (∑ b : I, if b = x then ∑ a : I, if a ≠ x then ((f a x / 2 : ℝ) : ℂ) else 0 else 0)
          · apply Finset.sum_congr rfl
            intro b _
            by_cases hbx : b = x
            · simp [hbx]
            · simp [hbx]
          · simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            apply Finset.sum_congr rfl
            intro a _
            split_ifs
            · congr 1; exact_mod_cast congr_arg (· / 2) (tensorPow_omega_symm n α a x)
            · rfl
        rw [hsum1, hsum2, ← Finset.sum_add_distrib]
        have hrow_ne : (∑ b : I, ((if b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0) +
            (if b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0))) =
            ((((1 + α) / 2) ^ n - (1 / 2 : ℝ) ^ n : ℝ) : ℂ) := by
          have h1 : ∀ b : I, (if b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0) +
              (if b ≠ x then ((f x b / 2 : ℝ) : ℂ) else 0) =
              ((if b ≠ x then f x b else 0 : ℝ) : ℂ) := by
            intro b
            split_ifs <;> push_cast <;> ring
          simp_rw [h1, ← Complex.ofReal_sum]
          congr 1
          have hfull := sum_tensorPow_omega_row n α x
          have hfx : f x x = (1 / 2 : ℝ) ^ n := by
            simp [f]
          have hsplit : ∑ b : I, f x b = (∑ b : I, if b ≠ x then f x b else 0) + f x x := by
            have := Finset.sum_add_sum_compl ({x} : Finset I) (fun b => f x b)
            rw [← this]
            have hcompl : ∑ b ∈ ({x} : Finset I)ᶜ, f x b = ∑ b : I, if b ≠ x then f x b else 0 := by
              rw [← Finset.sum_filter]
              congr 1
              ext b
              simp [Finset.mem_compl, Finset.mem_singleton]
            rw [hcompl, Finset.sum_singleton, add_comm]
          linarith
        rw [hrow_ne]
        simp only [↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        norm_cast
        simp only [rem, one_pow, div_pow]
        ring
      · -- Off-diagonal entry (x, y) with x ≠ y
        have hinr : (∑ a : I, proj (w (Sum.inr a)) x y) = 0 := by
          apply Finset.sum_eq_zero
          intro a _
          simp only [proj, Matrix.of_apply, w]
          by_cases hxa : x = a
          · subst hxa
            have hyx : y ≠ x := Ne.symm hxy
            simp [hyx]
          · simp [hxa]
        have hinl : (∑ a : I, ∑ b : I, proj (w (Sum.inl (a, b))) x y) =
            ∑ a : I, ∑ b : I, if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then ((f a b / 2 : ℝ) : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro b _
          simp only [proj, Matrix.of_apply, w]
          by_cases hab : a = b
          · subst hab
            have hfalse : ¬ ((a = x ∧ a = y) ∨ (a = y ∧ a = x)) := by
              rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
              · exact hxy rfl
              · exact hxy rfl
            simp [hfalse]
          · by_cases hcase : (a = x ∧ b = y) ∨ (a = y ∧ b = x)
            · rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · simp only [hab, ↓reduceIte, true_or, or_true, and_true]
                exact hsq_f a b
              · simp only [hab, ↓reduceIte, or_true, true_or, and_true]
                exact hsq_f a b
            · have hzero : ¬ ((x = a ∨ x = b) ∧ (y = a ∨ y = b)) := by
                rintro ⟨hx, hy⟩
                rcases hx with rfl | rfl <;> rcases hy with hy | hy
                · exact hxy hy.symm
                · exact hcase (Or.inl ⟨rfl, hy.symm⟩)
                · exact hcase (Or.inr ⟨hy.symm, rfl⟩)
                · exact hxy hy.symm
              by_cases hx : x = a ∨ x = b
              · have hy : ¬ (y = a ∨ y = b) := fun hy => hzero ⟨hx, hy⟩
                simp [hab, hx, hy, hcase]
              · simp [hab, hx, hcase]
        rw [hinl, hinr, add_zero]
        have hdisj : ∀ a b : I,
            (if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then ((f a b / 2 : ℝ) : ℂ) else 0) =
              (if a = x ∧ b = y then ((f x y / 2 : ℝ) : ℂ) else 0) +
              (if a = y ∧ b = x then ((f y x / 2 : ℝ) : ℂ) else 0) := by
          intro a b
          by_cases h1 : a = x ∧ b = y
          · rcases h1 with ⟨rfl, rfl⟩
            have h2 : ¬ (a = b ∧ b = a) := fun h => hxy h.1
            simp [h2]
          · by_cases h2 : a = y ∧ b = x
            · rcases h2 with ⟨rfl, rfl⟩
              simp [h1]
            · simp [h1, h2]
        simp_rw [hdisj, Finset.sum_add_distrib]
        have hs1 : (∑ a : I, ∑ b : I, if a = x ∧ b = y then ((f x y / 2 : ℝ) : ℂ) else 0) =
            ((f x y / 2 : ℝ) : ℂ) := by
          trans (∑ a : I, if a = x then ∑ b : I, if b = y then ((f x y / 2 : ℝ) : ℂ) else 0 else 0)
          · apply Finset.sum_congr rfl; intro a _
            by_cases hax : a = x <;> simp [hax]
          · simp
        have hs2 : (∑ a : I, ∑ b : I, if a = y ∧ b = x then ((f y x / 2 : ℝ) : ℂ) else 0) =
            ((f y x / 2 : ℝ) : ℂ) := by
          trans (∑ a : I, if a = y then ∑ b : I, if b = x then ((f y x / 2 : ℝ) : ℂ) else 0 else 0)
          · apply Finset.sum_congr rfl; intro a _
            by_cases hay : a = y <;> simp [hay]
          · simp
        rw [hs1, hs2]
        change ((f x y : ℝ) : ℂ) = _
        have hsymm : f y x = f x y := tensorPow_omega_symm n α y x
        rw [hsymm]
        push_cast
        ring
  omega

theorem solution (n : ℕ) (hn : 1 ≤ n) (α : ℝ) (hα0 : 0 < α)
    (hα : α ≤ (2 : ℝ) ^ ((1 : ℝ) / n) - 1) :
    coherenceNumber (tensorPow (omega α) n) = 2 ∧ coherenceNumber (omega α) = 2 := by
  refine ⟨coherenceNumber_tensorPow_omega_eq_two n hn α hα0 hα, ?_⟩
  have h1n : (1 : ℝ) / n ≤ (1 : ℝ) / 1 := by
    rw [div_one]
    exact div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  have hα_one : α ≤ (2 : ℝ) ^ ((1 : ℝ) / (1 : ℕ)) - 1 := by
    have h2 : (2 : ℝ) ^ ((1 : ℝ) / n) ≤ (2 : ℝ) ^ ((1 : ℝ) / (1 : ℕ)) := by
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      simpa using h1n
    linarith
  have hpow1 := coherenceNumber_tensorPow_omega_eq_two 1 (le_refl 1) α hα0 hα_one
  let e : (Fin 1 → Fin 2) ≃ Fin 2 := Equiv.funUnique (Fin 1) (Fin 2)
  have hre : (tensorPow (omega α) 1).reindex e e = omega α := by
    ext a b
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, tensorPow, e]
  rw [← hre, coherenceNumber_reindex]
  exact hpow1
