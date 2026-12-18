-- Prove2me | solution 1 for SpecBeyondKW.proposition_6_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:56:45.300647+00:00
-- url     : https://prove2.me/submissions/4000bcff-b70c-4e26-86f8-91a804ef554e

import Mathlib
import Definitions.hex_79.hex_ec.Def_SpecBeyondKW_Tomography
import Definitions.hex_78.hex_64.Def_SpecBeyondKW_RelErr
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures
import Theorems.hex_19.hex_f8.Thm_SpecBeyondKW_lemma_6_9
import Theorems.hex_8f.hex_39.Thm_SpecBeyondKW_theorem_4_8

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

open SpecBeyondKW
open MixedCloning.Optimal

namespace P611

theorem meet {d : ℕ} (u v : Fin d → Fin d → ℂ) (i : Fin d) :
    ∃ w : Fin d → ℂ, (∑ j, ‖w j‖ ^ 2) = 1 ∧
      (∀ j : Fin d, i < j → star (u j) ⬝ᵥ w = 0) ∧
      (∀ j : Fin d, j < i → star (v j) ⬝ᵥ w = 0) := by
  classical
  let R : Matrix {j : Fin d // j ≠ i} (Fin d) ℂ :=
    Matrix.of fun j => star (if i < j.val then u j.val else v j.val)
  let T := R.mulVecLin
  have hcard : Fintype.card {j : Fin d // j ≠ i} < Fintype.card (Fin d) := by
    rw [Fintype.card_subtype]
    change _ < (Finset.univ : Finset (Fin d)).card
    apply Finset.card_lt_card
    refine ⟨Finset.filter_subset _ _, fun h => ?_⟩
    exact (Finset.mem_filter.mp (h (Finset.mem_univ i))).2 rfl
  have hk : ∃ z : Fin d → ℂ, z ≠ 0 ∧ T z = 0 := by
    by_contra! h
    have hi : Function.Injective T := by
      intro a b e
      by_contra hn
      apply h (a-b) (sub_ne_zero.mpr hn)
      rw [map_sub, e, sub_self]
    have hle := T.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi, Module.finrank_pi] at hle
    exact hcard.not_ge hle
  obtain ⟨z,hz,hT⟩ := hk
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! he
    exact hz (funext he)
  let s : ℝ := ∑ j, ‖z j‖ ^ 2
  have hs : 0 < s := Finset.sum_pos' (fun j _ => sq_nonneg ‖z j‖)
    ⟨k, Finset.mem_univ k, pow_pos (norm_pos_iff.mpr hk) _⟩
  let c : ℂ := ((Real.sqrt s)⁻¹ : ℝ)
  have hc : ‖c‖ ^ 2 = s⁻¹ := by
    rw [show c = (((Real.sqrt s)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hs.le]
  have hw : T (c • z) = 0 := by rw [map_smul, hT, smul_zero]
  refine ⟨c • z, ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, hc]
    exact inv_mul_cancel₀ hs.ne'
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne'⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_pos hj] at h
  · intro j hj
    have h := congrFun hw ⟨j,hj.ne⟩
    change star (if i < j then u j else v j) ⬝ᵥ (c • z) = 0 at h
    rwa [if_neg hj.not_gt] at h


/-- Match the sorted Fin indexing of spec with Mathlib's eigenvector indices. -/
noncomputable def orderIndex (d : ℕ) : Fin d ≃ Fin d :=
  (finCongr (Fintype.card_fin d).symm).trans (Fintype.equivOfCardEq (Fintype.card_fin _))

theorem ordered {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (i : Fin d) :
    spec A i = h.eigenvalues (orderIndex d i) := by
  rw [spec, dif_pos h]
  simp [Matrix.IsHermitian.eigenvalues, orderIndex]

theorem basis {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    ∃ u : Fin d → Fin d → ℂ, IsOrderedEigenbasis A u := by
  let e := orderIndex d
  refine ⟨fun i => h.eigenvectorBasis (e i), ?_, ?_⟩
  · intro i j
    have hu := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ => M (e i) (e j))
      h.eigenvectorUnitary.property.1
    simpa [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.one_apply,
      h.eigenvectorUnitary_apply, dotProduct] using hu
  · intro i
    rw [ordered h]
    exact h.mulVec_eigenvectorBasis (e i)

theorem antitone {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    Antitone (spec A) := by
  rw [spec, dif_pos h]
  exact fun _ _ hij => h.eigenvalues₀_antitone hij

theorem nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.PosSemidef)
    (i : Fin d) : 0 ≤ spec A i := by
  rw [ordered h.isHermitian]
  exact h.eigenvalues_nonneg _

theorem trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (h : A.IsHermitian) :
    (∑ i, spec A i) = A.trace.re := by
  calc
    _ = ∑ i, h.eigenvalues (orderIndex d i) :=
      Finset.sum_congr rfl fun i _ => ordered h i
    _ = ∑ i, h.eigenvalues i := Equiv.sum_comp (orderIndex d) h.eigenvalues
    _ = A.trace.re := by
      have ht := h.trace_eq_sum_eigenvalues
      simpa [Complex.re_sum] using (congrArg Complex.re ht).symm


lemma conj_pair {d : ℕ} (v w : Fin d → ℂ) :
    star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  simp [dotProduct, star_sum, star_mul]

lemma conj_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem self_re {d : ℕ} (w : Fin d → ℂ) :
    (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, conj_sq, Complex.ofReal_re]

theorem reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) (i : Fin d) :
    w i = ∑ j, u j i * (star (u j) ⬝ᵥ w) := by
  let U : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun i j => u j i
  have hU : Uᴴ * U = 1 := by
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hu a b
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hw : U *ᵥ (Uᴴ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
  exact congrFun hw.symm i

lemma vec_reconstruct {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) (i : Fin d) :
    (A *ᵥ w) i = ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) := by
  calc
    _ = ∑ t, A i t * ∑ j, u j t * (star (u j) ⬝ᵥ w) :=
      Finset.sum_congr rfl fun t _ => congrArg (A i t * ·) (reconstruct hu w t)
    _ = _ := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

lemma diagonal_form {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) (a : Fin d → ℝ)
    (ha : ∀ j, A *ᵥ u j = (a j : ℂ) • u j) (w : Fin d → ℂ) :
    expect A w = ∑ j, a j * ‖star (u j) ⬝ᵥ w‖ ^ 2 := by
  have h : star w ⬝ᵥ (A *ᵥ w) =
      ∑ j, (a j : ℂ) * (star w ⬝ᵥ u j) * (star (u j) ⬝ᵥ w) := by
    calc
      _ = ∑ i, star (w i) * ∑ j, (A *ᵥ u j) i * (star (u j) ⬝ᵥ w) :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (star (w i) * ·) (vec_reconstruct hu A w i)
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha]
        generalize (star (u j) ⬝ᵥ w) = c
        simp only [Pi.smul_apply, smul_eq_mul, dotProduct, Pi.star_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
  rw [expect, h, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← conj_pair, mul_assoc, conj_sq, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem expansion {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} {u : Fin d → Fin d → ℂ}
    (hu : IsOrderedEigenbasis A u) (w : Fin d → ℂ) :
    expect A w = ∑ j, spec A j * ‖star (u j) ⬝ᵥ w‖ ^ 2 :=
  diagonal_form hu.1 A (spec A) hu.2 w

theorem parseval {d : ℕ} {u : Fin d → Fin d → ℂ}
    (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (w : Fin d → ℂ) :
    (∑ j, ‖star (u j) ⬝ᵥ w‖ ^ 2) = ∑ j, ‖w j‖ ^ 2 := by
  have h := diagonal_form hu 1 (fun _ => 1) (by intro j; simp) w
  simpa only [expect, Matrix.one_mulVec, self_re, one_mul] using h.symm

section Frob

variable {d : ℕ}

def colM (u : Fin d → Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun a i => u i a

lemma colM_orth {u : Fin d → Fin d → ℂ} (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0) :
    (colM u)ᴴ * colM u = 1 := by
  apply Matrix.ext
  intro a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  rw [← hu a b]
  simp [colM, dotProduct, Matrix.conjTranspose_apply]

lemma braket_colM (u : Fin d → Fin d → ℂ) (X : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
    braket (u i) X (u j) = ((colM u)ᴴ * X * colM u) i j := by
  simp only [braket, colM, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

lemma frob_basis {u : Fin d → Fin d → ℂ} (hu : ∀ i j, star (u i) ⬝ᵥ u j = if i = j then 1 else 0)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    (∑ i, ∑ j, ‖braket (u i) A (u j)‖ ^ 2) = ∑ a, ∑ b, ‖A a b‖ ^ 2 := by
  rw [Finset.sum_comm]
  have h1 : ∀ j, (∑ i, ‖braket (u i) A (u j)‖ ^ 2) = ∑ a, ‖(A *ᵥ u j) a‖ ^ 2 := by
    intro j
    exact parseval hu (A *ᵥ u j)
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have h2 : ∀ j, ‖(A *ᵥ u j) a‖ = ‖star (u j) ⬝ᵥ (fun b => star (A a b))‖ := by
    intro j
    have : star (u j) ⬝ᵥ (fun b => star (A a b)) = star ((A *ᵥ u j) a) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul]
    rw [this, norm_star]
  simp only [h2]
  rw [parseval hu (fun b => star (A a b))]
  simp

end Frob

section Chi

variable {d : ℕ}

lemma chi_trace (σ X Y W : Matrix (Fin d) (Fin d) ℂ) (t : Fin d → ℝ) (ht : ∀ k, 0 < t k)
    (hW : Wᴴ * W = 1) (hσ : σᴴ = σ) (heig : σ * W = W * diagonal (fun k => (t k : ℂ)))
    (hY : σ * Y + Y * σ = (2 : ℂ) • X) :
    (∑ k, ∑ l, 2 / (t k + t l) * ‖(Wᴴ * X * W) k l‖ ^ 2) = (Matrix.trace (Xᴴ * Y)).re := by
  have hW' : W * Wᴴ = 1 := mul_eq_one_comm.mp hW
  have hWσ : Wᴴ * σ = diagonal (fun k => (t k : ℂ)) * Wᴴ := by
    have := congrArg Matrix.conjTranspose heig
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hσ, Matrix.diagonal_conjTranspose] at this
    rw [this]
    congr 2
    funext k
    simp
  set A := Wᴴ * X * W with hA
  set B := Wᴴ * Y * W with hB
  have hAB : diagonal (fun k => (t k : ℂ)) * B + B * diagonal (fun k => (t k : ℂ)) = (2 : ℂ) • A := by
    have h1 : Wᴴ * (σ * Y + Y * σ) * W = Wᴴ * ((2 : ℂ) • X) * W := by rw [hY]
    rw [Matrix.mul_add, Matrix.add_mul] at h1
    have e1 : Wᴴ * (σ * Y) * W = diagonal (fun k => (t k : ℂ)) * B := by
      rw [hB, ← Matrix.mul_assoc, hWσ, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
    have e2 : Wᴴ * (Y * σ) * W = B * diagonal (fun k => (t k : ℂ)) := by
      rw [hB, Matrix.mul_assoc, Matrix.mul_assoc, heig]
      simp only [Matrix.mul_assoc]
    rw [e1, e2] at h1
    rw [h1, hA, Matrix.mul_smul, Matrix.smul_mul]
  have hBent : ∀ k l, B k l = 2 * A k l / ((t k : ℂ) + t l) := by
    intro k l
    have := congrFun (congrFun hAB k) l
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul] at this
    have hne : ((t k : ℂ) + t l) ≠ 0 := by
      have : (0 : ℝ) < t k + t l := add_pos (ht k) (ht l)
      exact_mod_cast this.ne'
    field_simp
    linear_combination this
  have hAB2 : Aᴴ * B = Wᴴ * (Xᴴ * Y) * W := by
    rw [hA, hB]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc W Wᴴ, hW', Matrix.one_mul]
  have htr : Matrix.trace (Xᴴ * Y) = Matrix.trace (Aᴴ * B) := by
    rw [hAB2, Matrix.trace_mul_comm (Wᴴ * (Xᴴ * Y)) W, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hBent]
  have egen : ∀ a b : Fin d, star (A a b) * (2 * A a b / (↑(t a) + ↑(t b))) =
      (((2 / (t a + t b)) * ‖A a b‖ ^ 2 : ℝ) : ℂ) := by
    intro a b
    have hne : ((t a : ℂ) + t b) ≠ 0 := by
      have : (0 : ℝ) < t a + t b := add_pos (ht a) (ht b)
      exact_mod_cast this.ne'
    rw [Complex.star_def]
    have h := Complex.mul_conj (A a b)
    rw [Complex.normSq_eq_norm_sq] at h
    push_cast at h ⊢
    field_simp
    first | linear_combination (2 : ℂ) * h | linear_combination h
  simp only [egen]
  rw [Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [Complex.ofReal_re]

lemma chi_basis_eq (σ X : Matrix (Fin d) (Fin d) ℂ) (hσ : σᴴ = σ)
    (U W : Matrix (Fin d) (Fin d) ℂ) (s t : Fin d → ℝ) (hs : ∀ k, 0 < s k) (ht : ∀ k, 0 < t k)
    (hU : Uᴴ * U = 1) (hW : Wᴴ * W = 1)
    (heU : σ * U = U * diagonal (fun k => (s k : ℂ)))
    (heW : σ * W = W * diagonal (fun k => (t k : ℂ))) :
    (∑ k, ∑ l, 2 / (s k + s l) * ‖(Uᴴ * X * U) k l‖ ^ 2) =
      (∑ k, ∑ l, 2 / (t k + t l) * ‖(Wᴴ * X * W) k l‖ ^ 2) := by
  have hU' : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hUσ : Uᴴ * σ = diagonal (fun k => (s k : ℂ)) * Uᴴ := by
    have := congrArg Matrix.conjTranspose heU
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hσ, Matrix.diagonal_conjTranspose] at this
    rw [this]
    congr 2
    funext k
    simp
  set A := Uᴴ * X * U
  set Z : Matrix (Fin d) (Fin d) ℂ := Matrix.of fun k l => 2 * A k l / ((s k : ℂ) + s l)
  set Y := U * Z * Uᴴ
  have hZ : diagonal (fun k => (s k : ℂ)) * Z + Z * diagonal (fun k => (s k : ℂ)) = (2 : ℂ) • A := by
    ext k l
    simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply,
      smul_eq_mul, Z, Matrix.of_apply]
    have hne : ((s k : ℂ) + s l) ≠ 0 := by
      have : (0 : ℝ) < s k + s l := add_pos (hs k) (hs l)
      exact_mod_cast this.ne'
    field_simp
  have hY : σ * Y + Y * σ = (2 : ℂ) • X := by
    have e1 : σ * Y = U * (diagonal (fun k => (s k : ℂ)) * Z) * Uᴴ := by
      simp only [Y, ← Matrix.mul_assoc]
      rw [heU]
    have e2 : Y * σ = U * (Z * diagonal (fun k => (s k : ℂ))) * Uᴴ := by
      simp only [Y, Matrix.mul_assoc]
      rw [hUσ]
    rw [e1, e2, ← Matrix.add_mul, ← Matrix.mul_add, hZ]
    simp only [A, Matrix.mul_smul, Matrix.smul_mul]
    rw [show U * (Uᴴ * X * U) * Uᴴ = (U * Uᴴ) * X * (U * Uᴴ) by simp only [Matrix.mul_assoc]]
    rw [hU', Matrix.one_mul, Matrix.mul_one]
  rw [chi_trace σ X Y U s hs hU hσ heU hY, chi_trace σ X Y W t ht hW hσ heW hY]

end Chi

section Rank

variable {d : ℕ}

lemma braket_eig {M : Matrix (Fin d) (Fin d) ℂ} {w : Fin d → Fin d → ℂ}
    (hw : IsOrderedEigenbasis M w) (i j : Fin d) :
    braket (w i) M (w j) = if i = j then ((spec M j : ℝ) : ℂ) else 0 := by
  unfold braket
  rw [hw.2 j, dotProduct_smul, hw.1 i j]
  split_ifs <;> simp

lemma card_nonzero_spec {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.IsHermitian) :
    Fintype.card {j : Fin d // spec M j ≠ 0} = M.rank := by
  rw [hM.rank_eq_card_non_zero_eigs]
  apply Fintype.card_congr
  exact (orderIndex d).subtypeEquiv (fun j => by rw [ordered hM j])

lemma frob_rank {M : Matrix (Fin d) (Fin d) ℂ} (hM : M.PosSemidef) (r : ℕ) (hr : M.rank ≤ r)
    (c : ℝ) (hc : 0 ≤ c) (hbd : ∀ y : Fin d → ℂ, expect M y ≤ c * ∑ a, ‖y a‖ ^ 2) :
    (∑ a, ∑ b, ‖M a b‖ ^ 2) ≤ r * c ^ 2 := by
  classical
  obtain ⟨w, hw⟩ := basis hM.isHermitian
  rw [← frob_basis hw.1 M]
  have h1 : (∑ i, ∑ j, ‖braket (w i) M (w j)‖ ^ 2) = ∑ j, (spec M j) ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [braket_eig hw]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · simp
  rw [h1]
  have hspec0 : ∀ j, 0 ≤ spec M j := nonneg hM
  have hspecc : ∀ j, spec M j ≤ c := by
    intro j
    have e : expect M (w j) = spec M j := by
      unfold expect
      rw [hw.2 j, dotProduct_smul, hw.1 j j, if_pos rfl]
      simp
    have hunit : ∑ a, ‖w j a‖ ^ 2 = 1 := by
      rw [← self_re, hw.1 j j, if_pos rfl]; simp
    have := hbd (w j)
    rw [e, hunit, mul_one] at this
    exact this
  calc (∑ j, (spec M j) ^ 2) = ∑ j ∈ Finset.univ.filter (fun j => spec M j ≠ 0), (spec M j) ^ 2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs with h
        · rfl
        · push_neg at h; rw [h]; ring
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j => spec M j ≠ 0), c ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        exact pow_le_pow_left₀ (hspec0 j) (hspecc j) 2
    _ = (Finset.univ.filter (fun j => spec M j ≠ 0)).card * c ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ r * c ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg c)
        have : (Finset.univ.filter (fun j => spec M j ≠ 0)).card = M.rank := by
          rw [← card_nonzero_spec hM.isHermitian, Fintype.card_subtype]
        rw [this]
        exact_mod_cast hr

end Rank

section Proj

variable {d : ℕ}

lemma projHerm (v : Fin d → Fin d → ℂ) (k : ℕ) : (topProj v k)ᴴ = topProj v k := by
  rw [topProj, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ext a b
  simp [Matrix.conjTranspose_apply, MixedCloning.Optimal.pure, mul_comm]

lemma projApply (v : Fin d → Fin d → ℂ) (k : ℕ) (x : Fin d → ℂ) :
    topProj v k *ᵥ x = ∑ j ∈ Finset.univ.filter (fun j : Fin d => j.val < k),
      (star (v j) ⬝ᵥ x) • v j := by
  rw [topProj, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun j _ => ?_
  funext i
  simp only [MixedCloning.Optimal.pure, Matrix.mulVec, dotProduct, Pi.smul_apply,
    smul_eq_mul, Pi.star_apply, Complex.star_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

lemma proj_basis {v : Fin d → Fin d → ℂ} (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0)
    (k : ℕ) (j : Fin d) : topProj v k *ᵥ v j = if j.val < k then v j else 0 := by
  rw [projApply]
  split_ifs with hj
  · rw [Finset.sum_eq_single_of_mem j (by simp [hj]), hv, if_pos rfl, one_smul]
    intro a _ ha
    rw [hv, if_neg ha, zero_smul]
  · apply Finset.sum_eq_zero
    intro a ha
    have : a ≠ j := by
      intro h; subst h; exact hj (Finset.mem_filter.mp ha).2
    rw [hv, if_neg this, zero_smul]

lemma braket_sub (u w : Fin d → ℂ) (A B : Matrix (Fin d) (Fin d) ℂ) :
    braket u (A - B) w = braket u A w - braket u B w := by
  unfold braket
  rw [Matrix.sub_mulVec, dotProduct_sub]

lemma expect_eq_re_braket (A : Matrix (Fin d) (Fin d) ℂ) (w : Fin d → ℂ) :
    expect A w = (braket w A w).re := rfl

lemma braket_of_eig {A : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ}
    (hv : ∀ i j, star (v i) ⬝ᵥ v j = if i = j then 1 else 0) (s : Fin d → ℝ)
    (hs : ∀ j, A *ᵥ v j = ((s j : ℝ) : ℂ) • v j) (i j : Fin d) :
    braket (v i) A (v j) = if i = j then ((s j : ℝ) : ℂ) else 0 := by
  unfold braket
  rw [hs j, dotProduct_smul, hv i j]
  split_ifs <;> simp

end Proj

section Ray

variable {d : ℕ}

lemma expect_smul (A : Matrix (Fin d) (Fin d) ℂ) (c : ℂ) (z : Fin d → ℂ) :
    expect A (c • z) = ‖c‖ ^ 2 * expect A z := by
  unfold expect
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Complex.star_def, mul_comm ((starRingEnd ℂ) c) c, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  rw [Complex.re_ofReal_mul]

lemma unit_of (z : Fin d → ℂ) (hN : 0 < ∑ a, ‖z a‖ ^ 2) :
    let c : ℂ := ((Real.sqrt (∑ a, ‖z a‖ ^ 2))⁻¹ : ℝ)
    IsUnitVec (c • z) ∧ ∀ A : Matrix (Fin d) (Fin d) ℂ,
      expect A z = (∑ a, ‖z a‖ ^ 2) * expect A (c • z) := by
  intro c
  set N := ∑ a, ‖z a‖ ^ 2 with hNdef
  have hc : ‖c‖ ^ 2 = N⁻¹ := by
    rw [show c = (((Real.sqrt N)⁻¹ : ℝ) : ℂ) from rfl, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hN.le]
  refine ⟨?_, fun A => ?_⟩
  · unfold IsUnitVec
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hc]
    rw [← hNdef]
    exact inv_mul_cancel₀ hN.ne'
  · rw [expect_smul, hc, ← mul_assoc, mul_inv_cancel₀ hN.ne', one_mul]

lemma alg_bound (x δ C : ℝ) (hx : 0 ≤ x) (hδ : 0 < δ) (hC : 0 ≤ C)
    (h : x ≤ C * δ + C * Real.sqrt (δ * (x + δ))) : x ≤ (C + 1) ^ 2 * δ := by
  set s := Real.sqrt (δ * (x + δ)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = δ * (x + δ) := Real.sq_sqrt (by positivity)
  have h1 : s ^ 2 ≤ (C + 1) * δ ^ 2 + C * δ * s := by nlinarith
  have h2 : s ≤ (C + 1) * δ := by nlinarith
  have h3 : δ * (x + δ) ≤ (C + 1) ^ 2 * δ ^ 2 := by
    rw [← hs2]; nlinarith
  nlinarith

lemma ray_bound (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 0 < n) (hd : 0 < d) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hrel : RelErr C n ρ ρhat) (z : Fin d → ℂ) (b : ℝ)
    (hb : expect ρhat z ≤ C * (d / n : ℝ) * ∑ a, ‖z a‖ ^ 2) :
    expect ρ z ≤ (C + 1) ^ 2 * (d / n : ℝ) * ∑ a, ‖z a‖ ^ 2 := by
  have hδ : 0 < (d / n : ℝ) := by positivity
  rcases (Finset.sum_nonneg (fun a _ => sq_nonneg ‖z a‖) : (0:ℝ) ≤ ∑ a, ‖z a‖ ^ 2).eq_or_lt with h0 | hN
  · have hz : z = 0 := by
      funext a
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg ‖z a‖)).mp h0.symm a
        (Finset.mem_univ a)
      simpa using this
    subst hz
    simp [expect]
  · obtain ⟨hu, hexp⟩ := unit_of z hN
    set c : ℂ := (((Real.sqrt (∑ a, ‖z a‖ ^ 2))⁻¹ : ℝ) : ℂ)
    have e1 := hexp ρhat
    have e2 := hexp ρ
    set N := ∑ a, ‖z a‖ ^ 2
    have hw1 : expect ρhat (c • z) ≤ C * (d / n : ℝ) := by
      have : N * expect ρhat (c • z) ≤ N * (C * (d / n : ℝ)) := by rw [← e1]; linarith
      exact le_of_mul_le_mul_left this hN
    have hrw := hrel (c • z) hu
    have hx0 : 0 ≤ expect ρ (c • z) := by
      unfold expect
      have := hρ.dotProduct_mulVec_nonneg (c • z)
      exact Complex.nonneg_iff.mp this |>.1
    have hsub : expect (ρhat - ρ) (c • z) = expect ρhat (c • z) - expect ρ (c • z) := by
      unfold expect
      rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
    rw [hsub] at hrw
    have hx : expect ρ (c • z) ≤ C * (d / n : ℝ) + C * Real.sqrt ((d / n : ℝ) * (expect ρ (c • z) + d / n)) := by
      have := neg_abs_le (expect ρhat (c • z) - expect ρ (c • z))
      linarith
    have := alg_bound _ _ _ hx0 hδ hC hx
    rw [e2]
    calc N * expect ρ (c • z) ≤ N * ((C + 1) ^ 2 * (d / n : ℝ)) :=
          mul_le_mul_of_nonneg_left this hN.le
      _ = (C + 1) ^ 2 * (d / n : ℝ) * N := by ring

end Ray

section Tail

variable {d : ℕ}

lemma spec_zero_tail {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) (r : ℕ) (hr : ρ.rank ≤ r)
    (k : Fin d) (hk : r ≤ k.val) : spec ρ k = 0 := by
  classical
  by_contra h
  have hpos : 0 < spec ρ k := lt_of_le_of_ne (nonneg hρ k) (Ne.symm h)
  have hsub : Finset.Iic k ⊆ Finset.univ.filter (fun j => spec ρ j ≠ 0) := by
    intro j hj
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have : spec ρ k ≤ spec ρ j := antitone hρ.isHermitian (Finset.mem_Iic.mp hj)
    linarith
  have h1 := Finset.card_le_card hsub
  rw [Fin.card_Iic] at h1
  have h2 : (Finset.univ.filter (fun j => spec ρ j ≠ 0)).card = ρ.rank := by
    rw [← card_nonzero_spec hρ.isHermitian, Fintype.card_subtype]
  omega

lemma spec_tail (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 0 < n) {ρ ρhat : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hρhat : ρhat.IsHermitian) (r : ℕ) (hrk : ρ.rank ≤ r) (hr : r < d)
    (hrel : RelErr C n ρ ρhat)
    {v : Fin d → Fin d → ℂ} (hv : IsOrderedEigenbasis ρhat v) :
    spec ρhat ⟨r, hr⟩ ≤ C * (d / n : ℝ) := by
  classical
  have hδ : 0 < (d / n : ℝ) := by
    have : 0 < d := by omega
    positivity
  obtain ⟨e, he⟩ := basis hρ.isHermitian
  obtain ⟨w, hw1, hw2, hw3⟩ := meet v e ⟨r, hr⟩
  set r' : Fin d := ⟨r, hr⟩
  have hlow : spec ρhat r' ≤ expect ρhat w := by
    rw [expansion hv w]
    have hcoef : (∑ j, ‖star (v j) ⬝ᵥ w‖ ^ 2) = 1 := by rw [parseval hv.1 w, hw1]
    calc spec ρhat r' = spec ρhat r' * ∑ j, ‖star (v j) ⬝ᵥ w‖ ^ 2 := by rw [hcoef, mul_one]
      _ = ∑ j, spec ρhat r' * ‖star (v j) ⬝ᵥ w‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ ∑ j, spec ρhat j * ‖star (v j) ⬝ᵥ w‖ ^ 2 := by
          apply Finset.sum_le_sum
          intro j _
          rcases le_or_gt j r' with hj | hj
          · exact mul_le_mul_of_nonneg_right (antitone hρhat hj) (sq_nonneg _)
          · rw [hw2 j hj]; simp
  have hzero : expect ρ w = 0 := by
    rw [expansion he w]
    apply Finset.sum_eq_zero
    intro k _
    rcases lt_or_ge k r' with hk | hk
    · rw [hw3 k hk]; simp
    · rw [spec_zero_tail hρ r hrk k (by simpa [r', Fin.le_def] using hk)]; simp
  have hunit : IsUnitVec w := hw1
  have hre := hrel w hunit
  have hsub : expect (ρhat - ρ) w = expect ρhat w - expect ρ w := by
    unfold expect
    rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]
  rw [hsub, hzero, sub_zero, zero_add] at hre
  have hsq : Real.sqrt ((d / n : ℝ) * (d / n)) = d / n := Real.sqrt_mul_self hδ.le
  rw [hsq] at hre
  have := le_abs_self (expect ρhat w)
  linarith

end Tail

section TermC

variable {d : ℕ}

lemma herm_braket {Q : Matrix (Fin d) (Fin d) ℂ} (hQ : Qᴴ = Q) (x y : Fin d → ℂ) :
    star x ⬝ᵥ (Q *ᵥ y) = star (Q *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, hQ]

lemma termC (C : ℝ) (hC : 0 ≤ C) (n : ℕ) (hn : 0 < n) {ρ ρhat : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hρhat : ρhat.IsHermitian) (r : ℕ) (hrk : ρ.rank ≤ r)
    (hrel : RelErr C n ρ ρhat) {v : Fin d → Fin d → ℂ} (hv : IsOrderedEigenbasis ρhat v) :
    (∑ k, ∑ l, if r ≤ k.val ∧ r ≤ l.val then ‖braket (v k) ρ (v l)‖ ^ 2 else 0) ≤
      r * ((C + 1) ^ 2 * (d / n : ℝ)) ^ 2 := by
  classical
  by_cases hd0 : d = 0
  · subst hd0; simp
  have hd : 0 < d := Nat.pos_of_ne_zero hd0
  have hδ : 0 < (d / n : ℝ) := by positivity
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - topProj v r with hQdef
  have hQh : Qᴴ = Q := by
    rw [hQdef, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projHerm]
  have hQv : ∀ k : Fin d, Q *ᵥ v k = if r ≤ k.val then v k else 0 := by
    intro k
    rw [hQdef, Matrix.sub_mulVec, Matrix.one_mulVec, proj_basis hv.1]
    split_ifs with h1 h2 h2
    · omega
    · simp
    · simp
    · omega
  set M := Q * ρ * Q with hM
  have hMv : ∀ k l, braket (v k) M (v l) =
      if r ≤ k.val ∧ r ≤ l.val then braket (v k) ρ (v l) else 0 := by
    intro k l
    unfold braket
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, herm_braket hQh, hQv k, hQv l]
    by_cases hk : r ≤ k.val <;> by_cases hl : r ≤ l.val <;> simp [hk, hl]
  have hsum : (∑ k, ∑ l, if r ≤ k.val ∧ r ≤ l.val then ‖braket (v k) ρ (v l)‖ ^ 2 else 0) =
      ∑ k, ∑ l, ‖braket (v k) M (v l)‖ ^ 2 := by
    refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
    rw [hMv]
    split_ifs <;> simp
  rw [hsum, frob_basis hv.1 M]
  have hMpsd : M.PosSemidef := by
    have := hρ.mul_mul_conjTranspose_same Q
    rwa [hQh] at this
  have hMrank : M.rank ≤ r := by
    calc M.rank ≤ (Q * ρ).rank := Matrix.rank_mul_le_left _ _
      _ ≤ ρ.rank := Matrix.rank_mul_le_right _ _
      _ ≤ r := hrk
  apply frob_rank hMpsd r hMrank _ (by positivity)
  intro y
  set z := Q *ᵥ y with hz
  have hexp : expect M y = expect ρ z := by
    unfold expect
    rw [hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, herm_braket hQh]
  have hcoef : ∀ j : Fin d, star (v j) ⬝ᵥ z = if r ≤ j.val then star (v j) ⬝ᵥ y else 0 := by
    intro j
    rw [hz, herm_braket hQh, hQv j]
    split_ifs <;> simp
  have hzy : (∑ a, ‖z a‖ ^ 2) ≤ ∑ a, ‖y a‖ ^ 2 := by
    rw [← parseval hv.1 z, ← parseval hv.1 y]
    apply Finset.sum_le_sum
    intro j _
    rw [hcoef j]
    split_ifs <;> simp
  have hzhat : expect ρhat z ≤ C * (d / n : ℝ) * ∑ a, ‖z a‖ ^ 2 := by
    rw [expansion hv z, ← parseval hv.1 z, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hcoef j]
    split_ifs with hj
    · have hr : r < d := lt_of_le_of_lt hj j.isLt
      have h1 : spec ρhat j ≤ spec ρhat ⟨r, hr⟩ := antitone hρhat (Fin.le_def.mpr hj)
      have h2 := spec_tail C hC n hn hρ hρhat r hrk hr hrel hv
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
    · simp
  have hz2 := ray_bound C hC n hn hd ρ ρhat hρ hrel z 0 hzhat
  rw [hexp]
  calc expect ρ z ≤ (C + 1) ^ 2 * (d / n : ℝ) * ∑ a, ‖z a‖ ^ 2 := hz2
    _ ≤ (C + 1) ^ 2 * (d / n : ℝ) * ∑ a, ‖y a‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hzy (by positivity)

end TermC

section Main

variable {d : ℕ}

lemma card_lt_r (r : ℕ) : ((Finset.univ.filter (fun k : Fin d => k.val < r)).card : ℝ) ≤ r := by
  have : (Finset.univ.filter (fun k : Fin d => k.val < r)).card ≤ r := by
    calc (Finset.univ.filter (fun k : Fin d => k.val < r)).card
        ≤ (Finset.range r).card := by
          apply Finset.card_le_card_of_injOn (fun k : Fin d => k.val)
          · intro k hk
            simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hk
            simpa using hk
          · intro a _ b _ h
            exact Fin.ext h
      _ = r := Finset.card_range r
  exact_mod_cast this

lemma norm_sub_sq_le (x y : ℂ) : ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_sub_le x y
  have h2 : ‖x - y‖ ^ 2 ≤ (‖x‖ + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

theorem main_v (C : ℝ) (hC : 1 ≤ C) (n : ℕ) (hn : 0 < n) (r : ℕ) (hr1 : 1 ≤ r) (hrd : r ≤ d)
    {ρ ρhat : Matrix (Fin d) (Fin d) ℂ} (hρ : QAlgorithms.IsDensityMatrix ρ) (hrk : ρ.rank ≤ r)
    (hρhat : ρhat.IsHermitian) (hrel : RelErr C n ρ ρhat)
    {v : Fin d → Fin d → ℂ} (hv : IsOrderedEigenbasis ρhat v) (η₂ : ℝ) (hη : 0 < η₂)
    (hlow : ∀ k, -(d / n : ℝ) ≤ spec ρhat k) (X : Matrix (Fin d) (Fin d) ℂ)
    (s : Fin d → ℝ) (hs : ∀ k, s k = if k.val < r then spec ρhat k + 2 * (d / n : ℝ) else η₂)
    (hX : ∀ k l, braket (v k) X (v l) = braket (v k) ρ (v l) - if k = l then ((s l : ℝ) : ℂ) else 0) :
    (∑ k, ∑ l, 2 / (s k + s l) * ‖braket (v k) X (v l)‖ ^ 2) ≤
      (8 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 + 8) * r * (d / n : ℝ) +
        2 / η₂ * (r * ((C + 1) ^ 2 * (d / n : ℝ)) ^ 2) + 2 * η₂ * d := by
  classical
  have hd : 0 < d := by omega
  set δ : ℝ := (d / n : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  set a := spec ρhat with ha
  set K1 : ℝ := 2 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 with hK1
  have hspos : ∀ k, 0 < s k := by
    intro k; rw [hs k]; split_ifs
    · linarith [hlow k]
    · exact hη
  have hsge : ∀ k, k.val < r → max (a k) 0 + δ ≤ s k := by
    intro k hk; rw [hs k, if_pos hk]
    rcases le_total (a k) 0 with h | h
    · rw [max_eq_right h]; linarith [hlow k]
    · rw [max_eq_left h]; linarith
  have hsgeδ : ∀ k, k.val < r → δ ≤ s k := by
    intro k hk; have := hsge k hk; have := le_max_right (a k) 0; linarith
  have hD : ∀ k l, braket (v k) (ρ - ρhat) (v l) =
      braket (v k) ρ (v l) - if k = l then ((a l : ℝ) : ℂ) else 0 := by
    intro k l
    rw [braket_sub, braket_of_eig hv.1 a hv.2]
  set rv := fun k l => braket (v k) ρ (v l)
  set D := fun k l => braket (v k) (ρ - ρhat) (v l)
  -- pointwise bound
  have hpt : ∀ k l, 2 / (s k + s l) * ‖braket (v k) X (v l)‖ ^ 2 ≤
      (if (min k l).val < r then 4 / s (min k l) * ‖D k l‖ ^ 2 else 0) +
      (if k = l ∧ k.val < r then 8 * δ else 0) +
      (if r ≤ k.val ∧ r ≤ l.val then 2 / η₂ * ‖rv k l‖ ^ 2 + (if k = l then 2 * η₂ else 0)
        else 0) := by
    intro k l
    have hw0 : 0 < s k + s l := add_pos (hspos k) (hspos l)
    by_cases hm : (min k l).val < r
    · have hnot : ¬ (r ≤ k.val ∧ r ≤ l.val) := by
        intro h
        rcases min_choice k l with h1 | h1 <;> rw [h1] at hm <;> omega
      rw [if_pos hm, if_neg hnot, add_zero]
      have hXD : braket (v k) X (v l) = D k l - (if k = l then ((2 * δ : ℝ) : ℂ) else 0) := by
        rw [hX, show D k l = braket (v k) (ρ - ρhat) (v l) from rfl, hD]
        by_cases hkl : k = l
        · subst hkl
          have hk : k.val < r := by simpa using hm
          rw [if_pos rfl, if_pos rfl, if_pos rfl, hs k, if_pos hk]
          push_cast; ring
        · rw [if_neg hkl, if_neg hkl, if_neg hkl]; ring
      rw [hXD]
      have hsq := norm_sub_sq_le (D k l) (if k = l then ((2 * δ : ℝ) : ℂ) else 0)
      have hwm : 2 / (s k + s l) ≤ 2 / s (min k l) := by
        apply div_le_div_of_nonneg_left (by norm_num) (hspos _)
        rcases min_choice k l with h1 | h1 <;> rw [h1]
        · linarith [hspos l]
        · linarith [hspos k]
      calc 2 / (s k + s l) * ‖D k l - (if k = l then ((2 * δ : ℝ) : ℂ) else 0)‖ ^ 2
          ≤ 2 / (s k + s l) * (2 * ‖D k l‖ ^ 2 + 2 * ‖(if k = l then ((2 * δ : ℝ) : ℂ) else 0)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 / (s k + s l) * (2 * ‖D k l‖ ^ 2) +
              2 / (s k + s l) * (2 * ‖(if k = l then ((2 * δ : ℝ) : ℂ) else 0)‖ ^ 2) := by ring
        _ ≤ 4 / s (min k l) * ‖D k l‖ ^ 2 + (if k = l ∧ k.val < r then 8 * δ else 0) := by
            apply add_le_add
            · have : 2 / (s k + s l) * (2 * ‖D k l‖ ^ 2) ≤ 2 / s (min k l) * (2 * ‖D k l‖ ^ 2) :=
                mul_le_mul_of_nonneg_right hwm (by positivity)
              exact this.trans (le_of_eq (by ring))
            · by_cases hkl : k = l
              · subst hkl
                have hk : k.val < r := by simpa using hm
                rw [if_pos rfl, if_pos ⟨rfl, hk⟩]
                have hsk := hsgeδ k hk
                have hpos := hspos k
                rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
                rw [show 2 / (s k + s k) * (2 * (2 * δ) ^ 2) = 8 * δ * (δ / s k) by
                  field_simp; ring]
                have : δ / s k ≤ 1 := (div_le_one hpos).mpr hsk
                nlinarith
              · rw [if_neg hkl]; simp [hkl]
    · have hboth : r ≤ k.val ∧ r ≤ l.val := by
        constructor
        · have := min_le_left k l; rw [Fin.le_def] at this; omega
        · have := min_le_right k l; rw [Fin.le_def] at this; omega
      rw [if_neg hm, if_pos hboth, zero_add]
      have hnk : ¬ (k = l ∧ k.val < r) := by omega
      rw [if_neg hnk, zero_add]
      have hsk : s k = η₂ := by rw [hs k, if_neg (by omega)]
      have hsl : s l = η₂ := by rw [hs l, if_neg (by omega)]
      rw [hsk, hsl, hX]
      have hsq := norm_sub_sq_le (rv k l) (if k = l then ((s l : ℝ) : ℂ) else 0)
      have e1 : 2 / (η₂ + η₂) = 1 / η₂ := by field_simp; ring
      rw [e1]
      calc 1 / η₂ * ‖braket (v k) ρ (v l) - (if k = l then ((s l : ℝ) : ℂ) else 0)‖ ^ 2
          ≤ 1 / η₂ * (2 * ‖rv k l‖ ^ 2 + 2 * ‖(if k = l then ((s l : ℝ) : ℂ) else 0)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 2 / η₂ * ‖rv k l‖ ^ 2 + (if k = l then 2 * η₂ else 0) := by
            by_cases hkl : k = l
            · subst hkl
              rw [if_pos rfl, if_pos rfl, hsl, Complex.norm_real, Real.norm_eq_abs, sq_abs]
              field_simp
              try ring
            · rw [if_neg hkl, if_neg hkl]; simp; ring
  -- sum the pointwise bounds
  have hsum1 : (∑ k : Fin d, ∑ l : Fin d, (if (min k l).val < r then 4 / s (min k l) * ‖D k l‖ ^ 2 else 0)) ≤
      4 * K1 * r * δ := by
    have hre : (∑ k : Fin d, ∑ l : Fin d, (if (min k l).val < r then 4 / s (min k l) * ‖D k l‖ ^ 2 else 0)) =
        ∑ m : Fin d, (if m.val < r then 4 / s m * (∑ k, ∑ l, if min k l = m then ‖D k l‖ ^ 2 else 0)
          else 0) := by
      have : ∀ k l : Fin d, (if (min k l).val < r then 4 / s (min k l) * ‖D k l‖ ^ 2 else 0) =
          ∑ m, if min k l = m then (if m.val < r then 4 / s m * ‖D k l‖ ^ 2 else 0) else 0 := by
        intro k l
        rw [Finset.sum_ite_eq]
        simp
      simp only [this]
      set F : Fin d → Fin d → Fin d → ℝ := fun k l m =>
        if min k l = m then (if m.val < r then 4 / s m * ‖D k l‖ ^ 2 else 0) else 0 with hF
      have hswap : (∑ k, ∑ l, ∑ m, F k l m) = ∑ m, ∑ k, ∑ l, F k l m := by
        calc (∑ k, ∑ l, ∑ m, F k l m) = ∑ k, ∑ m, ∑ l, F k l m :=
              Finset.sum_congr rfl (fun k _ => Finset.sum_comm)
          _ = ∑ m, ∑ k, ∑ l, F k l m := Finset.sum_comm
      rw [hswap]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      by_cases hm : m.val < r
      · rw [if_pos hm, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        by_cases h : min k l = m <;> simp [hF, h, hm]
      · rw [if_neg hm]
        apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro l _
        by_cases h : min k l = m <;> simp [hF, h, hm]
    rw [hre]
    calc (∑ m : Fin d, (if m.val < r then 4 / s m * (∑ k, ∑ l, if min k l = m then ‖D k l‖ ^ 2 else 0)
          else 0)) ≤ ∑ m : Fin d, (if m.val < r then 4 * K1 * δ else 0) := by
          apply Finset.sum_le_sum
          intro m _
          split_ifs with hm
          · have h69 := SpecBeyondKW.lemma_6_9 C d n hn ρ ρhat hρ hρhat hrel v hv m
            have hsm := hsge m hm
            have hsp := hspos m
            have hK1nn : 0 ≤ K1 := by positivity
            calc 4 / s m * (∑ k, ∑ l, if min k l = m then ‖D k l‖ ^ 2 else 0)
                ≤ 4 / s m * (K1 * δ * (max (a m) 0 + δ)) := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  simpa [D, K1] using h69
              _ = 4 * K1 * δ * ((max (a m) 0 + δ) / s m) := by ring
              _ ≤ 4 * K1 * δ * 1 := by
                  apply mul_le_mul_of_nonneg_left _ (by positivity)
                  exact (div_le_one hsp).mpr hsm
              _ = 4 * K1 * δ := by ring
          · exact le_rfl
      _ = (Finset.univ.filter (fun m : Fin d => m.val < r)).card * (4 * K1 * δ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ r * (4 * K1 * δ) := by
          apply mul_le_mul_of_nonneg_right (card_lt_r r) (by positivity)
      _ = 4 * K1 * r * δ := by ring
  have hsum2 : (∑ k : Fin d, ∑ l : Fin d, (if k = l ∧ k.val < r then 8 * δ else 0)) ≤ 8 * r * δ := by
    have : ∀ k : Fin d, (∑ l : Fin d, (if k = l ∧ k.val < r then 8 * δ else 0)) = if k.val < r then 8 * δ else 0 := by
      intro k
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; rw [if_neg]; rintro ⟨h, _⟩; exact hl h.symm
      · simp
    simp only [this]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    calc ((Finset.univ.filter (fun m : Fin d => m.val < r)).card : ℝ) * (8 * δ) ≤ r * (8 * δ) :=
          mul_le_mul_of_nonneg_right (card_lt_r r) (by positivity)
      _ = 8 * r * δ := by ring
  have hsum3 : (∑ k : Fin d, ∑ l : Fin d, (if r ≤ k.val ∧ r ≤ l.val then
        2 / η₂ * ‖rv k l‖ ^ 2 + (if k = l then 2 * η₂ else 0) else 0)) ≤
      2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) + 2 * η₂ * d := by
    have hsplit : ∀ k l : Fin d, (if r ≤ k.val ∧ r ≤ l.val then
        2 / η₂ * ‖rv k l‖ ^ 2 + (if k = l then 2 * η₂ else 0) else 0) =
        2 / η₂ * (if r ≤ k.val ∧ r ≤ l.val then ‖rv k l‖ ^ 2 else 0) +
        (if r ≤ k.val ∧ r ≤ l.val ∧ k = l then 2 * η₂ else 0) := by
      intro k l
      by_cases h : r ≤ k.val ∧ r ≤ l.val
      · rw [if_pos h, if_pos h]
        by_cases hkl : k = l
        · rw [if_pos hkl, if_pos ⟨h.1, h.2, hkl⟩]
        · rw [if_neg hkl, if_neg (fun h' => hkl h'.2.2)]
      · rw [if_neg h, if_neg h, if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]; ring
    simp only [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      have := termC C (by linarith) n hn hρ.1 hρhat r hrk hrel hv
      simpa [rv] using this
    · have : ∀ k : Fin d, (∑ l : Fin d, (if r ≤ k.val ∧ r ≤ l.val ∧ k = l then 2 * η₂ else 0)) ≤ 2 * η₂ := by
        intro k
        rw [Finset.sum_eq_single k]
        · split_ifs <;> linarith
        · intro l _ hl; rw [if_neg]; rintro ⟨_, _, h⟩; exact hl h.symm
        · simp
      calc (∑ k : Fin d, ∑ l : Fin d, (if r ≤ k.val ∧ r ≤ l.val ∧ k = l then 2 * η₂ else 0))
          ≤ ∑ _k : Fin d, 2 * η₂ := Finset.sum_le_sum (fun k _ => this k)
        _ = 2 * η₂ * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc (∑ k, ∑ l, 2 / (s k + s l) * ‖braket (v k) X (v l)‖ ^ 2)
      ≤ ∑ k, ∑ l, ((if (min k l).val < r then 4 / s (min k l) * ‖D k l‖ ^ 2 else 0) +
          (if k = l ∧ k.val < r then 8 * δ else 0) +
          (if r ≤ k.val ∧ r ≤ l.val then 2 / η₂ * ‖rv k l‖ ^ 2 + (if k = l then 2 * η₂ else 0)
            else 0)) := Finset.sum_le_sum (fun k _ => Finset.sum_le_sum (fun l _ => hpt k l))
    _ = (∑ k : Fin d, ∑ l : Fin d, (if (min k l).val < r then 4 / s (min k l) * ‖D k l‖ ^ 2 else 0)) +
        (∑ k : Fin d, ∑ l : Fin d, (if k = l ∧ k.val < r then 8 * δ else 0)) +
        (∑ k : Fin d, ∑ l : Fin d, (if r ≤ k.val ∧ r ≤ l.val then
          2 / η₂ * ‖rv k l‖ ^ 2 + (if k = l then 2 * η₂ else 0) else 0)) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ 4 * K1 * r * δ + 8 * r * δ + (2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) + 2 * η₂ * d) := by
        linarith [hsum1, hsum2, hsum3]
    _ = (8 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 + 8) * r * δ +
        2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) + 2 * η₂ * d := by
        rw [hK1]; ring

end Main

section Part1

variable {d : ℕ}

lemma eig_matrix {σ : Matrix (Fin d) (Fin d) ℂ} {v : Fin d → Fin d → ℂ} (s : Fin d → ℝ)
    (hs : ∀ j, σ *ᵥ v j = ((s j : ℝ) : ℂ) • v j) :
    σ * colM v = colM v * diagonal (fun k => (s k : ℂ)) := by
  ext a j
  rw [Matrix.mul_diagonal]
  have := congrFun (hs j) a
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
  simp only [Matrix.mul_apply, colM, Matrix.of_apply]
  rw [this]; ring

theorem part1 (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (C : ℝ) (hC : 1 ≤ C) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (d n r : ℕ) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (η₂ : ℝ),
        0 < n → QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r → 1 ≤ r → r ≤ d →
        ρhat.IsHermitian →
        (ρhat + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef →
        RelErr C n ρ ρhat → IsOrderedEigenbasis ρhat v →
        c₁ * Real.sqrt (r * d) / n ≤ η₂ → η₂ ≤ c₂ * Real.sqrt (r * d) / n →
        chiSq ρ (rhoTildeChi2 ρhat v r (2 * d / n) η₂) ≤
          ENNReal.ofReal (K * (r * d / n) + K * Real.sqrt (r * (d : ℝ) ^ 3) / n) := by
  classical
  set K1 : ℝ := 8 * (C * Real.sqrt (C ^ 2 + 2)) ^ 2 + 8 with hK1
  set K2 : ℝ := 2 * (C + 1) ^ 4 / c₁ + 2 * c₂ with hK2
  refine ⟨max K1 K2, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro d n r ρ ρhat v η₂ hn hρ hrk hr1 hrd hρhat hpsd hrel hv hη1 hη2
  have hd : 0 < d := by omega
  set δ : ℝ := (d / n : ℝ) with hδdef
  have hδ : 0 < δ := by positivity
  have hrdpos : 0 < (r : ℝ) * d := by positivity
  set q := Real.sqrt (r * d) with hq
  have hqpos : 0 < q := Real.sqrt_pos.mpr hrdpos
  have hη : 0 < η₂ := lt_of_lt_of_le (by positivity) hη1
  set a := spec ρhat with ha
  -- eigenvalue lower bound
  have hlow : ∀ k, -δ ≤ a k := by
    intro k
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpsd).2 (v k)
    have h2 : (ρhat + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) *ᵥ v k =
        ((a k : ℝ) : ℂ) • v k + ((d / n : ℝ) : ℂ) • v k := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv.2 k]
    rw [h2, dotProduct_add, dotProduct_smul, dotProduct_smul, hv.1 k k, if_pos rfl,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h1
    have := Complex.nonneg_iff.mp h1
    simp only [Complex.add_re, Complex.ofReal_re] at this
    linarith [this.1]
  -- the eigenvalues of ρ̃ in the basis v
  set s : Fin d → ℝ := fun k => if k.val < r then a k + 2 * δ else η₂ with hsdef
  have hspos : ∀ k, 0 < s k := by
    intro k; simp only [hsdef]; split_ifs
    · linarith [hlow k]
    · exact hη
  set σ := rhoTildeChi2 ρhat v r (2 * d / n) η₂ with hσdef
  have hσeig : ∀ k, σ *ᵥ v k = ((s k : ℝ) : ℂ) • v k := by
    intro k
    simp only [hσdef, rhoTildeChi2, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec, proj_basis hv.1]
    by_cases hk : k.val < r
    · simp only [if_pos hk, hv.2 k, Matrix.mulVec_smul, proj_basis hv.1, hsdef]
      rw [sub_self, smul_zero, add_zero, ← add_smul]
      congr 1
      push_cast [hδdef, ha]
      ring
    · simp only [if_neg hk, Matrix.mulVec_zero, smul_zero, zero_add, sub_zero, hsdef]
  have hσh : σᴴ = σ := by
    simp only [hσdef, rhoTildeChi2, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, projHerm,
      hρhat.eq, Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.mul_assoc]
  have hσH : σ.IsHermitian := hσh
  -- kernel condition
  have hker : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0 := by
    intro x hx
    have hcoef : ∀ k, star (v k) ⬝ᵥ x = 0 := by
      intro k
      have h1 : star (v k) ⬝ᵥ (σ *ᵥ x) = star (σ *ᵥ v k) ⬝ᵥ x := herm_braket hσh _ _
      rw [hx, dotProduct_zero, hσeig k, star_smul, smul_dotProduct] at h1
      have hsk : (star ((s k : ℝ) : ℂ)) ≠ 0 := by
        rw [Complex.star_def, Complex.conj_ofReal]; exact_mod_cast (hspos k).ne'
      exact (smul_eq_zero.mp h1.symm).resolve_left hsk
    have hx0 : x = 0 := by
      funext i
      rw [reconstruct hv.1 x i]
      simp [hcoef]
    rw [hx0, Matrix.mulVec_zero]
  -- Mathlib eigenbasis of σ
  set E := (hσH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ) with hE
  set lam := hσH.eigenvalues with hlam
  have hEu : Eᴴ * E = 1 := by
    have := (hσH.eigenvectorUnitary).property
    rw [Matrix.mem_unitaryGroup_iff'] at this
    simpa [Matrix.star_eq_conjTranspose] using this
  have hEe : σ * E = E * diagonal (fun k => (lam k : ℂ)) := by
    ext a j
    rw [Matrix.mul_diagonal]
    have := congrFun (hσH.mulVec_eigenvectorBasis j) a
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply] at this
    simp only [Matrix.mul_apply, hE, Matrix.IsHermitian.eigenvectorUnitary_apply]
    rw [this, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
    simp [hlam]
    ring
  have hlampos : ∀ k, 0 < lam k := by
    intro k
    set e : Fin d → ℂ := fun y => E y k
    have he : σ *ᵥ e = ((lam k : ℝ) : ℂ) • e := by
      have := hσH.mulVec_eigenvectorBasis k
      funext y
      have hy := congrFun this y
      simp only [Pi.smul_apply] at hy
      simp only [e, hE, Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.smul_apply, smul_eq_mul]
      rw [hy, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      simp [hlam]
    have hunit : star e ⬝ᵥ e = 1 := by
      have := congrFun (congrFun hEu k) k
      rw [Matrix.one_apply_eq] at this
      rw [← this]
      simp [e, Matrix.mul_apply, dotProduct, Matrix.conjTranspose_apply]
    have hexp1 : expect σ e = lam k := by
      unfold expect
      rw [he, dotProduct_smul, hunit, smul_eq_mul, mul_one, Complex.ofReal_re]
    have hexp2 := diagonal_form hv.1 σ s hσeig e
    rw [hexp1] at hexp2
    rw [hexp2]
    have hc1 : (∑ j, ‖star (v j) ⬝ᵥ e‖ ^ 2) = 1 := by
      rw [parseval hv.1 e, ← self_re, hunit]; simp
    obtain ⟨j, hj⟩ : ∃ j, 0 < ‖star (v j) ⬝ᵥ e‖ ^ 2 := by
      by_contra hcon
      push_neg at hcon
      have : (∑ j, ‖star (v j) ⬝ᵥ e‖ ^ 2) ≤ 0 :=
        Finset.sum_nonpos (fun j _ => hcon j)
      linarith
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hspos i).le (sq_nonneg _))
      ⟨j, Finset.mem_univ _, mul_pos (hspos j) hj⟩
  -- unfold chiSq
  have hchi : chiSq ρ σ = ENNReal.ofReal (∑ i, ∑ j, 2 / (lam i + lam j) *
      ‖braket (fun y => E y i) (ρ - σ) (fun y => E y j)‖ ^ 2) := by
    rw [chiSq, dif_pos hσH, if_pos hker]
  rw [hchi]
  apply ENNReal.ofReal_le_ofReal
  -- change of basis
  have hcolE : colM (fun i y => E y i) = E := by ext a i; rfl
  have hbE : ∀ i j, braket (fun y => E y i) (ρ - σ) (fun y => E y j) = (Eᴴ * (ρ - σ) * E) i j := by
    intro i j
    have := braket_colM (fun i y => E y i) (ρ - σ) i j
    rw [hcolE] at this
    exact this
  simp only [hbE]
  rw [chi_basis_eq σ (ρ - σ) hσh E (colM v) lam s hlampos hspos hEu (colM_orth hv.1) hEe
    (eig_matrix s hσeig)]
  simp only [← braket_colM]
  -- main estimate
  have hX : ∀ k l, braket (v k) (ρ - σ) (v l) =
      braket (v k) ρ (v l) - if k = l then ((s l : ℝ) : ℂ) else 0 := by
    intro k l
    rw [braket_sub, braket_of_eig hv.1 s hσeig]
  have hmain := main_v C hC n hn r hr1 hrd hρ hrk hρhat hrel hv η₂ hη hlow (ρ - σ) s
    (fun k => rfl) hX
  refine le_trans hmain ?_
  -- arithmetic
  have hsq3 : Real.sqrt (r * (d : ℝ) ^ 3) = q * d := by
    rw [hq, show (r : ℝ) * (d : ℝ) ^ 3 = (r * d) * (d * d) by ring, Real.sqrt_mul hrdpos.le,
      Real.sqrt_mul_self (by positivity)]
  have hq2 : q ^ 2 = r * d := Real.sq_sqrt hrdpos.le
  rw [hsq3]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hT1 : K1 * r * δ ≤ max K1 K2 * (r * d / n) := by
    rw [hδdef, show K1 * r * (d / n : ℝ) = K1 * (r * d / n) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hT2 : 2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) + 2 * η₂ * d ≤ K2 * (q * d) / n := by
    have hinv : 1 / η₂ ≤ n / (c₁ * q) := by
      rw [div_le_div_iff₀ hη (by positivity)]
      have : c₁ * q / n ≤ η₂ := hη1
      rw [div_le_iff₀ hnpos] at this
      linarith
    have e1 : 2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) = 2 * (C + 1) ^ 4 * (r * δ ^ 2) * (1 / η₂) := by
      ring
    have e2 : 2 * (C + 1) ^ 4 * (r * δ ^ 2) * (n / (c₁ * q)) = 2 * (C + 1) ^ 4 / c₁ * (q * d) / n := by
      rw [hδdef]
      field_simp
      linarith [hq2]
    have h1 : 2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) ≤ 2 * (C + 1) ^ 4 / c₁ * (q * d) / n := by
      rw [e1, ← e2]
      exact mul_le_mul_of_nonneg_left hinv (by positivity)
    have h2 : 2 * η₂ * d ≤ 2 * c₂ * (q * d) / n := by
      have : η₂ ≤ c₂ * q / n := hη2
      calc 2 * η₂ * d ≤ 2 * (c₂ * q / n) * d := by
            apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
        _ = 2 * c₂ * (q * d) / n := by ring
    calc 2 / η₂ * (r * ((C + 1) ^ 2 * δ) ^ 2) + 2 * η₂ * d
        ≤ 2 * (C + 1) ^ 4 / c₁ * (q * d) / n + 2 * c₂ * (q * d) / n := add_le_add h1 h2
      _ = K2 * (q * d) / n := by rw [hK2]; ring
  have hT2' : K2 * (q * d) / n ≤ max K1 K2 * (q * d) / n := by
    apply div_le_div_of_nonneg_right _ hnpos.le
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  linarith

end Part1

section MixEst

variable {d s : ℕ}

lemma pure_psd {a : Type} [Fintype a] [DecidableEq a] (w : a → ℂ) : (pure w).PosSemidef := by
  have : pure w = (Matrix.of fun i (_ : Unit) => w i) * (Matrix.of fun i (_ : Unit) => w i)ᴴ := by
    ext i j
    simp [MixedCloning.Optimal.pure, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [this]
  exact Matrix.posSemidef_self_mul_conjTranspose _

lemma mixEst_eq (n : ℕ) (hn : 0 < n) (v : Fin d × Fin s → ℂ) :
    mixEst n v + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      (((d * s + n : ℝ) / n : ℝ) : ℂ) • (∑ z : Fin s, pure (fun i => v (i, z))) +
        ((((d : ℝ) - s) / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) := by
  ext i j
  simp only [mixEst, ptrace2, gpsEst, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.one_apply, Matrix.sum_apply, smul_eq_mul, Finset.sum_sub_distrib, Fintype.card_prod,
    Fintype.card_fin, MixedCloning.Optimal.pure]
  have hz : (∑ z : Fin s, ((n : ℂ)⁻¹ * if (i, z) = (j, z) then 1 else 0)) =
      (n : ℂ)⁻¹ * (if i = j then (s : ℂ) else 0) := by
    rw [← Finset.mul_sum]
    congr 1
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hz, ← Finset.mul_sum]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  by_cases h : i = j
  · simp only [h, if_true]
    push_cast
    field_simp
    ring
  · simp only [h, if_false]
    push_cast
    field_simp
    ring

lemma mixEst_psd (n : ℕ) (hn : 0 < n) (hsd : s ≤ d) (v : Fin d × Fin s → ℂ) :
    (mixEst n v + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
  rw [mixEst_eq n hn v]
  have hc : (0 : ℂ) ≤ (((d * s + n : ℝ) / n : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]; positivity
  have ht : (0 : ℂ) ≤ ((((d : ℝ) - s) / n : ℝ) : ℂ) := by
    rw [Complex.zero_le_real]
    have : (s : ℝ) ≤ d := by exact_mod_cast hsd
    apply div_nonneg (by linarith) (by positivity)
  apply Matrix.PosSemidef.add
  · apply Matrix.PosSemidef.smul _ hc
    exact Matrix.posSemidef_sum _ (fun z _ => pure_psd _)
  · exact Matrix.PosSemidef.smul Matrix.PosSemidef.one ht

lemma mixEst_herm (n : ℕ) (hn : 0 < n) (hsd : s ≤ d) (v : Fin d × Fin s → ℂ) :
    (mixEst n v).IsHermitian := by
  have h := (mixEst_psd n hn hsd v).1
  have h2 : (((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  have := h.sub h2
  simpa using this

end MixEst

theorem part2 (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (d r s n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ₀ : Fin d × Fin s → ℂ) (η₂ ε : ℝ),
        QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r → 1 ≤ r → r ≤ d → s ≤ d →
        IsPurification ρ ψ₀ → 0 < ε → C₀ * Real.sqrt (r * (d : ℝ) ^ 3) / ε ≤ n →
        c₁ * Real.sqrt (r * d) / n ≤ η₂ → η₂ ≤ c₂ * Real.sqrt (r * d) / n →
        mixJoint d s n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
          chiSq ρ (rhoTildeChi2 (mixEst n p.2) v r (2 * d / n) η₂) ≤ ENNReal.ofReal ε} ≥
          ENNReal.ofReal 0.99 := by
  obtain ⟨K, hK, hbound⟩ := part1 c₁ c₂ hc₁ hc₂ 432 (by norm_num)
  refine ⟨2 * K, by positivity, ?_⟩
  intro d r s n ρ ψ₀ η₂ ε hρ hrk hr1 hrd hsd hψ hε hn hη1 hη2
  have hd : 0 < d := by omega
  have hsq : 0 < Real.sqrt (r * (d : ℝ) ^ 3) := by
    apply Real.sqrt_pos.mpr
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
    positivity
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hn0 : 0 < n := by exact_mod_cast hnpos
  have h48 := SpecBeyondKW.theorem_4_8 d s n hn0 hsd ρ hρ ψ₀ hψ
  refine le_trans h48 (MeasureTheory.measure_mono ?_)
  intro p hp
  simp only [Set.mem_setOf_eq] at hp ⊢
  intro v hv
  have hb := hbound d n r ρ (mixEst n p.2) v η₂ hn0 hρ hrk hr1 hrd (mixEst_herm n hn0 hsd p.2)
    (mixEst_psd n hn0 hsd p.2) hp hv hη1 hη2
  refine le_trans hb (ENNReal.ofReal_le_ofReal ?_)
  -- arithmetic: K (rd/n) + K √(rd³)/n ≤ ε
  have hrd' : (r : ℝ) * d ≤ Real.sqrt (r * (d : ℝ) ^ 3) := by
    have h1 : (r : ℝ) ≤ d := by exact_mod_cast hrd
    have h0 : (0 : ℝ) ≤ r := by positivity
    rw [show (r : ℝ) * d = Real.sqrt ((r * d) ^ 2) by
      rw [Real.sqrt_sq (by positivity)]]
    apply Real.sqrt_le_sqrt
    have : (r : ℝ) ^ 2 * d ^ 2 ≤ r * d ^ 3 := by
      have := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ r * d ^ 2 by positivity)
      nlinarith
    nlinarith
  have hkey : Real.sqrt (r * (d : ℝ) ^ 3) / n ≤ ε / (2 * K) := by
    rw [div_le_div_iff₀ hnpos (by positivity)]
    have := hn
    rw [div_le_iff₀ hε] at this
    nlinarith
  have h1 : K * (r * d / n) ≤ K * (Real.sqrt (r * (d : ℝ) ^ 3) / n) := by
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact div_le_div_of_nonneg_right hrd' hnpos.le
  have h2 : K * (Real.sqrt (r * (d : ℝ) ^ 3) / n) ≤ ε / 2 := by
    calc K * (Real.sqrt (r * (d : ℝ) ^ 3) / n) ≤ K * (ε / (2 * K)) :=
          mul_le_mul_of_nonneg_left hkey hK.le
      _ = ε / 2 := by field_simp
  have e : K * Real.sqrt (r * (d : ℝ) ^ 3) / n = K * (Real.sqrt (r * (d : ℝ) ^ 3) / n) := by ring
  rw [e]
  linarith

end P611

/-- **Proposition 6.11**, arXiv:2607.27117v1, p. 54. Fix constants `0 < c₁` and `c₂` for `η₂ = Θ(√(rd)/n)`
(`c₁ √(rd)/n ≤ η₂ ≤ c₂ √(rd)/n`) and `η₁ = 2d/n`. Let `ρ ∈ ℂ^{d×d}` be a mixed state of rank at most
`r` (`1 ≤ r ≤ d`), `v` an ordered eigenbasis of `ρ̂`, `Π` the projector onto its top `r`
eigenvectors and `ρ̃_χ² = Πρ̂Π + η₁ Π + η₂ (I − Π)` (Eq. (54)).
(1) For every `C ≥ 1` there is `K > 0` (depending on `C, c₁, c₂`) such that, for every Hermitian `ρ̂`
with `ρ̂ ⪰ −(d/n) I` (true for every output of `Mix(A_GPS)`, Section 6.3) conditioned on the relative
error bound with constant `C`, `D_χ²(ρ‖ρ̃_χ²) ≤ K·rd/n + K·√(rd³)/n`.
(2) Thus there is `C₀ > 0` (depending on `c₁, c₂`) such that, with `ρ̂` the output of `Mix(A_GPS)` on
`n ≥ C₀ √(rd³)/ε` copies (purifying into `ℂ^d ⊗ ℂ^s` for any `rank ρ ≤ s ≤ d`; the paper uses the
full-rank purification `s = d`), `ε > 0`, with probability at least `0.99`,
`D_χ²(ρ‖ρ̃_χ²) ≤ ε` (for every ordered eigenbasis of `ρ̂`). -/
theorem solution (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    (∀ C : ℝ, 1 ≤ C → ∃ K : ℝ, 0 < K ∧
      ∀ (d n r : ℕ) (ρ ρhat : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → Fin d → ℂ) (η₂ : ℝ),
        0 < n → QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r → 1 ≤ r → r ≤ d →
        ρhat.IsHermitian →
        (ρhat + ((d / n : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef →
        RelErr C n ρ ρhat → IsOrderedEigenbasis ρhat v →
        c₁ * Real.sqrt (r * d) / n ≤ η₂ → η₂ ≤ c₂ * Real.sqrt (r * d) / n →
        chiSq ρ (rhoTildeChi2 ρhat v r (2 * d / n) η₂) ≤
          ENNReal.ofReal (K * (r * d / n) + K * Real.sqrt (r * (d : ℝ) ^ 3) / n)) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (d r s n : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (ψ₀ : Fin d × Fin s → ℂ) (η₂ ε : ℝ),
        QAlgorithms.IsDensityMatrix ρ → ρ.rank ≤ r → 1 ≤ r → r ≤ d → s ≤ d →
        IsPurification ρ ψ₀ → 0 < ε → C₀ * Real.sqrt (r * (d : ℝ) ^ 3) / ε ≤ n →
        c₁ * Real.sqrt (r * d) / n ≤ η₂ → η₂ ≤ c₂ * Real.sqrt (r * d) / n →
        mixJoint d s n ψ₀ {p | ∀ v : Fin d → Fin d → ℂ, IsOrderedEigenbasis (mixEst n p.2) v →
          chiSq ρ (rhoTildeChi2 (mixEst n p.2) v r (2 * d / n) η₂) ≤ ENNReal.ofReal ε} ≥
          ENNReal.ofReal 0.99) :=
  ⟨fun C hC => P611.part1 c₁ c₂ hc₁ hc₂ C hC, P611.part2 c₁ c₂ hc₁ hc₂⟩
