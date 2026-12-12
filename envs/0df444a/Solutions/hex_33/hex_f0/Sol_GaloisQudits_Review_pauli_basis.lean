-- Prove2me | solution 1 for GaloisQudits.Review.pauli_basis
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-12T09:03:54.854457+00:00
-- url     : https://prove2.me/submissions/8ef8b2ac-b160-4be1-a88d-bc3dcf26ce18

import Definitions.hex_4a.hex_88.Def_GaloisQudits_Review_FieldTrace
import Definitions.hex_c1.hex_7c.Def_GaloisQudits_Review_Pauli

set_option autoImplicit false

open GaloisQudits.Review

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

private theorem bit_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have h := x.val_lt
  by_cases h0 : x.val = 0
  · exact Or.inl ((x.val_eq_zero).1 h0)
  · exact Or.inr ((ZMod.val_eq_one (by decide) x).1 (by omega))

private theorem chi_add (x y : F) : chi F (x + y) = chi F x * chi F y := by
  unfold chi
  rw [map_add]
  rcases bit_cases (tr F x) with h | h <;> rcases bit_cases (tr F y) with h' | h' <;>
    norm_num [h, h', show (1 : ZMod 2) + 1 = 0 by decide]

private theorem chi_star (x : F) : star (chi F x) = chi F x := by
  unfold chi
  split <;> simp

private theorem chi_zero : chi F 0 = 1 := by simp [chi]

private theorem chi_sum (v : ι → F) :
    (∑ w : ι → F, chi F (w ⬝ᵥ v)) = if v = 0 then (Fintype.card (ι → F) : ℂ) else 0 := by
  classical
  by_cases hv : v = 0
  · subst v
    simp [chi_zero]
  · rw [if_neg hv]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra! h
      exact hv (funext h)
    obtain ⟨y, hy⟩ := Algebra.trace_surjective (ZMod 2) F 1
    let u : ι → F := Pi.single i (y / v i)
    have hu : chi F (u ⬝ᵥ v) = -1 := by
      rw [show u ⬝ᵥ v = y by rw [show u = Pi.single i (y / v i) by rfl, single_dotProduct, div_mul_cancel₀ _ hi]]
      change tr F y = 1 at hy
      simp [chi, hy]
    have hsum := Equiv.sum_comp (Equiv.addRight u) (fun w : ι → F => chi F (w ⬝ᵥ v))
    change (∑ w : ι → F, chi F ((w + u) ⬝ᵥ v)) = _ at hsum
    simp_rw [add_dotProduct, chi_add, hu, mul_neg, mul_one, Finset.sum_neg_distrib] at hsum
    rw [neg_eq_iff_add_eq_zero, ← two_mul] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)

private theorem pauli_entry (a b i j : ι → F) :
    (pauliX a * pauliZ b) i j = if i = j + a then chi F (b ⬝ᵥ j) else 0 := by
  rw [pauliZ, Matrix.mul_diagonal, pauliX]
  split <;> simp

private theorem pauli_zx (a b : ι → F) :
    pauliZ b * pauliX a = chi F (b ⬝ᵥ a) • (pauliX a * pauliZ b) := by
  ext i j
  rw [pauliZ, Matrix.diagonal_mul, Matrix.smul_apply]
  change chi F (b ⬝ᵥ i) * pauliX a i j =
    chi F (b ⬝ᵥ a) * (pauliX a * pauliZ b) i j
  rw [pauli_entry]
  change chi F (b ⬝ᵥ i) * (if i = j + a then 1 else 0) = _
  by_cases h : i = j + a
  · rw [if_pos h, if_pos h, h, dotProduct_add, chi_add, mul_one, mul_comm]
  · simp [h]

private theorem pauli_coeff_entry (U : Matrix (ι → F) (ι → F) ℂ) (a b : ι → F) :
    pauliCoeff U a b = (Fintype.card (ι → F) : ℂ)⁻¹ * ∑ j, chi F (b ⬝ᵥ j) * U (j + a) j := by
  unfold pauliCoeff Matrix.trace
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.diag_apply, Matrix.mul_apply]
  simp only [Matrix.star_apply, pauli_entry, apply_ite star,
    chi_star, star_zero]
  rw [Finset.sum_eq_single (j + a)]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

end

section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]

private theorem pauli_orth (a b c d : ι → F) :
    pauliCoeff (pauliX c * pauliZ d) a b = if a = c ∧ b = d then 1 else 0 := by
  rw [pauli_coeff_entry]
  by_cases hac : a = c
  · subst c
    have hc : (Fintype.card (ι → F) : ℂ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have : CharP F 2 := (Algebra.charP_iff (K := ZMod 2) (L := F) 2).mp inferInstance
    have hadd : b - d = b + d := by
      funext i
      exact CharTwo.sub_eq_add (b i) (d i)
    have hbd : b + d = 0 ↔ b = d := by rw [← hadd, sub_eq_zero]
    have hsum : (∑ j, chi F (b ⬝ᵥ j) * (pauliX a * pauliZ d) (j + a) j) =
        ∑ j, chi F (j ⬝ᵥ (b + d)) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pauli_entry, if_pos rfl, ← chi_add, ← add_dotProduct, dotProduct_comm]
    rw [hsum]
    rw [chi_sum]
    by_cases he : b = d
    · rw [if_pos (hbd.mpr he), if_pos ⟨rfl, he⟩, inv_mul_cancel₀ hc]
    · rw [if_neg (he ∘ hbd.mp), if_neg (fun h => he h.2), mul_zero]
  · have hn (j : ι → F) : j + a ≠ j + c := fun h => hac (add_left_cancel h)
    simp [pauli_entry, hn, hac]

private noncomputable def pauliCoeffMap (a b : ι → F) :
    Matrix (ι → F) (ι → F) ℂ →ₗ[ℂ] ℂ :=
  (Fintype.card (ι → F) : ℂ)⁻¹ •
    (Matrix.traceLinearMap (ι → F) ℂ ℂ).comp (LinearMap.mulLeft ℂ (star (pauliX a * pauliZ b)))

private theorem pauliCoeffMap_apply (U : Matrix (ι → F) (ι → F) ℂ) (a b : ι → F) :
    pauliCoeffMap a b U = pauliCoeff U a b := rfl

private theorem pauli_coefficient_sum (c : ((ι → F) × (ι → F)) → ℂ) (i : (ι → F) × (ι → F)) :
    pauliCoeff (∑ j, c j • (pauliX j.1 * pauliZ j.2)) i.1 i.2 = c i := by
  rw [← pauliCoeffMap_apply, map_sum]
  simp only [map_smul, pauliCoeffMap_apply, pauli_orth, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    have h' : ¬ (i.1 = j.1 ∧ i.2 = j.2) := fun hj => h (Prod.ext hj.1.symm hj.2.symm)
    simp [h']
  · simp

private theorem pauli_expansion (U : Matrix (ι → F) (ι → F) ℂ) :
    U = ∑ a, ∑ b, pauliCoeff U a b • (pauliX a * pauliZ b) := by
  let P : (ι → F) × (ι → F) → Matrix (ι → F) (ι → F) ℂ :=
    fun j => pauliX j.1 * pauliZ j.2
  have hP : LinearIndependent ℂ P := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg i
    rw [← pauli_coefficient_sum g i]
    change pauliCoeff (∑ j, g j • P j) i.1 i.2 = 0
    rw [hg, ← pauliCoeffMap_apply, map_zero]
  have hcard : Fintype.card ((ι → F) × (ι → F)) =
      Module.finrank ℂ (Matrix (ι → F) (ι → F) ℂ) := by
    simp [Fintype.card_prod, Module.finrank_matrix]
  let b := basisOfLinearIndependentOfCardEqFinrank hP hcard
  have hb : (b : ((ι → F) × (ι → F)) → Matrix (ι → F) (ι → F) ℂ) = P :=
    coe_basisOfLinearIndependentOfCardEqFinrank _ _
  have hsum : ∑ i, b.repr U i • P i = U := by
    rw [← hb]
    exact b.sum_repr U
  calc
    U = ∑ i, b.repr U i • P i := hsum.symm
    _ = ∑ i, pauliCoeff U i.1 i.2 • P i := by
      apply Finset.sum_congr rfl
      intro i _
      have hi := pauli_coefficient_sum (fun j => b.repr U j) i
      change pauliCoeff (∑ j, b.repr U j • P j) i.1 i.2 = _ at hi
      rw [hsum] at hi
      rw [hi]
    _ = _ := Fintype.sum_prod_type _

end

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {F : Type} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F] :
    (∀ a b c d : ι → F,
      (Fintype.card (ι → F) : ℂ)⁻¹ * Matrix.trace (star (pauliX a * pauliZ b) * (pauliX c * pauliZ d)) =
        if a = c ∧ b = d then 1 else 0) ∧
    (∀ (U : Matrix (ι → F) (ι → F) ℂ) (c : (ι → F) → (ι → F) → ℂ),
      U = ∑ a, ∑ b, c a b • (pauliX a * pauliZ b) ↔ c = fun a b => pauliCoeff U a b) := by
  refine ⟨pauli_orth, ?_⟩
  intro U c
  constructor
  · intro h
    funext a b
    have hsum := (Fintype.sum_prod_type
      (fun j : (ι → F) × (ι → F) => c j.1 j.2 • (pauliX j.1 * pauliZ j.2)))
    rw [← hsum] at h
    rw [h]
    exact (pauli_coefficient_sum (fun j => c j.1 j.2) (a, b)).symm
  · rintro rfl
    exact pauli_expansion U
