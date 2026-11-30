-- Prove2me | Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
-- name    : SYK_Model_StandardRepresentation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:03:36.572576+00:00
-- url     : https://prove2.me/theorems/5ab410d3-35ce-51b5-bd0e-ac757363b45f
-- title:
--   Standard Representation
-- statement:
--   Definitions and structural lemmas for Standard Representation, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Model/StandardRepresentation.lean

module
public import Definitions.hex_67.hex_b4.Def_SYK_Model_Majorana
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Theorems.hex_cf.hex_27.Thm_SYK_length_orderedIndices
attribute [local simp] SYK.length_orderedIndices


set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open scoped BigOperators Kronecker
namespace SYK
@[reducible, expose]
def StandardBasis : ℕ → Type
  | 0 => Unit
  | m + 1 => Fin 2 × StandardBasis m
instance standardBasisFintype : (m : ℕ) → Fintype (StandardBasis m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => by
      letI := standardBasisFintype m
      exact inferInstanceAs (Fintype (Fin 2 × StandardBasis m))
instance standardBasisDecidableEq : (m : ℕ) → DecidableEq (StandardBasis m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => by
      letI := standardBasisDecidableEq m
      exact inferInstanceAs (DecidableEq (Fin 2 × StandardBasis m))
instance standardBasisNonempty : (m : ℕ) → Nonempty (StandardBasis m)
  | 0 => inferInstanceAs (Nonempty Unit)
  | m + 1 => by
      letI := standardBasisNonempty m
      exact inferInstanceAs (Nonempty (Fin 2 × StandardBasis m))
@[simp]
theorem standardBasis_card (m : ℕ) : Fintype.card (StandardBasis m) = 2 ^ m := by
  induction m with
  | zero => simp [StandardBasis]
  | succ m ih => simp [StandardBasis, Fintype.card_prod, ih, pow_succ, Nat.mul_comm]
def jordanWignerPauli (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if b = 0 then !![0, 1; 1, 0] else !![0, -Complex.I; Complex.I, 0]
def jordanWignerZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
theorem pauli_sq (b : Fin 2) : jordanWignerPauli b * jordanWignerPauli b = 1 := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [jordanWignerPauli, Matrix.mul_apply, Fin.sum_univ_two]
theorem z_sq : jordanWignerZ * jordanWignerZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jordanWignerZ, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauli_star (b : Fin 2) : star (jordanWignerPauli b) = jordanWignerPauli b := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [jordanWignerPauli, Matrix.star_eq_conjTranspose]
theorem z_star : star jordanWignerZ = jordanWignerZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jordanWignerZ, Matrix.star_eq_conjTranspose]
theorem pauli_anticommute (b c : Fin 2) (h : b ≠ c) :
    jordanWignerPauli b * jordanWignerPauli c = -(jordanWignerPauli c * jordanWignerPauli b) := by
  fin_cases b <;> fin_cases c <;> try contradiction
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [jordanWignerPauli, Matrix.mul_apply, Fin.sum_univ_two]
theorem pauli_z_anticommute (b : Fin 2) :
    jordanWignerPauli b * jordanWignerZ = -(jordanWignerZ * jordanWignerPauli b) := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [jordanWignerPauli, jordanWignerZ, Matrix.mul_apply, Fin.sum_univ_two]
def jordanWigner : (m : ℕ) → Fin m → Fin 2 → Matrix (StandardBasis m) (StandardBasis m) ℂ
  | 0, i, _ => Fin.elim0 i
  | m + 1, i, b => Fin.cases
      (jordanWignerPauli b ⊗ₖ (1 : Matrix (StandardBasis m) (StandardBasis m) ℂ))
      (fun j => jordanWignerZ ⊗ₖ jordanWigner m j b) i
theorem jordanWigner_sq (m : ℕ) (i : Fin m) (b : Fin 2) :
    jordanWigner m i b * jordanWigner m i b = 1 := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change (jordanWignerPauli b ⊗ₖ (1 : Matrix (StandardBasis m) _ ℂ)) *
          (jordanWignerPauli b ⊗ₖ 1) = 1
        rw [← Matrix.mul_kronecker_mul, pauli_sq, Matrix.one_mul, Matrix.one_kronecker_one]
      · change (jordanWignerZ ⊗ₖ jordanWigner m j b) *
          (jordanWignerZ ⊗ₖ jordanWigner m j b) = 1
        rw [← Matrix.mul_kronecker_mul, z_sq, ih, Matrix.one_kronecker_one]
theorem jordanWigner_self_adjoint (m : ℕ) (i : Fin m) (b : Fin 2) :
    star (jordanWigner m i b) = jordanWigner m i b := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · change star (jordanWignerPauli b ⊗ₖ (1 : Matrix (StandardBasis m) _ ℂ)) =
          jordanWignerPauli b ⊗ₖ 1
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one]
        rw [← Matrix.star_eq_conjTranspose, pauli_star]
      · change star (jordanWignerZ ⊗ₖ jordanWigner m j b) =
          jordanWignerZ ⊗ₖ jordanWigner m j b
        simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
        rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, z_star, ih]
theorem jordanWigner_anticommute (m : ℕ) (i j : Fin m) (b c : Fin 2)
    (h : i ≠ j ∨ b ≠ c) :
    jordanWigner m i b * jordanWigner m j c =
      -(jordanWigner m j c * jordanWigner m i b) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
      induction i using Fin.cases with
      | zero =>
          induction j using Fin.cases with
          | zero =>
              have hbc : b ≠ c := by simpa using h
              change (jordanWignerPauli b ⊗ₖ (1 : Matrix (StandardBasis m) _ ℂ)) *
                  (jordanWignerPauli c ⊗ₖ 1) = -((jordanWignerPauli c ⊗ₖ 1) *
                  (jordanWignerPauli b ⊗ₖ 1))
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, pauli_anticommute b c hbc]
              ext u v
              simp
          | succ j =>
              change (jordanWignerPauli b ⊗ₖ (1 : Matrix (StandardBasis m) _ ℂ)) *
                  (jordanWignerZ ⊗ₖ jordanWigner m j c) =
                -((jordanWignerZ ⊗ₖ jordanWigner m j c) * (jordanWignerPauli b ⊗ₖ 1))
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.mul_one, pauli_z_anticommute]
              ext u v
              simp
      | succ i =>
          induction j using Fin.cases with
          | zero =>
              have hz : jordanWignerZ * jordanWignerPauli c =
                  -(jordanWignerPauli c * jordanWignerZ) := by
                simpa only [neg_neg] using congrArg Neg.neg (pauli_z_anticommute c).symm
              change (jordanWignerZ ⊗ₖ jordanWigner m i b) *
                  (jordanWignerPauli c ⊗ₖ (1 : Matrix (StandardBasis m) _ ℂ)) =
                -((jordanWignerPauli c ⊗ₖ 1) * (jordanWignerZ ⊗ₖ jordanWigner m i b))
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
                Matrix.one_mul, Matrix.mul_one, hz]
              ext u v
              simp
          | succ j =>
              have hij : i ≠ j ∨ b ≠ c := by simpa using h
              change (jordanWignerZ ⊗ₖ jordanWigner m i b) *
                  (jordanWignerZ ⊗ₖ jordanWigner m j c) =
                -((jordanWignerZ ⊗ₖ jordanWigner m j c) * (jordanWignerZ ⊗ₖ jordanWigner m i b))
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, z_sq, ih i j hij]
              ext u v
              simp
def jordanWignerSystem (m : ℕ) :
    MajoranaSystem (m * 2) (Matrix (StandardBasis m) (StandardBasis m) ℂ) where
  ψ i := jordanWigner m (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  majorana_rel i j := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl, jordanWigner_sq]
      exact one_add_one_eq_two
    · rw [if_neg hij]
      have hp : finProdFinEquiv.symm i ≠ finProdFinEquiv.symm j :=
        fun h => hij (finProdFinEquiv.symm.injective h)
      have hs : (finProdFinEquiv.symm i).1 ≠ (finProdFinEquiv.symm j).1 ∨
          (finProdFinEquiv.symm i).2 ≠ (finProdFinEquiv.symm j).2 := by
        by_cases hfirst : (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm j).1
        · exact Or.inr (fun hsecond => hp (Prod.ext hfirst hsecond))
        · exact Or.inl hfirst
      rw [jordanWigner_anticommute m _ _ _ _ hs]
      exact neg_add_cancel _
  self_adjoint i := jordanWigner_self_adjoint m _ _
def standardMajoranaSystem (N : ℕ) (hN : Even N) :
    MajoranaSystem N (Matrix (StandardBasis (N / 2)) (StandardBasis (N / 2)) ℂ) := by
  have hsize : N = N / 2 * 2 := by
    obtain ⟨m, hm⟩ := hN
    omega
  let M := jordanWignerSystem (N / 2)
  exact {
    ψ := fun i => M.ψ (Fin.cast hsize i)
    majorana_rel := fun i j => by simpa using M.majorana_rel (Fin.cast hsize i) (Fin.cast hsize j)
    self_adjoint := fun i => M.self_adjoint (Fin.cast hsize i)
  }
end SYK


