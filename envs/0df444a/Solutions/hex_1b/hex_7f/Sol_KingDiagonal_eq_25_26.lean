-- Prove2me | solution 1 for KingDiagonal.eq_25_26
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:30:40.161797+00:00
-- url     : https://prove2.me/submissions/7dddcb26-2c4a-460d-bf1e-50cfd1168562

import Mathlib
import Definitions.hex_3d.hex_61.Def_KingDiagonal_blockDiag

open scoped Matrix Kronecker ComplexOrder
open KingDiagonal Polynomial

lemma exists_interp (S : Finset ℝ) (f : ℝ → ℝ) : ∃ q : ℝ[X], ∀ x ∈ S, q.eval x = f x :=
  ⟨Lagrange.interpolate S id f, fun x hx => by
    simpa using Lagrange.eval_interpolate_at_node (v := id) (r := f) (Set.injOn_id _) hx⟩

lemma cfc_eq_aeval {ι : Type*} [Fintype ι] [DecidableEq ι] (a : Matrix ι ι ℂ) (ha : a.IsHermitian)
    (f : ℝ → ℝ) (q : ℝ[X]) (hq : ∀ x ∈ spectrum ℝ a, q.eval x = f x) :
    cfc f a = aeval a q := by
  rw [← cfc_polynomial q a ha.isSelfAdjoint]
  exact cfc_congr fun x hx => (hq x hx).symm

noncomputable def blockDiagAlgHom (n s : Type*) [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s] :
    (n → Matrix s s ℂ) →ₐ[ℝ] Matrix (n × s) (n × s) ℂ where
  toFun := blockDiag
  map_one' := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiag, Matrix.one_apply]; by_cases h : i = j <;> simp [h]
  map_mul' X Y := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockDiag, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type, Pi.mul_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  map_zero' := by ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiag]
  map_add' X Y := by ext ⟨i, a⟩ ⟨j, b⟩; simp [blockDiag]; split_ifs <;> simp
  commutes' r := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp [blockDiag, Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one]
    by_cases h : i = j <;> by_cases h2 : a = b <;> simp [h, h2, Matrix.one_apply]

noncomputable def kronOneAlgHom (n s : Type*) [Fintype n] [DecidableEq n] [Fintype s] [DecidableEq s] :
    Matrix n n ℂ →ₐ[ℝ] Matrix (n × s) (n × s) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix s s ℂ)
  map_one' := by simp
  map_mul' X Y := by rw [← Matrix.mul_kronecker_mul, mul_one]
  map_zero' := by simp
  map_add' X Y := by simp [Matrix.add_kronecker]
  commutes' r := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_kronecker]

theorem solution {n r s : Type*} [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r]
    [Fintype s] [DecidableEq s] (V : n → Matrix r s ℂ) (G : Matrix n n ℂ) (hG : G.PosSemidef)
    (p : ℝ) (hp : 1 ≤ p) :
    cfc (fun x : ℝ => x ^ p) ((blockDiag V)ᴴ * blockDiag V) =
        blockDiag (fun i => cfc (fun x : ℝ => x ^ p) ((V i)ᴴ * V i)) ∧
      cfc (fun x : ℝ => x ^ p) (G ⊗ₖ (1 : Matrix s s ℂ)) =
        cfc (fun x : ℝ => x ^ p) G ⊗ₖ (1 : Matrix s s ℂ) ∧
      (cfc (fun x : ℝ => x ^ p) ((blockDiag V)ᴴ * blockDiag V) *
          cfc (fun x : ℝ => x ^ p) (G ⊗ₖ (1 : Matrix s s ℂ))).trace =
        ∑ i, (cfc (fun x : ℝ => x ^ p) ((V i)ᴴ * V i)).trace * cfc (fun x : ℝ => x ^ p) G i i := by
  set f : ℝ → ℝ := fun x => x ^ p
  have hVV : (blockDiag V)ᴴ * blockDiag V = blockDiag (fun i => (V i)ᴴ * V i) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [blockDiag, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Fintype.sum_prod_type]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  have c1 : cfc f ((blockDiag V)ᴴ * blockDiag V) = blockDiag (fun i => cfc f ((V i)ᴴ * V i)) := by
    rw [hVV]
    have hH : ∀ i, ((V i)ᴴ * V i).IsHermitian := fun i => Matrix.isHermitian_conjTranspose_mul_self _
    have hB : (blockDiag (fun i => (V i)ᴴ * V i)).IsHermitian := by
      rw [← hVV]; exact Matrix.isHermitian_conjTranspose_mul_self _
    classical
    obtain ⟨q, hq⟩ := exists_interp ((Matrix.finite_real_spectrum (A := blockDiag (fun i => (V i)ᴴ * V i))).toFinset ∪
      Finset.univ.biUnion fun i => (Matrix.finite_real_spectrum (A := (V i)ᴴ * V i)).toFinset) f
    rw [cfc_eq_aeval _ hB f q (fun x hx => hq x (by simp [hx]))]
    have : ∀ i, cfc f ((V i)ᴴ * V i) = aeval ((V i)ᴴ * V i) q := fun i =>
      cfc_eq_aeval _ (hH i) f q (fun x hx => hq x (by simp; right; exact ⟨i, hx⟩))
    simp_rw [this]
    have h2 := aeval_algHom_apply (blockDiagAlgHom n s) (fun i => (V i)ᴴ * V i) q
    rw [aeval_pi_apply] at h2
    exact h2
  have c2 : cfc f (G ⊗ₖ (1 : Matrix s s ℂ)) = cfc f G ⊗ₖ (1 : Matrix s s ℂ) := by
    have hB : (G ⊗ₖ (1 : Matrix s s ℂ)).IsHermitian := by
      have := hG.1; unfold Matrix.IsHermitian at *; rw [Matrix.conjTranspose_kronecker, this]; simp
    classical
    obtain ⟨q, hq⟩ := exists_interp ((Matrix.finite_real_spectrum (A := G ⊗ₖ (1 : Matrix s s ℂ))).toFinset ∪
      (Matrix.finite_real_spectrum (A := G)).toFinset) f
    rw [cfc_eq_aeval _ hB f q (fun x hx => hq x (by simp [hx])),
      cfc_eq_aeval _ hG.1 f q (fun x hx => hq x (by simp [hx]))]
    exact (aeval_algHom_apply (kronOneAlgHom n s) G q)
  refine ⟨c1, c2, ?_⟩
  rw [c1, c2]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blockDiag, Matrix.of_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  simp [ite_mul]
