-- Prove2me | solution 1 for HarrowNielsenRobust.property_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-15T12:45:08.042761+00:00
-- url     : https://prove2.me/submissions/3d113e0c-b57b-4ac9-8367-6dd8e26d3533

import Mathlib
import Definitions.hex_3a.hex_2e.Def_HarrowNielsenRobust_Robustness
import Definitions.hex_9c.hex_be.Def_HarrowNielsenRobust_Gates


open Matrix ComplexOrder Kronecker
open scoped ENNReal NNReal

namespace HarrowNielsenRobust

lemma kron_reindex_comm {a b : Type*} (K : Matrix a a ℂ) (L : Matrix b b ℂ) :
    (L ⊗ₖ K) = Matrix.reindex (Equiv.prodComm a b) (Equiv.prodComm a b) (K ⊗ₖ L) := by
  ext p q
  simp [Matrix.kroneckerMap_apply, mul_comm]

lemma isSeparableOp_swapConj {a b : Type*} [Fintype a] [Fintype b]
    (F : MatrixMap (a × b) (a × b) ℂ) (h : IsSeparableOp F) : IsSeparableOp (swapConj F) := by
  obtain ⟨N, K, L, hKL⟩ := h
  refine ⟨N, L, K, fun X => ?_⟩
  simp only [swapConj, LinearMap.coe_mk, AddHom.coe_mk, hKL]
  have hs : ∀ M : Fin N → Matrix (a × b) (a × b) ℂ,
      (∑ j, M j).submatrix (Equiv.prodComm a b).symm (Equiv.prodComm a b).symm =
        ∑ j, (M j).submatrix (Equiv.prodComm a b).symm (Equiv.prodComm a b).symm := fun M => by
    ext p q; simp [Matrix.sum_apply]
  rw [Matrix.reindex_apply, hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm a b).symm,
    ← Matrix.submatrix_mul_equiv _ _ _ (Equiv.prodComm a b).symm, kron_reindex_comm (K j) (L j)]
  simp [Matrix.reindex_apply, Matrix.conjTranspose_submatrix, Matrix.submatrix_submatrix,
    Function.comp_def]
  rfl

lemma swapConj_swapConj {a b : Type*} (F : MatrixMap (a × b) (a × b) ℂ) :
    swapConj (swapConj F) = F := by
  ext X : 1
  simp only [swapConj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_submatrix]
  ext p q
  simp

lemma swapConj_add_smul_depol {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (E : MatrixMap (a × b) (a × b) ℂ) (c : ℂ) :
    swapConj (E + c • depol (a × b)) = swapConj E + c • depol (b × a) := by
  ext X : 1
  simp only [swapConj, depol, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
    LinearMap.smul_apply, Matrix.reindex_apply]
  have htr : (X.submatrix (Equiv.prodComm b a).symm (Equiv.prodComm b a).symm).trace = X.trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact Equiv.sum_comp (Equiv.prodComm b a).symm (fun i => X i i)
  rw [htr]
  ext i j
  simp [Matrix.one_apply, Fintype.card_prod, mul_comm]

end HarrowNielsenRobust

open HarrowNielsenRobust in
theorem solution {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Nonempty a] [Nonempty b] (E : MatrixMap (a × b) (a × b) ℂ) (hE : IsChannel E) :
    HarrowNielsenRobust.randomRob E = HarrowNielsenRobust.randomRob (HarrowNielsenRobust.swapConj E) := by
  unfold randomRob relRob
  refine iInf_congr fun t => iInf_congr_Prop ?_ fun _ => rfl
  constructor
  · intro h
    rw [← swapConj_add_smul_depol]
    exact isSeparableOp_swapConj _ h
  · intro h
    rw [← swapConj_add_smul_depol] at h
    simpa [swapConj_swapConj] using isSeparableOp_swapConj _ h
