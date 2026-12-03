-- Prove2me | solution 1 for RevisitXor.reduction_k_two
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:30:27.372767+00:00
-- url     : https://prove2.me/submissions/f43d76b4-25b4-46d5-af59-72555ee338b8

import Mathlib
import Definitions.hex_72.hex_c6.Def_RevisitXor_corr
import Definitions.hex_d6.hex_53.Def_RevisitXor_xorPow

open RevisitXor

lemma revisitXor_rk2_sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

lemma revisitXor_rk2_sgn_sum {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    sgn (∑ i ∈ s, g i) = ∏ i ∈ s, sgn (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, revisitXor_rk2_sgn_add, ih]

theorem solution {n : ℕ} (f : Cube n → ZMod 2)
    (q : MvPolynomial (Fin 2 × Fin n) (ZMod 2)) (hq : q.totalDegree ≤ 2) (j : ℕ) :
    ∃ p : MvPolynomial (Fin (2 * j) × Fin n) (ZMod 2), p.totalDegree ≤ 2 ∧
      corr (xorPow f (2 * j)) (fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2) p) =
        corr (xorPow f 2) (fun x => MvPolynomial.eval (fun ji => x ji.1 ji.2) q) ^ j := by
  set e : Fin 2 × Fin j ≃ Fin (2 * j) := finProdFinEquiv
  set ren : Fin j → Fin 2 × Fin n → Fin (2 * j) × Fin n := fun l bi => (e (bi.1, l), bi.2)
  refine ⟨∑ l : Fin j, MvPolynomial.rename (ren l) q, ?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    exact Finset.sup_le fun l _ => (MvPolynomial.totalDegree_rename_le _ _).trans hq
  set G : (Fin 2 → Cube n) → ZMod 2 := fun y =>
    xorPow f 2 y + MvPolynomial.eval (fun ji => y ji.1 ji.2) q
  -- block view of an input
  set E : (Fin (2 * j) → Cube n) ≃ (Fin j → Fin 2 → Cube n) :=
    (Equiv.arrowCongr e.symm (Equiv.refl _)).trans
      ((Equiv.arrowCongr (Equiv.prodComm _ _) (Equiv.refl _)).trans (Equiv.curry _ _ _))
  have hE : ∀ x l b, E x l b = x (e (b, l)) := by
    intro x l b; simp [E, Equiv.arrowCongr, Equiv.curry]
  have key : ∀ x : Fin (2 * j) → Cube n,
      xorPow f (2 * j) x + MvPolynomial.eval (fun ji => x ji.1 ji.2)
        (∑ l : Fin j, MvPolynomial.rename (ren l) q) = ∑ l, G (E x l) := by
    intro x
    simp only [G, xorPow, map_sum, MvPolynomial.eval_rename, hE, Finset.sum_add_distrib]
    congr 1
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  unfold corr
  simp only [key, revisitXor_rk2_sgn_sum]
  rw [← E.symm.sum_comp]
  simp only [Equiv.apply_symm_apply]
  rw [← Fintype.prod_sum (fun (_ : Fin j) y => sgn (G y)), Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, mul_pow, inv_pow]
  congr 2
  simp [← pow_mul]
  ring
