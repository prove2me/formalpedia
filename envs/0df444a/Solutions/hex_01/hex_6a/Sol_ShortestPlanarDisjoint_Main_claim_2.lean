-- Prove2me | solution 1 for ShortestPlanarDisjoint.Main.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-11-28T02:56:48.951357+00:00
-- url     : https://prove2.me/submissions/f27785a8-cd0b-47c2-80c8-43fa08ead1ee

import Definitions.hex_85.hex_4b.Def_ShortestPlanarDisjoint_Main_PortContributions

set_option autoImplicit false
open ShortestPlanarDisjoint.Main

lemma br_eq {R : Type*} [CommRing R] (M : Mat2 R) (p q : Fin 2) :
    bracket (portVector (otherPort p)) (M.mulVec (portVector q)) = M p q := by
  fin_cases p <;> fin_cases q <;>
    simp [bracket, portVector, otherPort, switchMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

lemma prod_apply_chain {R : Type*} [CommRing R] : ∀ (n : ℕ) (ts : Fin (n+1) → Mat2 R) (x y : Fin 2),
    (List.ofFn ts).prod x y = ∑ a : Fin n → Fin 2,
      ∏ e : Fin (n+1), ts e ((Fin.cons x a : Fin (n+1) → Fin 2) e) ((Fin.snoc a y : Fin (n+1) → Fin 2) e)
  | 0, ts, x, y => by
      simp [List.ofFn_succ, Fin.snoc]
  | n+1, ts, x, y => by
      rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
      rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [prod_apply_chain n (fun i => ts i.succ) k y, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a' _ => ?_
      change _ = ∏ e, ts e (Fin.cons (α := fun _ => Fin 2) x (Fin.cons k a' : Fin (n+1) → Fin 2) e)
        (Fin.snoc (α := fun _ => Fin 2) (Fin.cons k a' : Fin (n+1) → Fin 2) y e)
      rw [← Fin.cons_snoc_eq_snoc_cons]
      conv_rhs => rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

theorem solution {R : Type*} [CommRing R] [CharP R 2] {h : ℕ}
    (hh : 3 ≤ h) (ts : Fin h → Mat2 R) :
    cyclePortSum (by omega : 0 < h) ts =
      Matrix.trace (transport (List.ofFn ts)) := by
  obtain ⟨n, rfl⟩ : ∃ n, h = n + 1 := ⟨h - 1, by omega⟩
  unfold cyclePortSum cyclePortWeight transport
  simp only [br_eq]
  rw [Matrix.trace]
  simp only [Matrix.diag, prod_apply_chain]
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Fin.consEquiv_apply]
  congr 1
  induction e using Fin.lastCases with
  | last => simp [Fin.snoc_last]
  | cast i =>
    rw [Fin.snoc_castSucc]
    have : (⟨((Fin.castSucc i : Fin (n+1)).val + 1) % (n+1), Nat.mod_lt _ (by omega)⟩ : Fin (n+1)) = i.succ := by
      ext; simp [Nat.mod_eq_of_lt (by omega : i.val + 1 < n + 1)]
    rw [this, Fin.cons_succ]
