-- Prove2me | solution 1 for HKOT23.FiniteSampler.flattened_batch_matrix
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-12T17:26:05.613478+00:00
-- url     : https://prove2.me/submissions/765591a3-5e72-4b51-86a7-9ff228d7192e

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Theorems.hex_5c.hex_a1.Thm_HKOT23_FiniteSampler_product_register_matrix

set_option autoImplicit false
set_option linter.all false

open Matrix QAlgorithms QuantumLTF.Membership HKOT23 HKOT23.FiniteSampler

open Classical in
theorem solution (m b : ℕ) :
    ∃ (E : (Fin m → Qubits b) ≃ Qubits (m*b))
      (T : (Fin m → Matrix (Qubits b) (Qubits b) ℂ) →*
         Matrix (Qubits (m*b)) (Qubits (m*b)) ℂ)
      (reg : Fin m → Fin b ↪ Fin (m*b)),
      (∀ z, E z = PureTomography.flatSamples z) ∧
      (∀ j i, reg j i = finProdFinEquiv (j,i)) ∧
      (∀ M y x, T M (E y) (E x) = ∏ j, M j (y j) (x j)) ∧
      ∀ j (M : Matrix (Qubits b) (Qubits b) ℂ),
        T (fun k => if k=j then M else 1) = embedOp M (reg j) := by
  classical
  let E : (Fin m → Qubits b) ≃ Qubits (m*b) :=
    { toFun := PureTomography.flatSamples
      invFun := fun r j i => r (finProdFinEquiv (j,i))
      left_inv := by
        intro z
        funext j i
        simp [PureTomography.flatSamples]
      right_inv := by
        intro r
        funext i
        exact congrArg r (finProdFinEquiv.apply_symm_apply i) }
  let reg (j : Fin m) : Fin b ↪ Fin (m*b) :=
    ⟨fun i => finProdFinEquiv (j,i),fun _ _ H => congrArg Prod.snd (finProdFinEquiv.injective H)⟩
  obtain ⟨f,hf⟩ := product_register_matrix (fun _ : Fin m => Qubits b)
  let T := (Matrix.reindexRingEquiv ℂ E).toMonoidHom.comp f
  have Evals (M : Fin m → Matrix (Qubits b) (Qubits b) ℂ) (x y : Fin m → Qubits b) :
      T M (E x) (E y) = ∏ j, M j (x j) (y j) := by
    change (f M) (E.symm (E x)) (E.symm (E y)) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply,hf]
  refine ⟨E,T,reg,fun _ => rfl,fun _ _ => rfl,Evals,?_⟩
  intro j M
  ext p q
  obtain ⟨x,rfl⟩ := E.surjective p
  obtain ⟨y,rfl⟩ := E.surjective q
  have hRead (z : Fin m → Qubits b) (k : Fin m) (i : Fin b) :
      E z (reg k i) = z k i := by
    change z (finProdFinEquiv.symm (finProdFinEquiv (k,i))).1
      (finProdFinEquiv.symm (finProdFinEquiv (k,i))).2 = _
    rw [Equiv.symm_apply_apply]
  have hComp (z : Fin m → Qubits b) : E z ∘ reg j = z j :=
    funext (hRead z j)
  have heq : (∀ i, i ∉ Set.range (reg j) → E x i=E y i) ↔
      ∀ k, k ≠ j → x k=y k := by
    constructor
    · intro H k hk
      funext i
      have hin : reg k i ∉ Set.range (reg j) := by
        rintro ⟨l,Hl⟩
        exact hk (congrArg Prod.fst (finProdFinEquiv.injective Hl)).symm
      simpa only [hRead] using H _ hin
    · intro H i hi
      obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective i
      have hk : k ≠ j := by rintro rfl; exact hi ⟨l,rfl⟩
      exact (hRead x k l).trans ((congrFun (H k hk) l).trans (hRead y k l).symm)
  rw [Evals]
  change (∏ k, (if k=j then M else 1) (x k) (y k)) =
    if ∀ i, i ∉ Set.range (reg j) → E x i=E y i then M (E x ∘ reg j) (E y ∘ reg j) else 0
  rw [hComp,hComp]
  by_cases H : ∀ i, i ∉ Set.range (reg j) → E x i=E y i
  · rw [if_pos H,Finset.prod_eq_single j]
    · rw [if_pos rfl]
    · intro k _ hk
      rw [if_neg hk,Matrix.one_apply,if_pos (heq.mp H k hk)]
    · simp
  · rw [if_neg H]
    have H' := mt heq.mpr H
    push_neg at H'
    obtain ⟨k,hk,hne⟩ := H'
    apply Finset.prod_eq_zero (Finset.mem_univ k)
    rw [if_neg hk,Matrix.one_apply,if_neg hne]
