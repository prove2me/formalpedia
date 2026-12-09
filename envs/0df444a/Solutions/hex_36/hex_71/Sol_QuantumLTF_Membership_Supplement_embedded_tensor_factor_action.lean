-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.embedded_tensor_factor_action
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T11:32:34.869629+00:00
-- url     : https://prove2.me/submissions/da137251-d869-4a0b-8ced-3a1d78a0a081

import Theorems.hex_21.hex_9f.Thm_QuantumLTF_Membership_Supplement_tomography_selection_action
import Theorems.hex_48.hex_50.Thm_QuantumLTF_Membership_Supplement_circuit_place_on_wires
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Mathlib
import Definitions.hex_70.hex_63.Def_QuantumLTF_Membership_Supplement_thm410_router_blocks
import Definitions.hex_73.hex_74.Def_QuantumLTF_Example_qex

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Example Thm410Router

private noncomputable def fill {n m : ℕ} (e : Fin n ↪ Fin m) (y : Qubits m) :
    Qubits n ↪ Qubits m :=
  ⟨updateOn e y,fun x z h => by
    funext j
    simpa [updateOn_apply_emb] using congrFun h (e j)⟩

private theorem fill_range {n m : ℕ} (e : Fin n ↪ Fin m) (y z : Qubits m) :
    z ∈ Set.range (fill e y) ↔ ∀ i ∉ Set.range e, y i = z i := by
  constructor
  · rintro ⟨x,rfl⟩ i hi
    exact (updateOn_apply_not_mem _ _ _ hi).symm
  · intro h
    refine ⟨z ∘ e, ?_⟩
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact updateOn_apply_emb e y (z ∘ e) j
    · exact (updateOn_apply_not_mem _ _ _ hi).trans (h i hi)

private theorem fiber {n m : ℕ} (e : Fin n ↪ Fin m) (U : Matrix (Qubits n) (Qubits n) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits m)) (y : Qubits m) :
    act (embedOp U e) ψ y = ∑ x : Qubits n, U (y ∘ e) x * ψ (updateOn e y x) := by
  classical
  change (∑ z, embedOp U e y z * ψ z) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map (fill e y)))]
  · rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro x _
    have H := (fill_range e y (fill e y x)).mp (Set.mem_range_self x)
    change ∀ i ∉ Set.range e, y i = updateOn e y x i at H
    change embedOp U e y (updateOn e y x) * ψ (updateOn e y x) = _
    rw [embedOp,Matrix.of_apply,if_pos H,updateOn_comp]
  · intro z _ h
    have H : z ∉ Set.range (fill e y) := by simpa using h
    rw [embedOp,Matrix.of_apply,if_neg (mt (fill_range e y z).mpr H),zero_mul]


theorem solution {a b m : ℕ} (e : Fin a ↪ Fin m) (d : Fin b ↪ Fin m)
    (disj : ∀ i, d i ∉ Set.range e)
    (U : Matrix (Qubits a) (Qubits a) ℂ)
    (ψ : EuclideanSpace ℂ (Qubits a)) (α : Qubits b → ℂ) :
    let clean (y : Qubits m) := ∀ i, i ∉ Set.range e → i ∉ Set.range d → y i = false
    let input : EuclideanSpace ℂ (Qubits m) := WithLp.toLp 2 fun y =>
      if clean y then ψ (y ∘ e)*α (y ∘ d) else 0
    ∀ y, act (embedOp U e) input y =
      if clean y then act U ψ (y ∘ e)*α (y ∘ d) else 0 := by
  classical
  intro clean input y
  rw [fiber]
  have idle (x : Qubits a) : updateOn e y x ∘ d = y ∘ d :=
    funext (fun i => updateOn_apply_not_mem _ _ _ (disj i))
  have clean_iff (x : Qubits a) : clean (updateOn e y x) ↔ clean y := by
    constructor <;> intro H i hi hd
    · exact (updateOn_apply_not_mem _ _ _ hi).symm.trans (H i hi hd)
    · exact (updateOn_apply_not_mem _ _ _ hi).trans (H i hi hd)
  have read (x : Qubits a) : input (updateOn e y x) =
      if clean y then ψ x * α (y ∘ d) else 0 := by
    change (if clean (updateOn e y x) then ψ (updateOn e y x ∘ e)*α (updateOn e y x ∘ d) else 0) = _
    by_cases h : clean y <;> simp only [clean_iff,updateOn_comp,idle,h,if_true,if_false]
  simp_rw [read]
  by_cases h : clean y
  · simp only [if_pos h,← mul_assoc,← Finset.sum_mul]
    rfl
  · simp [h]
