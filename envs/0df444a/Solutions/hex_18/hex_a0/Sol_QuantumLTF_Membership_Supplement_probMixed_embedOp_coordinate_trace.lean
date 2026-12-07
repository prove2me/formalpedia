-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.probMixed_embedOp_coordinate_trace
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T12:11:00.889716+00:00
-- url     : https://prove2.me/submissions/0618b03e-8388-4c7b-acae-3c83acf4e848

import Mathlib
import Definitions.hex_dc.hex_78.Def_QAlgorithms_Defs_Circuit
import Definitions.hex_2a.hex_4c.Def_QuantumLTF_Membership_Supplement_probMixed
import Theorems.hex_74.hex_b2.Thm_QuantumLTF_Membership_Supplement_probMixed_ignore_spectator

set_option autoImplicit false
set_option maxHeartbeats 2200000
open QAlgorithms QuantumLTF.Membership.Supplement
open Classical
private noncomputable def splitWires {k n : ℕ} (w : Fin k ↪ Fin n) :
    Qubits n ≃ (({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k) where
  toFun x := (fun i => x i.1, x ∘ w)
  invFun p j := if h : j ∈ Set.range w then p.2 ((Equiv.ofInjective w w.injective).symm ⟨j,h⟩)
    else p.1 ⟨j,h⟩
  left_inv x := by
    funext j
    by_cases h : j ∈ Set.range w
    · simp only [dif_pos h, Function.comp_apply]
      exact congrArg x (congrArg Subtype.val ((Equiv.ofInjective w w.injective).apply_symm_apply ⟨j,h⟩))
    · simp [h]
  right_inv p := by
    apply Prod.ext
    · funext j
      exact dif_neg j.property
    · funext i
      change (if h : w i ∈ Set.range w then p.2 ((Equiv.ofInjective w w.injective).symm ⟨w i,h⟩)
        else p.1 ⟨w i,h⟩) = p.2 i
      rw [dif_pos ⟨i,rfl⟩]
      exact congrArg p.2 ((Equiv.ofInjective w w.injective).symm_apply_apply i)

private theorem eq_embed_block {k n : ℕ} (w : Fin k ↪ Fin n)
    (M : Matrix (Qubits k) (Qubits k) ℂ) (i j : Qubits n) :
    embedOp M w i j =
      if (splitWires w i).1 = (splitWires w j).1 then M (i ∘ w) (j ∘ w) else 0 := by
  have he : (splitWires w i).1 = (splitWires w j).1 ↔
      ∀ a : Fin n, a ∉ Set.range w → i a = j a := by
    constructor
    · intro h a ha
      exact congrFun h ⟨a,ha⟩
    · intro h
      funext a
      exact h a.1 a.2
  simp [embedOp, he]

private def pullMatrix {α β : Type} (e : β ≃ α) (M : Matrix α α ℂ) : Matrix β β ℂ :=
  fun i j => M (e i) (e j)

private theorem pull_mul {α β : Type} [Fintype α] [Fintype β]
    (e : β ≃ α) (A B : Matrix α α ℂ) :
    pullMatrix e (A * B) = pullMatrix e A * pullMatrix e B := by
  funext i j
  change (A * B) (e i) (e j) = (pullMatrix e A * pullMatrix e B) i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  exact (Equiv.sum_comp e (fun t => A (e i) t * B t (e j))).symm

private theorem pull_conjTranspose {α β : Type}
    (e : β ≃ α) (M : Matrix α α ℂ) :
    pullMatrix e M.conjTranspose = (pullMatrix e M).conjTranspose := rfl

private theorem probMixed_reindex {α β : Type} [Fintype α] [Fintype β]
    (e : β ≃ α) (V ρ : Matrix α α ℂ) (E : α → Prop) (F : β → Prop)
    (hE : ∀ z, E (e z) ↔ F z) :
    probMixed V ρ E =
      probMixed (pullMatrix e V) (pullMatrix e ρ) F := by
  classical
  have hd : pullMatrix e (V * ρ * V.conjTranspose) =
      pullMatrix e V * pullMatrix e ρ * (pullMatrix e V).conjTranspose := by
    rw [pull_mul, pull_mul, pull_conjTranspose]
  let g (z : α) := if E z then ((V * ρ * V.conjTranspose) z z).re else 0
  unfold probMixed
  simp only [Finset.sum_filter]
  change ∑ z : α, g z = _
  rw [← Equiv.sum_comp e g]
  apply Finset.sum_congr rfl
  intro z _
  have hx := congrFun (congrFun hd z) z
  change (V * ρ * V.conjTranspose) (e z) (e z) =
    (pullMatrix e V * pullMatrix e ρ * (pullMatrix e V).conjTranspose) z z at hx
  simp only [g, hx, hE]

private theorem probMixed_placed {ι α β : Type} [Fintype ι] [Fintype α] [Fintype β]
    (e : β × α ≃ ι) (V : Matrix α α ℂ) (M ρ : Matrix ι ι ℂ)
    (E : ι → Prop) (F : α → Prop)
    (hM : ∀ i j, M (e i) (e j) = if i.1 = j.1 then V i.2 j.2 else 0)
    (hE : ∀ z, E (e z) ↔ F z.2) :
    probMixed M ρ E = probMixed V (fun i j => ∑ b : β, ρ (e (b,i)) (e (b,j))) F := by
  classical
  let block : Matrix (β × α) (β × α) ℂ :=
    fun i j => if i.1 = j.1 then V i.2 j.2 else 0
  have hblock : pullMatrix e M = block := by
    funext i j
    exact hM i j
  calc
    _ = probMixed (pullMatrix e M) (pullMatrix e ρ) (fun z => F z.2) :=
      probMixed_reindex e M ρ E _ hE
    _ = probMixed block (pullMatrix e ρ) (fun z => F z.2) := by rw [hblock]
    _ = _ := probMixed_ignore_spectator V (pullMatrix e ρ) F

open Classical in
theorem solution
    {k n : ℕ} (w : Fin k ↪ Fin n)
    (V : Matrix (Qubits k) (Qubits k) ℂ)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (E : Qubits k → Prop) :
    ∃ e : Qubits n ≃ (({i : Fin n // i ∉ Set.range w} → Bool) × Qubits k),
      (∀ z, (e z).2 = z ∘ w) ∧
      (∀ z i, (e z).1 i = z i.1) ∧
      probMixed (embedOp V w) ρ (fun z => E (z ∘ w)) =
        probMixed V (fun i j => ∑ b : {i : Fin n // i ∉ Set.range w} → Bool,
          ρ (e.symm (b,i)) (e.symm (b,j))) E := by
  let e := splitWires w
  refine ⟨e, fun _ => rfl, fun _ _ => rfl, ?_⟩
  apply probMixed_placed e.symm V (embedOp V w) ρ (fun z => E (z ∘ w)) E
  · intro i j
    have H := eq_embed_block w V (e.symm i) (e.symm j)
    change embedOp V w (e.symm i) (e.symm j) =
      (if (e (e.symm i)).1 = (e (e.symm j)).1
        then V (e (e.symm i)).2 (e (e.symm j)).2 else 0) at H
    by_cases hij : i.1 = j.1
    · simpa only [Equiv.apply_symm_apply, if_pos hij] using H
    · simpa only [Equiv.apply_symm_apply, if_neg hij] using H
  · intro z
    have he := congrArg Prod.snd (e.apply_symm_apply z)
    change e.symm z ∘ w = z.2 at he
    rw [he]
