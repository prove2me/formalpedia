-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_selection_action
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:46:33.125579+00:00
-- url     : https://prove2.me/submissions/da2b214b-b553-4ea2-b2a5-8a9a1b468b0d

import Mathlib
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

open QAlgorithms QuantumLTF.Membership Matrix
set_option autoImplicit false
private def splitPad (N a : ℕ) : Qubits (N+a) ≃ Qubits N × Qubits a where
  toFun z := (z ∘ Fin.castAddEmb a, fun j => z (Fin.natAdd N j))
  invFun u := Fin.append u.1 u.2
  left_inv z := by
    funext j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · exact Fin.append_left _ _ _
    · exact Fin.append_right _ _ _
  right_inv u := by
    apply Prod.ext
    · funext j
      exact Fin.append_left _ _ _
    · funext j
      exact Fin.append_right _ _ _

private def flattenSamples (m b : ℕ) : (Fin m → Qubits b) ≃ Qubits (m*b) where
  toFun := HKOT23.PureTomography.flatSamples
  invFun x j i := x (finProdFinEquiv (j,i))
  left_inv x := by
    funext j i
    simp [HKOT23.PureTomography.flatSamples]
  right_inv x := by
    funext j
    change x (finProdFinEquiv (finProdFinEquiv.symm j)) = x j
    rw [Equiv.apply_symm_apply]

private def selectionInputs {b m : ℕ} (P : HKOT23.PureTomography b m) :
    (Qubits P.seedBits × (Fin m → Qubits b) × Qubits P.selectionAncillas) ≃
      Qubits (P.seedBits+m*b+P.selectionAncillas) :=
  ((Equiv.prodAssoc _ _ _).symm.trans
    (((Equiv.refl _).prodCongr (flattenSamples m b)).prodCongr (Equiv.refl _))).trans
      (((splitPad P.seedBits (m*b)).symm.prodCongr (Equiv.refl _)).trans
        (splitPad (P.seedBits+m*b) P.selectionAncillas).symm)

open Classical in
theorem solution
    {b m : ℕ} (P : HKOT23.PureTomography b m) (hP : P.HasSelectionSemantics)
    (u : EuclideanSpace ℂ (Qubits b)) (c : ℂ)
    (r : Qubits P.seedBits) (y : Fin m → Qubits b) (a : Qubits P.selectionAncillas) :
    let ψ : EuclideanSpace ℂ (Qubits (P.seedBits+m*b+P.selectionAncillas)) :=
      WithLp.toLp 2 fun z =>
        if ∀ i : Fin P.selectionAncillas, z (Fin.natAdd (P.seedBits+m*b) i) = false then
          c * ∏ j : Fin m, u (fun i : Fin b =>
            z ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas))
        else 0
    act P.selection.unitary ψ
      (Fin.append (Fin.append r (HKOT23.PureTomography.flatSamples y)) a) =
      if a = (fun _ => false) then c * ∏ j, act (P.basisCircuit r j).unitary u (y j) else 0 := by
  classical
  intro ψ
  let input (r' : Qubits P.seedBits) (x : Fin m → Qubits b) (a' : Qubits P.selectionAncillas) :=
    Fin.append (Fin.append r' (HKOT23.PureTomography.flatSamples x)) a'
  let a0 : Qubits P.selectionAncillas := fun _ => false
  let A := P.selection.unitary
  have hψ (r' : Qubits P.seedBits) (x : Fin m → Qubits b) (a' : Qubits P.selectionAncillas) :
      ψ (input r' x a') = if a' = a0 then c * ∏ j, u (x j) else 0 := by
    change (if ∀ i : Fin P.selectionAncillas, input r' x a' (Fin.natAdd (P.seedBits+m*b) i) = false then
        c * ∏ j : Fin m, u (fun i : Fin b =>
          input r' x a' ((Fin.natAdd P.seedBits (finProdFinEquiv (j,i))).castAdd P.selectionAncillas))
      else 0) = _
    have hz : (∀ i : Fin P.selectionAncillas, a' i = false) ↔ a' = a0 :=
      ⟨fun h => funext h, fun h i => congrFun h i⟩
    simp only [input, Fin.append_right, Fin.append_left, HKOT23.PureTomography.flatSamples,
      Equiv.symm_apply_apply, hz]
  change (∑ z, A (input r y a) z * ψ z) = _
  rw [← Equiv.sum_comp (selectionInputs P) (fun z => A (input r y a) z * ψ z)]
  simp only [Fintype.sum_prod_type]
  change (∑ r', ∑ x, ∑ a', A (input r y a) (input r' x a') * ψ (input r' x a')) = _
  simp_rw [hψ, mul_ite, mul_zero, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  have hA (r' : Qubits P.seedBits) (x : Fin m → Qubits b) :
      A (input r y a) (input r' x a0) =
        if r = r' ∧ a = a0 then ∏ j, (P.basisCircuit r' j).unitary (y j) (x j) else 0 :=
    hP r' r x y a
  simp_rw [hA]
  by_cases ha : a = a0
  · rw [if_pos ha]
    simp only [ha, and_true]
    have hterm (r' : Qubits P.seedBits) :
        (∑ x : Fin m → Qubits b,
          (if r = r' then ∏ j, (P.basisCircuit r' j).unitary (y j) (x j) else 0) *
            (c * ∏ j, u (x j))) =
        if r = r' then
          ∑ x : Fin m → Qubits b, (∏ j, (P.basisCircuit r j).unitary (y j) (x j)) *
            (c * ∏ j, u (x j))
        else 0 := by
      by_cases hr : r = r'
      · subst r'
        simp
      · simp [hr]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    have hprod :
        (∑ x : Fin m → Qubits b, (∏ j, (P.basisCircuit r j).unitary (y j) (x j)) *
          (c * ∏ j, u (x j))) =
          c * ∑ x : Fin m → Qubits b, ∏ j, (P.basisCircuit r j).unitary (y j) (x j) * u (x j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.prod_mul_distrib]
      ring
    rw [hprod]
    exact congrArg (fun s : ℂ => c * s)
      (Fintype.prod_sum (fun (j : Fin m) (x : Qubits b) =>
        (P.basisCircuit r j).unitary (y j) x * u x)).symm
  · rw [if_neg ha]
    simp only [ha, and_false, if_false, zero_mul, Finset.sum_const_zero]
