-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_controlled_projector_phase
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T11:40:43.810601+00:00
-- url     : https://prove2.me/submissions/75663f17-c4a1-40bd-bbee-b0e89ce86c40

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_4f.hex_db.Def_Section5Verified_Section5QuadraticPhase

open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private noncomputable def signedAngle (b : Bool) (x : ℝ) : ℝ := if b then -x else x

private theorem phase_add (s t : ℝ) : section5_phase s * section5_phase t = section5_phase (s+t) := by
  unfold section5_phase
  rw [← Complex.exp_add]
  push_cast
  ring

private theorem clean_eq_diagonal (L : ℕ) (pat : Qubits L) (a : Bool → ℂ)
    (ha : Matrix.diagonal a ∈ Matrix.unitaryGroup Bool ℂ)
    (y z : Qubits (L+1+L)) (hz : ∀ j : Fin L, z (Fin.natAdd (L+1) j) = false) :
    (multiEqCtrl1 L pat (Matrix.diagonal a) ha).unitary y z =
      if y = z then if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then a (z ((Fin.last L).castAdd L)) else 1
      else 0 := by
  classical
  rw [multiEqCtrl1_implements L pat (Matrix.diagonal a) ha y z hz]
  by_cases he : y = z
  · subst y
    simp [hz,eqCtrlMat,Matrix.diagonal_apply_eq]
    rfl
  · rw [if_neg he]
    by_cases hy : ∀ j : Fin L, y (Fin.natAdd (L+1) j) = false
    · rw [if_pos hy]
      have hbad : (∀ i : Fin L, y ((i.castAdd 1).castAdd L) = z ((i.castAdd 1).castAdd L)) →
          y ((Fin.last L).castAdd L) ≠ z ((Fin.last L).castAdd L) := by
        intro H ht
        apply he
        funext i
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · exact Fin.lastCases ht H j
        · exact (hy j).trans (hz j).symm
      unfold eqCtrlMat
      rw [Matrix.of_apply]
      split_ifs with h₁ h₂ h₃
      · exact Matrix.diagonal_apply_ne _ (hbad h₁)
      · exact False.elim (hbad h₁ h₃)
      · rfl
      · rfl
    · rw [if_neg hy]

private theorem lift_single_diagonal {n : ℕ} (a : Bool→ℂ)
    (ha : Matrix.diagonal a ∈ Matrix.unitaryGroup Bool ℂ) (i : Fin n) (y z : Qubits n) :
    (gate1 (Matrix.diagonal a) ha i).unitary y z = if y = z then a (z i) else 0 := by
  classical
  rw [gate1,LayeredCircuit.single_unitary,embedOp_gate1App_entry]
  by_cases he : y = z
  · subst y
    simp
  · rw [if_neg he]
    split_ifs with h
    · apply Matrix.diagonal_apply_ne
      intro hi
      apply he
      funext j
      by_cases hj : j = i
      · subst j
        exact hi
      · exact h j hj
    · rfl

theorem solution (L : ℕ) (pat : Qubits L) (φ : ℝ) :
    ∃ C : Circuit gates12 (L+1+L), C.size ≤ 12*(L+1)+1 ∧
      ∀ y z : Qubits (L+1+L), (∀ j : Fin L, z (Fin.natAdd (L+1) j) = false) →
        C.unitary y z = if y = z then
          section5_phase (if z ((Fin.last L).castAdd L) then
            (if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then -φ else φ)
          else (if ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j then φ else -φ))
        else 0 := by
  classical
  let a (b : Bool) := section5_phase (signedAngle b (2*φ))
  let b (b : Bool) := section5_phase (signedAngle b (-φ))
  let A := multiEqCtrl1 L pat (Matrix.diagonal a) (section5_diagonal_phase_unitary _)
  let B := gate1 (Matrix.diagonal b) (section5_diagonal_phase_unitary _) ((Fin.last L).castAdd L)
  refine ⟨(A.seq B).toCircuit,?_,?_⟩
  · change (A.seq B).size ≤ _
    rw [LayeredCircuit.seq_size]
    exact Nat.add_le_add (multiEqCtrl1_size _ _ _ _) (by simp [B])
  · intro y z hz
    change (A.seq B).unitary y z = _
    rw [LayeredCircuit.seq_unitary,Matrix.mul_apply,Finset.sum_eq_single y]
    · rw [lift_single_diagonal,if_pos rfl,clean_eq_diagonal L pat a (section5_diagonal_phase_unitary _) y z hz]
      by_cases he : y = z
      · subst y
        rw [if_pos rfl,if_pos rfl]
        by_cases H : ∀ j : Fin L, z ((j.castAdd 1).castAdd L) = pat j <;>
          cases ht : z ((Fin.last L).castAdd L) <;>
          simp [H,ht,a,b,signedAngle,phase_add] <;> ring_nf
      · simp [he]
    · intro w _ hw
      rw [lift_single_diagonal,if_neg hw.symm,zero_mul]
    · simp
