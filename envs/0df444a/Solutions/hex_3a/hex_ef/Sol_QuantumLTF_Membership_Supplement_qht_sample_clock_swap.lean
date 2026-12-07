-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_sample_clock_swap
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T21:34:58.825256+00:00
-- url     : https://prove2.me/submissions/03d11a2c-20c3-433c-9c79-594596e777aa

import Mathlib
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Theorems.hex_77.hex_80.Thm_section5_embedded_wire_permutation

open QAlgorithms QuantumLTF.Membership Thm49Primitives
set_option autoImplicit false
set_option maxHeartbeats 850000

private def clockSwapWire (q a : ℕ) : Fin (q+q) ↪ Fin (q+(q+a)) :=
  (Fin.castAddEmb a).trans ((finCongr (Nat.add_assoc q q a)).toEmbedding)

private theorem basis_swap (q a : ℕ) (x u : Qubits q) (w : Qubits a) :
    (Fin.append x (Fin.append u w)) ∘
        Equiv.Perm.viaEmbedding (finAddFlip : Equiv.Perm (Fin (q+q))) (clockSwapWire q a) =
      Fin.append u (Fin.append x w) := by
  let e := clockSwapWire q a
  let σ : Equiv.Perm (Fin (q+q)) := finAddFlip
  have h₁ (i : Fin q) : e (Fin.castAdd q i) = Fin.castAdd (q+a) i := Fin.ext rfl
  have h₂ (i : Fin q) : e (Fin.natAdd q i) = Fin.natAdd q (Fin.castAdd a i) := Fin.ext rfl
  have hout (i : Fin a) : Fin.natAdd q (Fin.natAdd q i) ∉ Set.range e := by
    rintro ⟨j,hj⟩
    have H := congrArg Fin.val hj
    change j.val = q + (q + i.val) at H
    omega
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · change Fin.append x (Fin.append u w) ((σ.viaEmbedding e) (Fin.castAdd (q+a) i)) =
      Fin.append u (Fin.append x w) (Fin.castAdd (q+a) i)
    rw [← h₁,Equiv.Perm.viaEmbedding_apply]
    change Fin.append x (Fin.append u w) (e (finAddFlip (Fin.castAdd q i))) = _
    rw [finAddFlip_apply_castAdd,h₂,Fin.append_right,Fin.append_left,h₁,Fin.append_left]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · change Fin.append x (Fin.append u w) ((σ.viaEmbedding e) (Fin.natAdd q (Fin.castAdd a j))) =
        Fin.append u (Fin.append x w) (Fin.natAdd q (Fin.castAdd a j))
      rw [← h₂,Equiv.Perm.viaEmbedding_apply]
      change Fin.append x (Fin.append u w) (e (finAddFlip (Fin.natAdd q j))) = _
      rw [finAddFlip_apply_natAdd,h₁,Fin.append_left,h₂,Fin.append_right,Fin.append_left]
    · change Fin.append x (Fin.append u w) ((σ.viaEmbedding e) (Fin.natAdd q (Fin.natAdd q j))) =
        Fin.append u (Fin.append x w) (Fin.natAdd q (Fin.natAdd q j))
      rw [Equiv.Perm.viaEmbedding_apply_of_notMem _ _ _ (hout j)]
      simp only [Fin.append_right]

theorem solution (q a : ℕ) :
    ∃ C : Circuit gates12 (q+(q+a)), C.size ≤ 2*q ∧
      ∀ (x u : Qubits q) (w : Qubits a),
        act C.unitary (ket (Fin.append x (Fin.append u w))) =
          ket (Fin.append u (Fin.append x w)) := by
  obtain ⟨C,hC,hU⟩ := section5_embedded_wire_permutation (clockSwapWire q a)
    (finAddFlip : Equiv.Perm (Fin (q+q)))
  refine ⟨C,by simpa [two_mul] using hC,?_⟩
  intro x u w
  rw [hU,basis_swap]
