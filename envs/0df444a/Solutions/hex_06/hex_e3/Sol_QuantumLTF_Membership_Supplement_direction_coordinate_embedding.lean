-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.direction_coordinate_embedding
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T16:20:02.524647+00:00
-- url     : https://prove2.me/submissions/fa96de5b-d263-421e-8a28-a09cb7422bce

import Mathlib
import Definitions.hex_d4.hex_79.Def_QuantumLTF_Membership_Supplement_dirAmp

set_option autoImplicit false
set_option linter.all false

open QAlgorithms QuantumLTF.Membership.Supplement

theorem solution (n b : ℕ) (h : n ≤ 2^b) :
    ∃ iota : Fin n ↪ Qubits b, ∀ (w : EuclideanSpace ℝ (Fin n)) i,
      dirAmp b w (iota i) = (w i:ℂ) := by
  let iota := (Fin.castLEEmb h).trans (bitsEquivFin b).symm.toEmbedding
  have E (i : Fin n) : natToBits b i.val = iota i := by
    change (bitsEquivFin b).symm ⟨i.val%2^b,_⟩ = (bitsEquivFin b).symm (Fin.castLE h i)
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt (i.isLt.trans_le h))
  refine ⟨iota,?_⟩
  intro w i
  simp only [dirAmp,E,iota.injective.eq_iff]
  simp
