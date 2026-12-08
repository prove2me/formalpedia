-- Prove2me | solution 1 for VpVnpSeparationCore.xor_involution_and_single_bit_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:36:53.981574+00:00
-- url     : https://prove2.me/submissions/0f36dcdb-7ccf-450c-ab2b-2cbfa06acd49

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ
import Theorems.hex_a4.hex_f3.Thm_VpVnpSeparationCore_hamming_eq_zero_of_eq

open VpVnpSeparationCore

theorem solution {d : Nat} (x y : Fin d → Bool) (k : Fin d) :
    (∀ i, vecXor (vecXor x y) y i = x i) ∧
    (hamming x (flipBit x k) = 1) := by
  constructor
  · intro i
    unfold vecXor
    cases x i <;> cases y i <;> rfl
  · induction d with
    | zero => exact Fin.elim0 k
    | succ d ih =>
      unfold hamming
      by_cases hlast : k = Fin.last d
      · subst hlast
        have hpre : (fun i : Fin d => flipBit x (Fin.last d) i.castSucc) = (fun i : Fin d => x i.castSucc) := by
          funext i
          unfold flipBit
          have hne : i.castSucc ≠ Fin.last d := by
            intro h
            have hv := congrArg Fin.val h
            have hlt := i.isLt
            simp at hv
            omega
          simp [hne]
        rw [hpre, hamming_eq_zero_of_eq]
        unfold flipBit
        cases hx : x (Fin.last d) <;> simp
      · have hklt : k.val < d := by
          have := k.isLt
          have hne : k.val ≠ d := by intro hv; apply hlast; exact Fin.ext hv
          omega
        let k' : Fin d := ⟨k.val, hklt⟩
        have hpre : (fun i : Fin d => flipBit x k i.castSucc) = flipBit (fun i : Fin d => x i.castSucc) k' := by
          funext i
          unfold flipBit
          by_cases hik : i = k'
          · rw [hik]
            have heq : k'.castSucc = k := Fin.ext rfl
            simp [heq]
          · have hne : i.castSucc ≠ k := by
              intro h; apply hik; apply Fin.ext
              have hv := congrArg Fin.val h
              simpa [k'] using hv
            simp [hne, hik]
        have hlast_eq : flipBit x k (Fin.last d) = x (Fin.last d) := by
          unfold flipBit
          have hne : Fin.last d ≠ k := fun h => hlast h.symm
          simp [hne]
        rw [hpre, hlast_eq, ih (fun i => x i.castSucc) (fun i => y i.castSucc) k']
        simp
