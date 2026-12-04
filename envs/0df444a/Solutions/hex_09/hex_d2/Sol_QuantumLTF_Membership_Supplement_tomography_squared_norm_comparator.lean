-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.tomography_squared_norm_comparator
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-03T17:57:21.863501+00:00
-- url     : https://prove2.me/submissions/ed150bca-89d2-4087-b592-d07e9ad87e82

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Definitions.hex_69.hex_3a.Def_Section5Verified_Section5SignedDotCircuit
import Definitions.hex_f2.hex_cd.Def_Section5Verified_Section5TwosComplement

import Theorems.hex_93.hex_05.Thm_section5_twos_complement_decode_mod
import Theorems.hex_af.hex_12.Thm_QuantumLTF_Membership_Supplement_tomography_squared_norm_difference_circuit
open QAlgorithms QuantumLTF.Membership Thm49Primitives QuantumLTF.Membership.Supplement
set_option autoImplicit false
theorem solution
    {m n a w : ℕ} (c : Fin a → ℤ)
    (u v : Fin n → Fin a → Fin m)
    (p : Fin (w+1) ↪ Fin m) (anc : Fin (w+2) ↪ Fin m) (t : Fin m)
    (hpa : ∀ i j, p i ≠ anc j) (htp : t ∉ Set.range p) (hta : ∀ j, t ≠ anc j)
    (hut : ∀ i j, u i j ≠ t) (hvt : ∀ i j, v i j ≠ t)
    (hup : ∀ i j, u i j ∉ Set.range p) (hvp : ∀ i j, v i j ∉ Set.range p) :
    ∃ C : Circuit gatesRev m, C.size ≤ 2*(16*(w+1)+6)*(n*a*a) ∧
      ∀ z : Qubits m, z t = false → (∀ j, z (anc j) = false) → (∀ j, z (p j) = false) →
        let L := ∑ i : Fin n, section5_integer_bit_value c (z ∘ u i)^2;
        let R := ∑ i : Fin n, section5_integer_bit_value c (z ∘ v i)^2;
        -(2:ℤ)^w ≤ L-R → L-R < (2:ℤ)^w →
        ∃ z' : Qubits m, act C.unitary (ket z) = ket z' ∧
          (∀ j, j ∉ Set.range p → z' j = z j) ∧
          z' (p (Fin.last w)) = decide (L < R) := by
  classical
  obtain ⟨C,hC,hact⟩ := tomography_squared_norm_difference_circuit c u v p anc t hpa htp hta
    hut hvt hup hvp
  refine ⟨C,hC,?_⟩
  intro z ht hanc hp L R hlo hhi
  obtain ⟨z',hz',hkeep,hmod⟩ := hact z ht hanc
  refine ⟨z',hz',hkeep,?_⟩
  have hz0 : bitsToNatLSB (z ∘ p) = 0 := by
    simp [bitsToNatLSB, hp]
  rw [hz0, Nat.cast_zero, zero_add] at hmod
  have hdecode := section5_twos_complement_decode_mod w (z' ∘ p) (L-R) hmod hlo hhi
  let s := z' ∘ p
  let low : ℤ := bitsToNatLSB (fun i : Fin w => s i.castSucc)
  have hlo' : 0 ≤ low := by dsimp [low]; positivity
  have hhi' : low < (2:ℤ)^w := by
    dsimp [low]
    exact_mod_cast bitsToNatLSB_lt w (fun i : Fin w => s i.castSucc)
  have hsum : section5_integer_bit_value (section5_twos_coefficient (w+1)) s =
      low + (if s (Fin.last w) then -(2:ℤ)^w else 0) := by
    unfold section5_integer_bit_value
    rw [Fin.sum_univ_castSucc]
    have hlow :
        (∑ i : Fin w, if s i.castSucc then section5_twos_coefficient (w+1) i.castSucc else 0) =
          low := by
      change _ = (bitsToNatLSB (fun i : Fin w => s i.castSucc) : ℤ)
      rw [bitsToNatLSB, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      have hi : ¬ i.val + 1 = w+1 := by omega
      simp only [section5_twos_coefficient, Fin.val_castSucc, hi, if_false]
      cases s i.castSucc <;> simp
    rw [hlow]
    simp [section5_twos_coefficient]
  change section5_integer_bit_value (section5_twos_coefficient (w+1)) s = L-R at hdecode
  rw [hsum] at hdecode
  change s (Fin.last w) = decide (L < R)
  cases hbit : s (Fin.last w)
  · have hh : ¬ L < R := by simp [hbit] at hdecode; omega
    simp [hh]
  · have hh : L < R := by simp [hbit] at hdecode; omega
    simp [hh]
