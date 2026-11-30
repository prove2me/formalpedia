-- Prove2me | solution 1 for NUS.main_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T06:46:47.088788+00:00
-- url     : https://prove2.me/submissions/2740bf2d-6d58-411b-a768-ed3132a36c05

import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant
import Definitions.hex_fd.hex_26.Def_NUSLean_Main
import Theorems.hex_61.hex_e1.Thm_NUS_exists_enum
import Theorems.hex_34.hex_2d.Thm_NUS_key_inequality
import Theorems.hex_3e.hex_ca.Thm_NUS_numeric_reduction
import Theorems.hex_7c.hex_f0.Thm_NUS_MinimalNUS_exists_pairing
import Theorems.hex_f9.hex_d1.Thm_NUS_exists_minimal


set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
theorem _root_.solution :
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ p : ℕ, Fact p.Prime → p₀ ≤ p →
      ∀ A : Finset (ZMod p), 2 ≤ A.card → HasNoUniqueSum A →
        c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ A.card := by
  obtain ⟨C, hC, hkey⟩ := key_inequality
  obtain ⟨c, hc, hnum⟩ := numeric_reduction C hC
  refine ⟨c, hc, 64, ?_⟩
  intro p hp hp₀ A hA2 hAnus
  -- pass to an inclusion-minimal subexample
  obtain ⟨B, hBA, hB2, hBnus, hBmin⟩ := exists_minimal A hA2 hAnus
  obtain ⟨a, ha⟩ := exists_enum B
  have hSnus : HasNoUniqueSum (Finset.univ.map a) := by rw [ha]; exact hBnus
  have hSmin : ∀ C', C' ⊂ Finset.univ.map a → 2 ≤ C'.card → ¬HasNoUniqueSum C' := by
    rw [ha]; exact hBmin
  let S : MinimalNUS p B.card := ⟨a, hB2, hSnus, hSmin⟩
  obtain ⟨P⟩ := S.exists_pairing
  have hkey' := hkey p B.card hp S P hp₀
  have hnum' := hnum p B.card hp₀ hB2 hkey'
  calc c * (Real.log p / Real.log (Real.log p)) ^ 2 ≤ B.card := hnum'
    _ ≤ A.card := by exact_mod_cast Finset.card_le_card hBA
end NUS
