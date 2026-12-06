-- Prove2me | Definitions.hex_50.hex_70.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Main
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_Main
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:25:59.913753+00:00
-- url     : https://prove2.me/theorems/5070e7ac-dac4-5f31-8ed3-1aedb3b2504d
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_Main
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_Main` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_Main of the rnote repository at 10f18208.

import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: Main theorem via regularity assumption

This file contains the main Entry 8.2.2 theorem reduced to Lemma 8.2.6
via the regularity assumption on tail values.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_Main

open Filter
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant

/-- Entry 8.2.2 reduced to Lemma 8.2.6 with explicit regularity assumption.

The regularity assumption `hreg` ensures that all tail values and denominators
are nonzero for N ≥ 2, allowing us to use `approximant_eq_Pa_div_Qa` to
convert approximants to Pa/Qa quotients, then apply the three residue-class
limit theorems from Lemma 8.2.6.
-/
theorem entry_8_2_2_of_regular
    (q a : ℂ)
    (h1 : ‖q‖ < 1)
    (h2 : 1 - a * omega ≠ 0)
    (h3 : qPochInf (omega * q) q ≠ 0)
    (h4 : qPochInf q (q ^ 3) ≠ 0)
    (h5 : Omega q a - omega ^ ((-1 : ℤ) - 1) ≠ 0)
    (h6 : Omega q a - omega ^ ((0 : ℤ) - 1) ≠ 0)
    (h6' : Omega q a - omega ^ ((1 : ℤ) - 1) ≠ 0)
    (hreg : ∀ N : ℕ, N ≥ 2 →
      (∀ n : ℕ, n ≤ N - 2 → tail q a n (N - 1 - n) ≠ 0) ∧
      1 - 1 / tail q a (N - 2) 1 ≠ 0) :
    Tendsto (fun v : ℕ => approximant q a (3 * v)) atTop (nhds (residueLimit q a (-1))) ∧
    Tendsto (fun v : ℕ => approximant q a (3 * v + 1)) atTop (nhds (residueLimit q a 0)) ∧
    Tendsto (fun v : ℕ => approximant q a (3 * v + 2)) atTop (nhds (residueLimit q a 1)) := by
  -- epsilon = -1 case: N = 3v
  have h_eps_minus_one : Tendsto (fun v : ℕ => approximant q a (3 * v)) atTop (nhds (residueLimit q a (-1))) := by
    have h_Pa_Qa : Tendsto (fun v : ℕ => Pa q a (3 * v) / Qa q a (3 * v)) atTop (nhds (residueLimit q a (-1))) :=
      Pa_Qa_limit_eps_minus_one q a h1 h2 h3 h4 h5
    have h_eq_eventually : (fun v => Pa q a (3 * v) / Qa q a (3 * v)) =ᶠ[atTop] fun v => approximant q a (3 * v) := by
      filter_upwards [eventually_ge_atTop 1] with v hv
      have hN : 3 * v ≥ 2 := by
        have h1' : 1 ≤ v := hv
        have : 3 * 1 ≤ 3 * v := Nat.mul_le_mul_left 3 h1'
        omega
      have h_tail : ∀ n : ℕ, n ≤ 3 * v - 2 → tail q a n (3 * v - 1 - n) ≠ 0 :=
        (hreg (3 * v) hN).1
      have h_denom : 1 - 1 / tail q a (3 * v - 2) 1 ≠ 0 :=
        (hreg (3 * v) hN).2
      have h_eq : approximant q a (3 * v) = Pa q a (3 * v) / Qa q a (3 * v) :=
        approximant_eq_Pa_div_Qa q a (3 * v) hN h_tail h_denom
      rw [h_eq]
    exact h_Pa_Qa.congr' h_eq_eventually

  -- epsilon = 0 case: N = 3v + 1
  have h_eps_zero : Tendsto (fun v : ℕ => approximant q a (3 * v + 1)) atTop (nhds (residueLimit q a 0)) := by
    have h_Pa_Qa : Tendsto (fun v : ℕ => Pa q a (3 * v + 1) / Qa q a (3 * v + 1)) atTop (nhds (residueLimit q a 0)) :=
      Pa_Qa_limit_eps_zero q a h1 h2 h3 h4 h6
    have h_eq_eventually : (fun v => Pa q a (3 * v + 1) / Qa q a (3 * v + 1)) =ᶠ[atTop] fun v => approximant q a (3 * v + 1) := by
      filter_upwards [eventually_ge_atTop 1] with v hv
      have hN : 3 * v + 1 ≥ 2 := by
        have : 1 ≤ v := hv
        omega
      have h_tail : ∀ n : ℕ, n ≤ 3 * v + 1 - 2 → tail q a n (3 * v + 1 - 1 - n) ≠ 0 :=
        (hreg (3 * v + 1) hN).1
      have h_denom : 1 - 1 / tail q a (3 * v + 1 - 2) 1 ≠ 0 :=
        (hreg (3 * v + 1) hN).2
      have h_eq : approximant q a (3 * v + 1) = Pa q a (3 * v + 1) / Qa q a (3 * v + 1) :=
        approximant_eq_Pa_div_Qa q a (3 * v + 1) hN h_tail h_denom
      rw [h_eq]
    exact h_Pa_Qa.congr' h_eq_eventually

  -- epsilon = 1 case: N = 3v + 2
  have h_eps_one : Tendsto (fun v : ℕ => approximant q a (3 * v + 2)) atTop (nhds (residueLimit q a 1)) := by
    have h_Pa_Qa : Tendsto (fun v : ℕ => Pa q a (3 * v + 2) / Qa q a (3 * v + 2)) atTop (nhds (residueLimit q a 1)) :=
      Pa_Qa_limit_eps_one q a h1 h2 h3 h4 h6'
    have h_eq_eventually : (fun v => Pa q a (3 * v + 2) / Qa q a (3 * v + 2)) =ᶠ[atTop] fun v => approximant q a (3 * v + 2) := by
      filter_upwards [eventually_ge_atTop 1] with v hv
      have hN : 3 * v + 2 ≥ 2 := by
        have : 1 ≤ v := hv
        omega
      have h_tail : ∀ n : ℕ, n ≤ 3 * v + 2 - 2 → tail q a n (3 * v + 2 - 1 - n) ≠ 0 :=
        (hreg (3 * v + 2) hN).1
      have h_denom : 1 - 1 / tail q a (3 * v + 2 - 2) 1 ≠ 0 :=
        (hreg (3 * v + 2) hN).2
      have h_eq : approximant q a (3 * v + 2) = Pa q a (3 * v + 2) / Qa q a (3 * v + 2) :=
        approximant_eq_Pa_div_Qa q a (3 * v + 2) hN h_tail h_denom
      rw [h_eq]
    exact h_Pa_Qa.congr' h_eq_eventually

  exact ⟨h_eps_minus_one, ⟨h_eps_zero, h_eps_one⟩⟩

end RNotes.PartI.Chapter08.Entry_8_2_2_Main


