-- Prove2me | Definitions.hex_5e.hex_bd.Def_RNotes_P2M_PartI_entry_3_3_1_a_r2
-- name    : RNotes_P2M_PartI_entry_3_3_1_a_r2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T02:01:33.952164+00:00
-- url     : https://prove2.me/theorems/5ebdd56c-b66b-5118-8a19-04ea8deaf6f8
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_3_3_1_a
-- statement:
--   Support module `RNotes.P2M.PartI.entry_3_3_1_a` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_3_3_1_a of the rnote repository at 407891c3.

import Definitions.hex_a3.hex_f3.Def_RNotes_P2M_PartI_cubic_cf_H_r2
import Definitions.hex_17.hex_09.Def_RamanujanLostNotebook_PartI_ch03_ch03Continuants
import Definitions.hex_2c.hex_db.Def_RamanujanLostNotebook_PartI_ch03_ch03Convergent
import Definitions.hex_5f.hex_18.Def_RamanujanLostNotebook_PartI_ch03_ch03Cubic
import Definitions.hex_70.hex_7f.Def_RamanujanLostNotebook_PartI_ch03_ch03CubicConverges
import Definitions.hex_14.hex_e4.Def_RamanujanLostNotebook_PartI_ch03_ch03SequenceValue
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_3_3_1_a`

Title: Cubic continued fraction product.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 3, Entry 3.3.1, p. 94.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter Topology

set_option maxHeartbeats 1000000

theorem entry_3_3_1_a (r : ℂ) (hr : ‖r‖ < 1) :
    (ch03CubicConverges r) ∧
    ((((qPochInf (r ^ 9)) (r ^ 18)) ^ 3) ≠ 0) ∧
    (Multipliable (fun k : ℕ => 1 - (r ^ 3) * (r ^ 6) ^ k)) ∧
    (Multipliable (fun k : ℕ => 1 - (r ^ 9) * (r ^ 18) ^ k)) ∧
    (ch03Cubic r = r * qPochInf (r ^ 3) (r ^ 6) / qPochInf (r ^ 9) (r ^ 18) ^ 3) := by
  have h58 := corrected_convergent_tendsto_H r hr
  let H : ℂ := RNotes.qPochhammerInfinity (r^3) (r^6) /
    (RNotes.qPochhammerInfinity (r^9) (r^18))^3
  have hcube : ch03Cubic r = r * H := by
    rw [ch03Cubic, ch03SequenceValue_eq_of_tendsto _ _ h58]
  have hconv : ch03CubicConverges r := by
    show Tendsto (fun n : ℕ => r * ch03Convergent (fun k : ℕ => (r^3)^k + (r^3)^(2*k)) n)
      atTop (𝓝 (ch03Cubic r))
    rw [hcube]
    exact h58.const_mul r
  have hB : ((qPochInf (r^9) (r^18))^3) ≠ 0 := by
    apply pow_ne_zero
    have hr18 : ‖r^18‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
    have hfac : ∀ n : ℕ, RNotes.qPochhammerFactor (r^9) (r^18) n ≠ 0 := by
      intro n
      rw [RNotes.qPochhammerFactor]
      have h : r^9 * (r^18)^n = r^(18*n+9) := by
        rw [show (r^18)^n = r^(18*n) by rw [← pow_mul]]
        rw [← pow_add]; congr 1; ring
      rw [h]
      exact one_sub_pow_ne_zero r hr (18*n+9) (by omega)
    exact RNotes.qPochhammerInfinity_ne_zero (r^9) (r^18) hr18 hfac
  have hC : Multipliable (fun k : ℕ => 1 - (r^3) * (r^6)^k) := by
    have hr6 : ‖r^6‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
    have h := (summable_geometric_of_norm_lt_one (x := r^6) hr6).mul_left (-(r^3))
    convert Complex.multipliable_one_add_of_summable h using 1
    ext k
    ring
  have hD : Multipliable (fun k : ℕ => 1 - (r^9) * (r^18)^k) := by
    have hr18 : ‖r^18‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg r) hr (by norm_num)
    have h := (summable_geometric_of_norm_lt_one (x := r^18) hr18).mul_left (-(r^9))
    convert Complex.multipliable_one_add_of_summable h using 1
    ext k
    ring
  have hE : ch03Cubic r = r * qPochInf (r^3) (r^6) / qPochInf (r^9) (r^18)^3 := by
    have hq1 : qPochInf (r^3) (r^6) = RNotes.qPochhammerInfinity (r^3) (r^6) := rfl
    have hq2 : qPochInf (r^9) (r^18) = RNotes.qPochhammerInfinity (r^9) (r^18) := rfl
    rw [hcube]
    dsimp [H]
    rw [hq1, hq2]
    ring
  exact ⟨hconv, hB, hC, hD, hE⟩

end RamanujanLostNotebook.PartI


