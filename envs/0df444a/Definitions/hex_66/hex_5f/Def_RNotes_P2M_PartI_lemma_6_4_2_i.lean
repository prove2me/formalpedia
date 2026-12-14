-- Prove2me | Definitions.hex_66.hex_5f.Def_RNotes_P2M_PartI_lemma_6_4_2_i
-- name    : RNotes_P2M_PartI_lemma_6_4_2_i
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:08:02.431871+00:00
-- url     : https://prove2.me/theorems/665f3a10-d3e0-5565-8c8d-9ef9e23d131d
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_6_4_2_i
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_6_4_2_i` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_6_4_2_i of the rnote repository at d8d674d3.

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e0.hex_d2.Def_RNotes_P2M_PartI_lemma_6_2_1_i
import Definitions.hex_29.hex_fb.Def_RNotes_P2M_PartI_lemma_6_2_1_ii
import Definitions.hex_0d.hex_27.Def_RNotes_P2M_PartI_lemma_6_2_1_iii
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_6_4_2_i`

Title: q-difference relation i.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Lemma 6.4.2, p. 160, eq. (i).
Follows from: `lemma_6_2_1_i`, `lemma_6_2_1_ii` and `lemma_6_2_1_iii` applied at the
shifted parameters `(a, b*q)`, `(a*q, b*q)` and `(a*q, b*q, l*q)`, then a linear combination.
-/
namespace RamanujanLostNotebook.PartI
theorem lemma_6_4_2_i (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    ch6P a (b * q) l q = (1 + a * q) * ch6P (a * q) (b * q) (l * q) q + (l * q - a * b * q ^ 3) * ch6P (a * q ^ 2) (b * q ^ 2) (l * q ^ 2) q := by
  have hb' : ∀ k : ℕ, 1 + (b * q) * q ^ (k + 1) ≠ 0 := by
    intro k
    rw [show (b*q) * q^(k+1) = b * q^(k+2) by rw [pow_succ']; ring]
    exact hb (k+1)
  have h2n : ch6P a (b*q) l q - ch6P (a*q) (b*q) l q =
      a*q * ch6P (a*q) (b*q^2) (l*q) q := by
    simpa only [mul_assoc, pow_two] using (lemma_6_2_1_i a (b*q) l q hq hb').2
  have h3n : ch6P (a*q) (b*q) l q - ch6P (a*q) (b*q) (l*q) q =
      l*q * ch6P (a*q^2) (b*q^2) (l*q^2) q := by
    simpa only [mul_assoc, pow_two] using (lemma_6_2_1_ii (a*q) (b*q) l q hq hb').2
  have h4n : ch6P (a*q) (b*q) (l*q) q - ch6P (a*q) (b*q^2) (l*q) q =
      b*q^2 * ch6P (a*q^2) (b*q^2) (l*q^2) q := by
    simpa only [mul_assoc, pow_two] using (lemma_6_2_1_iii (a*q) (b*q) (l*q) q hq hb').2
  refine ⟨(lemma_6_2_1_i a b l q hq hb).1, ?_⟩
  linear_combination h2n + h3n - a*q*h4n
end RamanujanLostNotebook.PartI


