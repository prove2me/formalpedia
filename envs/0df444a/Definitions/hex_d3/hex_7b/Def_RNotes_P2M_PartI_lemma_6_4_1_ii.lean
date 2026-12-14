-- Prove2me | Definitions.hex_d3.hex_7b.Def_RNotes_P2M_PartI_lemma_6_4_1_ii
-- name    : RNotes_P2M_PartI_lemma_6_4_1_ii
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:03:19.105658+00:00
-- url     : https://prove2.me/theorems/d37b0048-0755-52f5-90da-7d5da03128be
-- title:
--   Lost Notebook formalization support module P2M.PartI.lemma_6_4_1_ii
-- statement:
--   Support module `RNotes.P2M.PartI.lemma_6_4_1_ii` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.lemma_6_4_1_ii of the rnote repository at d8d674d3.

import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_67.hex_7c.Def_RamanujanLostNotebook_PartI_ch06_ch6P
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
import Definitions.hex_57.hex_af.Def_RNotes_P2M_PartI_lemma_6_2_2_ii
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.lemma_6_4_1_ii`

Title: q-difference relation ii.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 6, Lemma 6.4.1, p. 160, eq. (ii).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
theorem lemma_6_4_1_ii (a b l q : ℂ) (hq : ‖q‖ < 1) (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    Summable (ch6Term a b l q) ∧
    ch6P (a * q) b l q = (1 - a * q + b * q) * ch6P (a * q) (b * q) (l * q) q + (a * q + l * q) * ch6P (a * q) (b * q ^ 2) (l * q ^ 2) q := by
  have hb' : ∀ k : ℕ, 1 + (b * q) * q ^ (k + 1) ≠ 0 := by
    intro k
    have h := hb (k + 1)
    have he : (b * q) * q ^ (k + 1) = b * q ^ (k + 1 + 1) := by
      rw [pow_succ']
      ring
    rwa [he]
  refine ⟨(lemma_6_2_2_i a b l q hq hb).1, ?_⟩
  have h1 := (lemma_6_2_2_ii (a * q) b l q hq hb).2
  have h2 := (lemma_6_2_2_i (a * q) (b * q) (l * q) q hq hb').2
  have h3 := (lemma_6_2_2_ii (a * q) (b * q) (l * q) q hq hb').2
  have hAq : (a * q) * q = a * q ^ 2 := by ring
  have hBq : (b * q) * q = b * q ^ 2 := by ring
  have hLq : (l * q) * q = l * q ^ 2 := by ring
  have hLq2 : (l * q) * q ^ 2 = l * q ^ 3 := by ring
  have hAqLq : (a * q) * q + (l * q) * q = q * (a * q + l * q) := by ring
  have hBqLq : (b * q) * q + (l * q) * q = q * (b * q + l * q) := by ring
  rw [hAq] at h1
  rw [hAqLq, hAq, hBq, hLq, hLq2] at h2
  rw [hBqLq, hAq, hBq, hLq, hLq2] at h3
  linear_combination h1 - (b * q + l * q) * h2 + (a * q + l * q) * h3
end RamanujanLostNotebook.PartI


