-- Prove2me | Definitions.hex_ed.hex_cf.Def_RNotes_P2M_PartI_entry_9_4_3
-- name    : RNotes_P2M_PartI_entry_9_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T06:54:41.656715+00:00
-- url     : https://prove2.me/theorems/edcf4932-c2da-595d-ad10-07217e7ce5c6
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_4_3
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 1 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_4_3 of the rnote repository at 968ff9e5.

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_18.hex_a3.Def_RNotes_P2M_PartI_entry_9_4_2
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_9_4_3`

Title: Odd-index product denominator.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 9, Entry 9.4.3, p. 233, eq. (9.4.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
theorem entry_9_4_3 (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ((q ^ (n * ((2 * n) + 1))) / (qPoch (-q) q ((2 * n) + 1)))) ∧
    Summable (ch09GTerm q 1) ∧
    (∑' n : ℕ, ((q ^ (n * ((2 * n) + 1))) / (qPoch (-q) q ((2 * n) + 1)))) = (ch09G q 1) := by
  obtain ⟨hs, hg, heq⟩ := entry_9_4_2 q hq
  let f : ℕ → ℂ := fun n =>
    (-1 : ℂ)^n * q^(n*(n+1)/2) / qPoch (-q) q n
  change Summable f at hs
  change (∑' n, f n) = ch09G q 1 at heq
  have he : Summable (fun n : ℕ => f (2*n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => f (2*n+1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hp (n : ℕ) : qPoch (-q) q (2*n+1) =
      qPoch (-q) q (2*n) * (1 + q^(2*n+1)) := by
    unfold qPoch
    rw [Finset.prod_range_succ, pow_succ]
    ring
  have hn (n : ℕ) : qPoch (-q) q n ≠ 0 := by
    unfold qPoch
    rw [← RNotes.finiteQPoch_eq_prod_range]
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (-q) q
      (by simpa only [norm_neg] using hq) hq n
  have hpair (n : ℕ) : f (2*n) + f (2*n+1) =
      q^(n*(2*n+1)) / qPoch (-q) q (2*n+1) := by
    have h₁ : (2*n)* (2*n+1)/2 = n*(2*n+1) := by
      rw [show (2*n)*(2*n+1) = 2*(n*(2*n+1)) by ring]
      omega
    have h₂ : (2*n+1)*(2*n+1+1)/2 =
        n*(2*n+1)+(2*n+1) := by
      rw [show (2*n+1)*(2*n+1+1) =
        2*(n*(2*n+1)+(2*n+1)) by ring]
      omega
    have hsign : (-1 : ℂ)^(2*n) = 1 := by
      rw [pow_mul]
      norm_num
    have hsign' : (-1 : ℂ)^(2*n+1) = -1 := by
      rw [pow_succ, hsign, one_mul]
    dsimp only [f]
    rw [h₁, h₂, hsign, hsign', pow_add, hp]
    have hfac : 1 + q^(2*n+1) ≠ 0 := by
      intro hz
      apply hn (2*n+1)
      rw [hp, hz, mul_zero]
    field_simp [hn, hfac]
    <;> ring
  refine ⟨(he.add ho).congr hpair, hg, ?_⟩
  calc
    _ = ∑' n : ℕ, (f (2*n) + f (2*n+1)) :=
      tsum_congr (fun n => (hpair n).symm)
    _ = (∑' n : ℕ, f (2*n)) + (∑' n : ℕ, f (2*n+1)) :=
      he.tsum_add ho
    _ = ∑' n : ℕ, f n := tsum_even_add_odd he ho
    _ = ch09G q 1 := heq
end RamanujanLostNotebook.PartI


