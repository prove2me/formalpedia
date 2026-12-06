-- Prove2me | Definitions.hex_70.hex_0e.Def_RNotes_PartI_Chapter01_Probe_split
-- name    : RNotes_PartI_Chapter01_Probe_split
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:31:09.59143+00:00
-- url     : https://prove2.me/theorems/700e9845-74e8-4daf-9237-d83dfce696e2
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Probe_split
-- statement:
--   Support module `RNotes.PartI.Chapter01.Probe_split` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Probe_split of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
Probe: tsum over ℤ split into five residue classes mod 5.

`ℤ ≃ Fin 5 × ℤ` via `m ↦ (toNat(m%5), (m - m%5)/5)` and the inverse
`(t, n) ↦ 5*n + t.val`.  Then `∑'` reindexes by `Equiv.tsum_eq`, the product
collapses by `Summable.tsum_prod'`, and the finite outer `Fin 5` collapses to a
finite sum.
-/

noncomputable section
open scoped BigOperators
open Filter Topology

namespace RNotes

/-- `(m % 5)` as a `Fin 5` element. -/
def modFiveResidue (m : ℤ) : Fin 5 :=
  ⟨Int.toNat (m % 5), by
    have hl : m % 5 < (5 : ℤ) := Int.emod_lt_of_pos m (by norm_num)
    have hnn : 0 ≤ m % 5 := Int.emod_nonneg m (by norm_num)
    have hz : ((Int.toNat (m % 5) : ℤ) < 5) := by
      rw [Int.toNat_of_nonneg hnn]
      exact hl
    exact_mod_cast hz⟩

/-- The residue-quotient bijection `ℤ ≃ Fin 5 × ℤ`. -/
def modFiveEquiv : ℤ ≃ (Fin 5 × ℤ) where
  toFun m := (modFiveResidue m, (m - m % 5) / 5)
  invFun p := 5 * p.2 + (p.1.val : ℤ)
  right_inv p := by
    rcases p with ⟨t, n⟩
    have hn : (t.val : ℤ) < (5 : ℤ) := by exact_mod_cast t.isLt
    have hnn : 0 ≤ (t.val : ℤ) := by exact_mod_cast Nat.zero_le _
    have hmod : (5 * n + (t.val : ℤ)) % 5 = (t.val : ℤ) := by
      rw [Int.add_emod]
      rw [show (5 * n) % 5 = (0 : ℤ) by rw [Int.mul_emod]; norm_num]
      simp
      exact Int.emod_eq_of_lt hnn hn
    have hq : ((5 * n + (t.val : ℤ)) - (5 * n + (t.val : ℤ)) % 5) / 5 = n := by
      rw [hmod]
      rw [show (5 * n + (t.val : ℤ) - (t.val : ℤ)) = 5 * n by ring]
      exact Int.mul_ediv_cancel_left n (by norm_num)
    apply Prod.ext
    · apply Fin.ext
      show Int.toNat ((5 * n + (t.val : ℤ)) % 5) = t.val
      rw [hmod]
      exact_mod_cast (Int.toNat_of_nonneg hnn)
    · exact hq
  left_inv m := by
    change 5 * ((m - m % 5) / 5) + Int.toNat (m % 5) = m
    have hmain : (m - m % 5) / 5 = m / 5 := by
      rw [show m - m % 5 = 5 * (m / 5) by rw [mul_comm]; omega]
      exact Int.mul_ediv_cancel_left (m / 5) (by norm_num)
    rw [hmain]
    have hnn : 0 ≤ m % 5 := Int.emod_nonneg m (by norm_num)
    rw [← Int.toNat_of_nonneg hnn]
    omega

/-- Split a summable tsum over ℤ into its five mod-5 residue-class sums. -/
lemma tsum_split_mod5 (f : ℤ → ℂ) (hf : Summable f) :
    (∑' m : ℤ, f m) =
      (∑' n : ℤ, f (5 * n + 0)) + (∑' n : ℤ, f (5 * n + 1)) +
      (∑' n : ℤ, f (5 * n + 2)) + (∑' n : ℤ, f (5 * n + 3)) +
      (∑' n : ℤ, f (5 * n + 4)) := by
  -- f∘modFiveEquiv.symm is summable (pullback of hf under the bijection)
  have hs : Summable (fun c : Fin 5 × ℤ => f (5 * c.2 + (c.1.val : ℤ))) := by
    first | exact (hf.comp_injective modFiveEquiv.symm.injective) | (have hsimpa_aux := (hf.comp_injective modFiveEquiv.symm.injective); simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (hf.comp_injective modFiveEquiv.symm.injective); simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using (hf.comp_injective modFiveEquiv.symm.injective)
  -- per-class summability
  have h1 : ∀ b : Fin 5, Summable (fun n : ℤ => f (5 * n + (b.val : ℤ))) := by
    intro b
    exact hf.comp_injective (show Function.Injective (fun n : ℤ => 5 * n + (b.val : ℤ)) by
      intro x y h
      apply mul_left_cancel₀ (by norm_num : (5 : ℤ) ≠ 0)
      linarith)
  rw [← modFiveEquiv.symm.tsum_eq f]
  change (∑' c : Fin 5 × ℤ, f (5 * c.2 + (c.1.val : ℤ))) = _
  rw [Summable.tsum_prod' hs h1]
  -- ∑' b : Fin 5, ∑' n, f (5*n + b.val) ; collapse finite outer
  simp [Fin.sum_univ_five, add_comm, add_assoc]

end RNotes


