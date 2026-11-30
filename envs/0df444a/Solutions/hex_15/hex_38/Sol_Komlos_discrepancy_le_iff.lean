-- Prove2me | solution 1 for Komlos.discrepancy_le_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:41:24.378132+00:00
-- url     : https://prove2.me/submissions/01df6614-57a8-4a3c-8c9c-912100293e85

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
public import Theorems.hex_24.hex_f2.Thm_Komlos_discrepancy_le_colouringDiscrepancy
public import Theorems.hex_89.hex_40.Thm_Komlos_exists_isColouring_colouringDiscrepancy_eq

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution {A : Matrix m n ℝ} {C : ℝ} :
    discrepancy A ≤ C ↔ ∃ χ, IsColouring χ ∧ colouringDiscrepancy A χ ≤ C := by
  constructor
  · intro h
    obtain ⟨χ, hχ, heq⟩ := exists_isColouring_colouringDiscrepancy_eq A
    exact ⟨χ, hχ, heq.trans_le h⟩
  · rintro ⟨χ, hχ, h⟩
    exact (discrepancy_le_colouringDiscrepancy hχ).trans h
end Komlos
