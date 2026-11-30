-- Prove2me | solution 1 for Komlos.discrepancy_le_colouringDiscrepancy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:33:57.631341+00:00
-- url     : https://prove2.me/submissions/54486fd3-9f86-49b7-aba8-fb9ed7478f07

module
public import Mathlib
public import Definitions.hex_fe.hex_4c.Def_Komlos_Discrepancy
public import Theorems.hex_58.hex_c2.Thm_Komlos_exists_ofBool_eq

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Matrix
variable {m n : Type*}
variable [Fintype m] [Fintype n]
namespace Komlos
theorem _root_.solution {A : Matrix m n ℝ} {χ : n → ℝ} (hχ : IsColouring χ) :
    discrepancy A ≤ colouringDiscrepancy A χ := by
  obtain ⟨b, rfl⟩ := exists_ofBool_eq hχ
  exact ciInf_le (Set.Finite.bddBelow (Set.finite_range _)) b
end Komlos
