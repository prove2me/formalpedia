-- Prove2me | solution 1 for SemigroupBetti.GenData.nu_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:29:12.461138+00:00
-- url     : https://prove2.me/submissions/bd0ed39a-5280-46ea-9b45-283bab20eed4

module
public import Mathlib
public import Definitions.hex_3d.hex_80.Def_SemigroupBetti_Defs
public import Theorems.hex_5e.hex_7b.Thm_SemigroupBetti_mem_supp
public import Theorems.hex_3c.hex_10.Thm_SemigroupBetti_GenData_n_zero
public import Theorems.hex_0c.hex_6f.Thm_SemigroupBetti_GenData_n_one
public import Theorems.hex_16.hex_3a.Thm_SemigroupBetti_GenData_n_two
public import Theorems.hex_51.hex_c6.Thm_SemigroupBetti_GenData_n_three
public import Theorems.hex_26.hex_bb.Thm_SemigroupBetti_GenData_nu_zero
public import Theorems.hex_37.hex_65.Thm_SemigroupBetti_GenData_nu_add
attribute [local simp] SemigroupBetti.mem_supp
attribute [local simp] SemigroupBetti.GenData.n_zero
attribute [local simp] SemigroupBetti.GenData.n_one
attribute [local simp] SemigroupBetti.GenData.n_two
attribute [local simp] SemigroupBetti.GenData.n_three
attribute [local simp] SemigroupBetti.GenData.nu_zero

set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset
open SemigroupBetti.GenData
variable (G : GenData)
namespace SemigroupBetti.GenData
theorem _root_.solution {x y : Fin 4 → ℕ} (h : x ≤ y) : G.nu y = G.nu x + G.nu (y - x) := by
  rw [← nu_add]; congr 1; ext i; simp only [Pi.add_apply, Pi.sub_apply]
  have hi : x i ≤ y i := h i
  omega
end SemigroupBetti.GenData
