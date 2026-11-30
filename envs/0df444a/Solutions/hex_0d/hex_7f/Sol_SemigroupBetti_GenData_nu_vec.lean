-- Prove2me | solution 1 for SemigroupBetti.GenData.nu_vec
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:57:10.556717+00:00
-- url     : https://prove2.me/submissions/4c8e5e5f-4cdd-43a0-b8a1-e790dd60ccb1

module
public import Definitions.hex_bd.hex_41.Def_SemigroupBetti_Partition
public import Definitions.hex_56.hex_26.Def_SemigroupBetti_Identities
public import Theorems.hex_81.hex_4e.Thm_SemigroupBetti_GenData_mem_fiber
public import Theorems.hex_0c.hex_6f.Thm_SemigroupBetti_GenData_n_one
public import Theorems.hex_51.hex_c6.Thm_SemigroupBetti_GenData_n_three
public import Theorems.hex_16.hex_3a.Thm_SemigroupBetti_GenData_n_two
public import Theorems.hex_3c.hex_10.Thm_SemigroupBetti_GenData_n_zero
public import Theorems.hex_7d.hex_c6.Thm_SemigroupBetti_GenData_nu_eq_sum
public import Theorems.hex_26.hex_bb.Thm_SemigroupBetti_GenData_nu_zero
public import Theorems.hex_5e.hex_7b.Thm_SemigroupBetti_mem_supp
attribute [local simp] SemigroupBetti.GenData.mem_fiber
attribute [local simp] SemigroupBetti.GenData.n_one
attribute [local simp] SemigroupBetti.GenData.n_three
attribute [local simp] SemigroupBetti.GenData.n_two
attribute [local simp] SemigroupBetti.GenData.n_zero
attribute [local simp] SemigroupBetti.GenData.nu_zero
attribute [local simp] SemigroupBetti.mem_supp



set_option autoImplicit false
@[expose] public section
public section
open SemigroupBetti
open Finset
open SemigroupBetti.GenData
variable (G : GenData)
namespace SemigroupBetti.GenData
theorem _root_.solution (x0 x1 x2 x3 : ℕ) :
    G.nu ![x0, x1, x2, x3] = x0 * G.m + x1 * (G.m + G.a) + x2 * (G.m + G.b) + x3 * (G.m + G.w) := by
  rw [nu_eq_sum]; simp
end SemigroupBetti.GenData
