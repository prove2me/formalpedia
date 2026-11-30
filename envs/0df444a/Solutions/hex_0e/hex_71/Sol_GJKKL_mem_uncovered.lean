-- Prove2me | solution 1 for GJKKL.mem_uncovered
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:09:24.875344+00:00
-- url     : https://prove2.me/submissions/b2b451f2-d78b-490f-8661-5438a190f4ff

module
public import Definitions.hex_c0.hex_11.Def_GJKKL_Greedy_Process
public import Definitions.hex_57.hex_bf.Def_GJKKL_Greedy_Degrees
public import Theorems.hex_85.hex_e9.Thm_GJKKL_Dv_nil
public import Theorems.hex_74.hex_2d.Thm_GJKKL_History_expect_zero
public import Theorems.hex_06.hex_9a.Thm_GJKKL_History_weight_cons
public import Theorems.hex_73.hex_d1.Thm_GJKKL_History_weight_nil
public import Theorems.hex_f1.hex_f3.Thm_GJKKL_isGreedySeq_cons
public import Theorems.hex_79.hex_bf.Thm_GJKKL_isGreedySeq_nil
attribute [local simp] GJKKL.History.expect_zero
attribute [local simp] GJKKL.History.weight_cons
attribute [local simp] GJKKL.History.weight_nil
attribute [local simp] GJKKL.isGreedySeq_cons
attribute [local simp] GJKKL.isGreedySeq_nil


attribute [local simp] GJKKL.Dv_nil

set_option autoImplicit true
@[expose] public section
public section
open GJKKL
open Finset Pseudorandom
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace GJKKL
theorem _root_.solution {h : List (Finset V)} {v : V} : v ∈ uncovered h ↔ v ∉ covered h := by
  simp [uncovered]
end GJKKL
