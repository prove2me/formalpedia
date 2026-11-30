-- Prove2me | solution 2 for ErdosRubinTaylor.dIn_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:06:28.618208+00:00
-- url     : https://prove2.me/submissions/add1cc94-d73a-45c9-8f8a-67377c174eb9

module
public import Mathlib
public import Definitions.hex_e3.hex_2f.Def_ChoosabilityLib_ERTBasic
public import Theorems.hex_2e.hex_90.Thm_ErdosRubinTaylor_dIn_eq

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open ErdosRubinTaylor
variable {V : Type*}
variable [Fintype V]
namespace ErdosRubinTaylor
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dIn G Set.univ v = G.degree v := by
  classical
  rw [dIn_eq, ← card_neighborFinset_eq_degree]; congr 1; ext; simp
end ErdosRubinTaylor
