-- Prove2me | solution 3 for ErdosRubinTaylor.dIn_univ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T02:35:11.053807+00:00
-- url     : https://prove2.me/submissions/fb6995b8-7220-4fb6-a030-49cef483467a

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
