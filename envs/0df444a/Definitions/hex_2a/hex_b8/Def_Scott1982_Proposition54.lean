-- Prove2me | Definitions.hex_2a.hex_b8.Def_Scott1982_Proposition54
-- name    : Scott1982_Proposition54
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:11:56.433015+00:00
-- url     : https://prove2.me/theorems/2ab8acc2-fc96-594e-8e5f-0761060c9baa
-- title:
--   Proposition54
-- statement:
--   Definitions and structural lemmas for Proposition54, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition54.lean

import Definitions.hex_7a.hex_6c.Def_Scott1982_Approximable
import Theorems.hex_5e.hex_6d.Thm_Scott1982_Constructive_subset_funion_right
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_29.hex_49.Thm_Scott1982_InfoSys_entSet_empty
import Theorems.hex_be.hex_b9.Thm_Scott1982_InfoSys_proposition_2_3_ii
import Theorems.hex_18.hex_0f.Thm_Scott1982_InfoSys_proposition_2_3_iv
import Theorems.hex_75.hex_50.Thm_Scott1982_InfoSys_proposition_2_3_vi

set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
variable {α : Type*} [DecidableEq α] (A : InfoSys α)
def idMap : ApproximableMap A A where
  rel u v := u ∈ A.Con ∧ v ∈ A.Con ∧ A.EntSet u v
  rel_dom h := h.1
  rel_cod h := h.2.1
  empty_rel := ⟨A.con_empty, A.con_empty, A.entSet_empty ∅⟩
  union_right := by
    rintro u v v' ⟨hu, _hv, huv⟩ ⟨_, _hv', huv'⟩
    have hEnt : A.EntSet u (v ∪' v') := proposition_2_3_vi (sys := A) huv huv'
    have hBig : u ∪' (v ∪' v') ∈ A.Con :=
      proposition_2_3_ii (sys := A) (u := u) (v := v ∪' v') hu hEnt
    have hCon : v ∪' v' ∈ A.Con :=
      A.con_subset hBig (subset_funion_right u (v ∪' v'))
    exact ⟨hu, hCon, hEnt⟩
  mono := by
    rintro u u' v v' ⟨hu, hv, huv⟩ hEntu hEntv hu' hv'
    refine ⟨hu', hv', ?_⟩
    exact proposition_2_3_iv A hu' hv
      (proposition_2_3_iv A hu' hu hEntu huv) hEntv
end InfoSys
end Scott1982


