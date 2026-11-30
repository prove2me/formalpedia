-- Prove2me | Definitions.hex_c2.hex_61.Def_Scott1982_Proposition56
-- name    : Scott1982_Proposition56
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T04:12:34.818133+00:00
-- url     : https://prove2.me/theorems/c261a08c-61bf-47aa-836c-93744ad0f0c7
-- title:
--   Proposition56
-- statement:
--   Definitions and structural lemmas for Proposition56, from Lars Warren Ericson (see pinned LICENSE and source headers)'s pinned Scott 1982: Domains for Denotational Semantics (Information Systems) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1982/blob/d3221eec09505aa75e1b818aabc73f1f04339bdc/Scott1982/Proposition56.lean

import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Theorems.hex_70.hex_2d.Thm_Scott1982_Constructive_mem_funion
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
attribute [local simp] Scott1982.Constructive.mem_funion


set_option autoImplicit true
namespace Scott1982
open Scott1982.Constructive
namespace InfoSys
namespace ApproximableMap
variable {α β γ δ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
variable {A : InfoSys α} {B : InfoSys β} {C : InfoSys γ} {D : InfoSys δ}
def constMap (b : B.Element) : ApproximableMap A B where
  rel u v := u ∈ A.Con ∧ (v : Set β) ⊆ b.carrier
  rel_dom h := h.1
  rel_cod h := b.consistent _ h.2
  empty_rel := ⟨A.con_empty, fun _ h => False.elim (Finset.notMem_empty _ (Finset.mem_coe.1 h))⟩
  union_right := by
    rintro u v v' ⟨hu, hv⟩ ⟨_, hv'⟩
    refine ⟨hu, ?_⟩
    intro y hy
    rcases mem_funion.mp (Finset.mem_coe.1 hy) with h | h
    · exact hv (Finset.mem_coe.2 h)
    · exact hv' (Finset.mem_coe.2 h)
  mono := by
    rintro u u' v v' ⟨_hu, hv⟩ _hEntu hEntv hu' _hv'
    refine ⟨hu', ?_⟩
    intro y hy
    have hEnt : B.Ent v y := hEntv y hy
    exact b.closed v y hv hEnt
end ApproximableMap
end InfoSys
end Scott1982


