-- Prove2me | solution 1 for Scott1982.InfoSys.lambdaSystem_con_axioms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:28:26.499038+00:00
-- url     : https://prove2.me/submissions/d7228abf-5147-4d5a-968f-01e53f0e23f7

import Definitions.hex_a0.hex_4f.Def_Scott1982_FunctionSpace
import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Mathlib.Data.Finset.Card
import Definitions.hex_58.hex_89.Def_Scott1982_Factoid82
import Theorems.hex_0d.hex_25.Thm_Scott1982_InfoSys_LamTokenCon_singleton
import Theorems.hex_10.hex_1b.Thm_Scott1982_InfoSys_LamTokenCon_subset
import Theorems.hex_98.hex_0a.Thm_Scott1982_InfoSys_LamTokenEnt_bot
import Theorems.hex_b1.hex_8c.Thm_Scott1982_InfoSys_LamTokenEnt_of_mem

set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
set_option linter.unusedSectionVars false
variable {α : Type*} [DecidableEq α]
variable (A : InfoSys α)
namespace Scott1982.InfoSys
theorem _root_.solution :
    (∀ {u v : Finset (LamToken A)}, LamTokenCon A u → v ⊆ u → LamTokenCon A v) ∧
      (∀ p : LamToken A, LamTokenCon A {p}) ∧
        (∀ {u : Finset (LamToken A)}, LamTokenCon A u → LamTokenEnt A u (lamBot A)) ∧
          (∀ {u : Finset (LamToken A)} {p : LamToken A},
            LamTokenCon A u → p ∈ u → LamTokenEnt A u p) :=
  ⟨fun hu hv => LamTokenCon_subset A hu hv,
    LamTokenCon_singleton A,
    fun hu => LamTokenEnt_bot A hu,
    fun hu hp => LamTokenEnt_of_mem A hu hp⟩
end Scott1982.InfoSys
