-- Prove2me | Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
-- name    : PeterfalviProblem_Proof_FrobeniusPower
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:31:21.579482+00:00
-- url     : https://prove2.me/theorems/7cafbf24-cc39-40e8-9253-f2bc4b7ba4d0
-- title:
--   Frobenius Power
-- statement:
--   Definitions and structural lemmas for Frobenius Power, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/FrobeniusPower.lean

import Definitions.hex_11.hex_00.Def_PeterfalviProblem_Proof_FieldLayers
set_option autoImplicit false
namespace PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
def orbitS (data : Witness p q G) : Set G :=
  {s | ∃ v ∈ data.U, s = v⁻¹ * data.s * v}
end PeterfalviProblem


