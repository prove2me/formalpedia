-- Prove2me | Definitions.hex_27.hex_16.Def_PeterfalviProblem_Proof_Endgame
-- name    : PeterfalviProblem_Proof_Endgame
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:36:08.724069+00:00
-- url     : https://prove2.me/theorems/2716dbb2-ad7b-4c44-95cf-1a88f83ea811
-- title:
--   Endgame
-- statement:
--   Definitions and structural lemmas for Endgame, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/Endgame.lean

import Definitions.hex_21.hex_be.Def_PeterfalviProblem_Proof_Exponent
import Definitions.hex_7c.hex_af.Def_PeterfalviProblem_Proof_FrobeniusPower
import Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
set_option autoImplicit false
namespace PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
end PeterfalviProblem


