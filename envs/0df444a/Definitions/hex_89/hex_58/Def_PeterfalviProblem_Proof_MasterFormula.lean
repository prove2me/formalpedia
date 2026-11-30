-- Prove2me | Definitions.hex_89.hex_58.Def_PeterfalviProblem_Proof_MasterFormula
-- name    : PeterfalviProblem_Proof_MasterFormula
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:35:30.956038+00:00
-- url     : https://prove2.me/theorems/8958f31e-8689-4761-98be-e2f05d6448d9
-- title:
--   Master Formula
-- statement:
--   Definitions and structural lemmas for Master Formula, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/MasterFormula.lean

import Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
set_option autoImplicit false
namespace PeterfalviProblem
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
open scoped Classical in
/-- `sqSelect x lamP lamM` is `lamP` if `x` is a square and `lamM` otherwise. -/
noncomputable def sqSelect (x lamP lamM : GaloisField p q) : GaloisField p q :=
  if IsSquare x then lamP else lamM
def MasterFormula (e : ℕ) (lamP lamM : GaloisField p q) : Prop :=
  ∀ p₀ p₁ r₀ r₁ : normOneUnits p q,
    normOneVal p₀ = normOneVal p₁ + 1 → normOneVal r₀ = normOneVal r₁ + 1 →
    normOneVal p₀ ≠ normOneVal r₀ →
    normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)
      = sqSelect (normOneVal r₀ ^ e - normOneVal p₀ ^ e) lamP lamM
          * (normOneVal r₀ ^ e - normOneVal p₀ ^ e) ^ e
        - sqSelect (normOneVal r₁ ^ e - normOneVal p₁ ^ e) lamP lamM
          * (normOneVal r₁ ^ e - normOneVal p₁ ^ e) ^ e
end PeterfalviProblem


