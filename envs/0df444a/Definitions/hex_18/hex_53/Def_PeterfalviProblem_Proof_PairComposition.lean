-- Prove2me | Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
-- name    : PeterfalviProblem_Proof_PairComposition
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:34:22.424928+00:00
-- url     : https://prove2.me/theorems/18537dd7-c4ae-4588-98ce-7d47b76532fe
-- title:
--   Pair Composition
-- statement:
--   Definitions and structural lemmas for Pair Composition, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/PairComposition.lean

import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
import Definitions.hex_a8.hex_fa.Def_PeterfalviProblem_Proof_CommutingSubgroup
set_option autoImplicit false
namespace PeterfalviProblem
section PairComposition
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
def CollisionPair (p q e : ℕ) [Fact p.Prime] (S S' : GaloisField p q) : Prop :=
  ∃ p₀ p₁ r₀ r₁ d₀ : normOneUnits p q,
    normOneVal p₀ = normOneVal p₁ + 1 ∧ normOneVal r₀ = normOneVal r₁ + 1 ∧
    normOneVal p₀ ^ e - normOneVal p₁ ^ e = normOneVal r₀ ^ e - normOneVal r₁ ^ e ∧
    normOneVal d₀ = normOneVal r₀ ^ e - normOneVal p₀ ^ e ∧
    S = (normOneVal p₁ ^ (e * e) - normOneVal p₀ ^ (e * e)) *
        normOneVal (d₀⁻¹ ^ (e * e)) ^ (e * e) ∧
    S' = (normOneVal r₁ ^ (e * e) - normOneVal r₀ ^ (e * e)) *
        normOneVal (d₀⁻¹ ^ (e * e)) ^ (e * e)
def ConjPair (data : Witness p q G) (e : ℕ) (s s' : GaloisField p q) : Prop :=
  ∀ v : GaloisField p q, IsSquare v → v ≠ 0 →
    layerFieldHom data 0 (Multiplicative.ofAdd v) *
        layerFieldHom data 1 (Multiplicative.ofAdd (s * v ^ e)) *
        (layerFieldHom data 0 (Multiplicative.ofAdd v))⁻¹
      = layerFieldHom data 1 (Multiplicative.ofAdd (s' * v ^ e))
namespace ConjPair
variable {data : Witness p q G} {e : ℕ}
end ConjPair
end PairComposition
end PeterfalviProblem


