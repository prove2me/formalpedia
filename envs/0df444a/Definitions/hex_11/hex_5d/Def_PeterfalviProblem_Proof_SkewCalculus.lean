-- Prove2me | Definitions.hex_11.hex_5d.Def_PeterfalviProblem_Proof_SkewCalculus
-- name    : PeterfalviProblem_Proof_SkewCalculus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T07:34:44.566275+00:00
-- url     : https://prove2.me/theorems/115dd935-85b7-5127-bbd1-4f3f00ca8ce1
-- title:
--   Skew Calculus
-- statement:
--   Definitions and structural lemmas for Skew Calculus, from Yawara Ishida (yawara/peterfalvi-problem; see pinned Apache-2.0 LICENSE and source headers)'s pinned Resolution of Péterfalvi problem for p = 3 and SL(2, 2^q) witness for p = 2 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Proof/SkewCalculus.lean

import Definitions.hex_18.hex_53.Def_PeterfalviProblem_Proof_PairComposition
set_option autoImplicit false
namespace PeterfalviProblem
section SkewCalculus
variable {p q : ℕ} [Fact p.Prime] {G : Type*} [Group G]
def SkewPair (data : Witness p q G) (e : ℕ) (A B X Y : GaloisField p q) : Prop :=
  ∀ w : GaloisField p q, IsSquare w → w ≠ 0 →
    layerFieldHom data 0 (Multiplicative.ofAdd (A * w)) *
        layerFieldHom data 1 (Multiplicative.ofAdd (X * w ^ e)) *
        (layerFieldHom data 0 (Multiplicative.ofAdd (B * w)))⁻¹
      = layerFieldHom data 1 (Multiplicative.ofAdd (Y * w ^ e))
namespace SkewPair
variable {data : Witness p q G} {e : ℕ}
end SkewPair
def FrobFam (data : Witness p q G) (e : ℕ) (A B X Y : GaloisField p q) : Prop :=
  ∀ j : ℕ, SkewPair data e (A ^ p ^ j) (B ^ p ^ j) (X ^ p ^ j) (Y ^ p ^ j)
namespace FrobFam
variable {data : Witness p q G} {e : ℕ}
end FrobFam
noncomputable def legWeight (Kp Kr : GaloisField p q) : Bool → GaloisField p q
  | true => Kp
  | false => -Kr
end SkewCalculus
end PeterfalviProblem


