-- Prove2me | Definitions.hex_8f.hex_db.Def_V7_PositiveModel
-- name    : V7_PositiveModel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:53:49.123916+00:00
-- url     : https://prove2.me/theorems/8fdbed5f-69e9-4405-ab01-583adf3907ab
-- title:
--   Positive Model
-- statement:
--   Definitions and structural lemmas for Positive Model, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/PositiveModel.lean

import Definitions.hex_9e.hex_04.Def_V7_Foundation
set_option autoImplicit true
namespace V7
def IsCoordinateGradient (oracle : PairOracle d) : Prop :=
  O3.IsCoordinateGradient oracle.value oracle.gradient
def MinimizerSet (oracle : PairOracle d) : Set (Point d) :=
  O3.MinimizerSet oracle.value
noncomputable def minimizerDistance (p : ℝ) (oracle : PairOracle d)
    (x0 : Point d) : ℝ :=
  O3.minimizerDistance p oracle.value x0
def IsLpSmooth (p L : ℝ) (oracle : PairOracle d) : Prop :=
  O3.IsLpSmooth p (conjugateExponent p) L oracle.gradient
structure PositiveInstance (p : ℝ) (d : ℕ) (x0 : Point d) where
  oracle : PairOracle d
  L : ℝ
  L_pos : 0 < L
  coordinateGradient : IsCoordinateGradient oracle
  convex : O3.IsConvexObjective oracle.value
  minimizerNonempty : (MinimizerSet oracle).Nonempty
  smooth : IsLpSmooth p L oracle
noncomputable def PositiveInstance.R (inst : PositiveInstance p d x0) : ℝ :=
  minimizerDistance p inst.oracle x0
noncomputable def PositiveInstance.fstar (inst : PositiveInstance p d x0) : ℝ :=
  sInf (inst.oracle.value '' MinimizerSet inst.oracle)
noncomputable def conditionNumber (inst : PositiveInstance p d x0) (eps : ℝ) : ℝ :=
  inst.L * inst.R / eps
noncomputable def conditionBar (inst : PositiveInstance p d x0) (eps : ℝ) : ℝ :=
  max 1 (conditionNumber inst eps)
def PositiveStandingAssumptions (input : MethodInput d)
    (inst : PositiveInstance input.p d input.x0) : Prop :=
  1 < input.p ∧ 0 < input.eps ∧ SecantInitialization input inst.oracle
end V7


