-- Prove2me | Definitions.hex_29.hex_26.Def_V7_Guards
-- name    : V7_Guards
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:54:32.63855+00:00
-- url     : https://prove2.me/theorems/29266eca-aa12-4547-bc45-9523ba8b860c
-- title:
--   Guards
-- statement:
--   Definitions and structural lemmas for Guards, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Guards.lean

import Definitions.hex_8f.hex_db.Def_V7_PositiveModel
set_option autoImplicit true
namespace V7
noncomputable def BregmanRemainder (oracle : PairOracle d)
    (x y : Point d) : ℝ :=
  oracle.value x - oracle.value y - pairing (oracle.gradient y) (x - y)
noncomputable def UpperModelGuard (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) : Prop :=
  oracle.value y ≤ oracle.value x + pairing (oracle.gradient x) (y - x) +
    (M / 2) * (lpNorm p (y - x)) ^ (2 : ℕ)
noncomputable def GradientGuard (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) : Prop :=
  lpNorm (conjugateExponent p) (oracle.gradient y - oracle.gradient x) ≤
    M * lpNorm p (y - x)
noncomputable def CocoercivityGuard (p M : ℝ) (oracle : PairOracle d)
    (x y : Point d) : Prop :=
  BregmanRemainder oracle x y ≥
    (lpNorm (conjugateExponent p) (oracle.gradient x - oracle.gradient y)) ^
      (2 : ℕ) / (2 * M)
noncomputable def EuclideanInterpolationGuard (M : ℝ) (oracle : PairOracle d)
    (xi xj : Point d) : Prop :=
  oracle.value xi - oracle.value xj - pairing (oracle.gradient xj) (xi - xj) -
    (lpNorm 2 (oracle.gradient xi - oracle.gradient xj)) ^ (2 : ℕ) / (2 * M) ≥ 0
noncomputable def TerminalDescentGuard (M : ℝ) (oracle : PairOracle d)
    (u v : Point d) : Prop :=
  oracle.value v ≤ oracle.value u -
    (lpNorm 2 (oracle.gradient u)) ^ (2 : ℕ) / (2 * M)
inductive ObservableGuardKind where
  | upperModel | gradient | cocoercivity | interpolation | terminalDescent
  deriving DecidableEq
structure ObservableGuardFailure (d : ℕ) where
  kind : ObservableGuardKind
  x : Point d
  y : Point d
noncomputable def GuardFails (p M : ℝ) (oracle : PairOracle d)
    (w : ObservableGuardFailure d) : Prop :=
  match w.kind with
  | .upperModel => ¬ UpperModelGuard p M oracle w.x w.y
  | .gradient => ¬ GradientGuard p M oracle w.x w.y
  | .cocoercivity => ¬ CocoercivityGuard p M oracle w.x w.y
  | .interpolation => ¬ EuclideanInterpolationGuard M oracle w.x w.y
  | .terminalDescent => ¬ TerminalDescentGuard M oracle w.x w.y
end V7


