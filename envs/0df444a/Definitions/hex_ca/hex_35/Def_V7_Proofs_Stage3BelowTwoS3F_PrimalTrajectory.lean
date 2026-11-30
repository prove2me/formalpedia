-- Prove2me | Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
-- name    : V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:10:09.782227+00:00
-- url     : https://prove2.me/theorems/ca35db87-142e-475b-8c83-83dc3eeecf8a
-- title:
--   Primal Trajectory
-- statement:
--   Definitions and structural lemmas for Primal Trajectory, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/PrimalTrajectory.lean

import Definitions.hex_d1.hex_99.Def_V7_Proofs_Stage3BelowTwoS3F_Coefficients
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
structure PrimalState (d : ℕ) where
  s : Point d
  v : Point d
  x : Point d
noncomputable def primalState (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
    ℕ → PrimalState d
  | 0 => ⟨0, 0, 0⟩
  | k + 1 =>
      let old := primalState p n oracle k
      let sNext := old.s - increment n k • oracle.gradient old.x
      let vNext := belowMirrorMap p sNext
      let xNext :=
        (weight n k / weight n (k + 1)) • old.x +
        (increment n (k + 1) / weight n (k + 1)) • vNext +
        (increment n k / weight n (k + 1)) • (vNext - old.v)
      ⟨sNext, vNext, xNext⟩
noncomputable def primalTrace (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
    List (Observation d) :=
  (List.range (n + 1)).map fun k => oracle.observe (primalState p n oracle k).x
noncomputable def primalData (p : ℝ) (n : ℕ) (oracle : PairOracle d)
    (z : Point d) (fstar : ℝ) : BelowPrimalData p d n where
  oracle := oracle
  z := z
  fstar := fstar
  u := weight n
  dw := increment n
  s := fun k => (primalState p n oracle k).s
  v := fun k => (primalState p n oracle k).v
  x := fun k => (primalState p n oracle k).x
  trace := primalTrace p n oracle
end V7.Stage3BelowTwoS3F


