-- Prove2me | Definitions.hex_7f.hex_7f.Def_V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
-- name    : V7_Proofs_Stage3BelowTwoS3F_DualTrajectory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:12:33.312802+00:00
-- url     : https://prove2.me/theorems/7f7f07b8-51f7-563d-8715-c0cdf8df9efb
-- title:
--   Dual Trajectory
-- statement:
--   Definitions and structural lemmas for Dual Trajectory, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/DualTrajectory.lean

import Definitions.hex_ca.hex_35.Def_V7_Proofs_Stage3BelowTwoS3F_PrimalTrajectory
set_option autoImplicit true
namespace V7.Stage3BelowTwoS3F
mutual
  noncomputable def dualQ (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
      ℕ → Point d
    | 0 => 0
    | k + 1 =>
        dualQ p n oracle k -
          increment n (n - 1 - k) • belowMirrorMap p (dualR p n oracle k)
    termination_by k => k

  noncomputable def dualR (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
      ℕ → Point d
    | 0 => -(coeffB n n n) • oracle.gradient 0
    | k + 1 =>
        let qNext :=
          dualQ p n oracle k -
            increment n (n - 1 - k) • belowMirrorMap p (dualR p n oracle k)
        let G : VectorSeq d := fun i =>
          if hi : i < k + 1 then oracle.gradient (dualQ p n oracle i)
          else if i = k + 1 then oracle.gradient qNext else 0
        dualR p n oracle k -
          weightedSum (k + 2) (fun i => coeffB n (n - i) (n - 1 - k)) G
    termination_by k => k
end
noncomputable def dualTrace (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
    List (Observation d) :=
  (List.range (n + 1)).map fun k => oracle.observe (dualQ p n oracle k)
noncomputable def dualData (p : ℝ) (n : ℕ) (oracle : PairOracle d) :
    BelowDualData p d n where
  oracle := oracle
  u := weight n
  dw := increment n
  alpha := alpha n
  c := coeffC n
  b := coeffB n
  G := fun k => oracle.gradient (dualQ p n oracle k)
  q := dualQ p n oracle
  r := dualR p n oracle
  trace := dualTrace p n oracle
end V7.Stage3BelowTwoS3F


