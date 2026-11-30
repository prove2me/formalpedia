-- Prove2me | Definitions.hex_6b.hex_b2.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
-- name    : V7_Proofs_Stage4AboveTwoFinalTrial_Trajectory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T10:56:16.613707+00:00
-- url     : https://prove2.me/theorems/6bb22d15-91e6-508e-a294-c9a62fa25166
-- title:
--   Trajectory
-- statement:
--   Definitions and structural lemmas for Trajectory, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoFinalTrial/Trajectory.lean

import Definitions.hex_e8.hex_a5.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Coefficients
set_option autoImplicit true
namespace V7.Stage4AboveTwoFinalTrial
noncomputable def delta (eps M D : ℝ) : ℝ := eps / (M * D)
noncomputable def etaF (p : ℝ) : ℝ := 1 / p
noncomputable def etaD (p eps M D : ℝ) : ℝ :=
  delta eps M D ^ conjugateExponent p / conjugateExponent p
noncomputable def nF (p eps M D : ℝ) : ℕ :=
  Nat.ceil ((aboveHp p / delta eps M D) ^ (p / (p + 2)))
noncomputable def nD (p eps M D : ℝ) : ℕ :=
  Nat.ceil ((aboveJp p / delta eps M D) ^ (p / (p + 2)))
structure PrimalState (d : ℕ) where
  s : Point d
  v : Point d
  x : Point d
noncomputable def primalState (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
    ℕ → PrimalState d
  | 0 => ⟨0, 0, 0⟩
  | k + 1 =>
      let old := primalState p eta n oracle k
      let sNext := old.s - increment p eta n k • oracle.gradient old.x
      let vNext := aboveMirrorMap p sNext
      let xNext :=
        (weight p eta n k / weight p eta n (k + 1)) • old.x +
        (increment p eta n (k + 1) / weight p eta n (k + 1)) • vNext +
        (increment p eta n k / weight p eta n (k + 1)) • (vNext - old.v)
      ⟨sNext, vNext, xNext⟩
noncomputable def primalTrace (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
    List (Observation d) :=
  (List.range (n + 1)).map fun k => oracle.observe (primalState p eta n oracle k).x
noncomputable def primalData (p eta : ℝ) (n : ℕ) (oracle : PairOracle d)
    (fstar : ℝ) : AbovePrimalPhaseData p d n where
  oracle := oracle
  fstar := fstar
  u := weight p eta n
  dw := increment p eta n
  alpha := alpha p eta n
  c := coeffC p eta n
  b := coeffB p eta n
  s := fun k => (primalState p eta n oracle k).s
  v := fun k => (primalState p eta n oracle k).v
  x := fun k => (primalState p eta n oracle k).x
  trace := primalTrace p eta n oracle
mutual
  noncomputable def dualQ (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
      ℕ → Point d
    | 0 => 0
    | k + 1 => dualQ p eta n oracle k -
        increment p eta n (n - 1 - k) • aboveMirrorMap p (dualR p eta n oracle k)
    termination_by k => k

  noncomputable def dualR (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
      ℕ → Point d
    | 0 => -(coeffB p eta n n n) • oracle.gradient 0
    | k + 1 =>
        let qNext := dualQ p eta n oracle k -
          increment p eta n (n - 1 - k) • aboveMirrorMap p (dualR p eta n oracle k)
        let G : VectorSeq d := fun i =>
          if hi : i < k + 1 then oracle.gradient (dualQ p eta n oracle i)
          else if i = k + 1 then oracle.gradient qNext else 0
        dualR p eta n oracle k - weightedSum (k + 2)
          (fun i => coeffB p eta n (n - i) (n - 1 - k)) G
    termination_by k => k
end
noncomputable def dualTrace (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
    List (Observation d) :=
  (List.range (n + 1)).map fun k => oracle.observe (dualQ p eta n oracle k)
noncomputable def dualData (p eta : ℝ) (n : ℕ) (oracle : PairOracle d) :
    AboveDualPhaseData p d n where
  oracle := oracle
  u := weight p eta n
  dw := increment p eta n
  alpha := alpha p eta n
  c := coeffC p eta n
  b := coeffB p eta n
  G := fun k => oracle.gradient (dualQ p eta n oracle k)
  r := dualR p eta n oracle
  q := dualQ p eta n oracle
  trace := dualTrace p eta n oracle
end V7.Stage4AboveTwoFinalTrial


