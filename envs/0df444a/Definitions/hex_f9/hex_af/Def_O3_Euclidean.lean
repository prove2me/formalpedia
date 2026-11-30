-- Prove2me | Definitions.hex_f9.hex_af.Def_O3_Euclidean
-- name    : O3_Euclidean
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:10:38.555299+00:00
-- url     : https://prove2.me/theorems/f9af3eb1-4b1e-4cf1-bfff-75656dcd0141
-- title:
--   Euclidean
-- statement:
--   Definitions and structural lemmas for Euclidean, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Euclidean.lean

import Definitions.hex_e0.hex_87.Def_O3_Oracle
set_option autoImplicit true
namespace O3
noncomputable def euclideanWeight (A : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * A)) / 2
noncomputable def thetaStep (t : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * t ^ 2)) / 2
noncomputable def thetaZeroStep (t : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 8 * t ^ 2)) / 2
noncomputable def ogmgTheta (n : ℕ) : Fin (n + 1) → ℝ := fun i =>
  if _hlast : i.val = n then 1
  else if _hzero : i.val = 0 then
    thetaZeroStep (Nat.rec (motive := fun _ => ℝ) 1 (fun _ t => thetaStep t) (n - 1))
  else Nat.rec (motive := fun _ => ℝ) 1 (fun _ t => thetaStep t) (n - i.val)
noncomputable def ogmgThetaTail : ℕ → ℝ
  | 0 => 1
  | k + 1 => thetaStep (ogmgThetaTail k)
noncomputable def ogmgThetaZero (n : ℕ) : ℝ :=
  thetaZeroStep (ogmgThetaTail (n - 1))
def euclideanTrialCallBudget (m n : ℕ) : ℕ := 2 * m + n + 1
noncomputable def euclideanHorizon (kappa : ℝ) : ℕ :=
  Nat.ceil (2 * Real.sqrt kappa)
def euclideanPhaseTrace {d m : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin m → Vec d) : OracleTrace d :=
  (List.finRange m).flatMap fun i =>
    [oracle.observe (y i), oracle.observe (accelerated i)]
def finiteDataOGMGTrace {d n : ℕ} (oracle : PairOracle d)
    (newIterates : Fin n → Vec d) (terminalDescent : Vec d) : OracleTrace d :=
  (List.finRange n).map (fun i => oracle.observe (newIterates i)) ++
    [oracle.observe terminalDescent]
def euclideanTrialTrace {d m n : ℕ} (oracle : PairOracle d)
    (y accelerated : Fin m → Vec d) (newIterates : Fin n → Vec d)
    (terminalDescent : Vec d) : OracleTrace d :=
  euclideanPhaseTrace oracle y accelerated ++
    finiteDataOGMGTrace oracle newIterates terminalDescent
noncomputable def EuclideanGapScalarStatement : Prop :=
  ∀ (M D fGap A : ℝ) (m : ℕ),
    0 < M → 0 ≤ D → 1 ≤ m →
    A ≥ ((m : ℝ) + 1) ^ 2 / 4 →
    fGap ≤ M * D ^ 2 / (2 * A) →
    fGap ≤ 2 * M * D ^ 2 / ((m : ℝ) + 1) ^ 2
end O3


