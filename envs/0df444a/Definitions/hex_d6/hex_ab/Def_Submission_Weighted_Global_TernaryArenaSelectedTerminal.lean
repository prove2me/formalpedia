-- Prove2me | Definitions.hex_d6.hex_ab.Def_Submission_Weighted_Global_TernaryArenaSelectedTerminal
-- name    : Submission_Weighted_Global_TernaryArenaSelectedTerminal
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T22:39:21.61222+00:00
-- url     : https://prove2.me/theorems/d6abde26-a07e-416f-bb8e-3453616ec2b0
-- title:
--   Ternary Arena Selected Terminal
-- statement:
--   Definitions and structural lemmas for Ternary Arena Selected Terminal, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryArenaSelectedTerminal.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_b9.hex_9f.Def_Submission_Weighted_Global_TernaryArenaSelectedBudgets
import Definitions.hex_00.hex_f5.Def_Submission_Weighted_Global_TernaryArenaCompactSupport
import Definitions.hex_df.hex_65.Def_Submission_Weighted_Global_TernaryPairedBudgetCollision
import Theorems.hex_08.hex_0f.Thm_ThreeSum_LightTernaryCountFrontend_row
import Theorems.hex_32.hex_39.Thm_ThreeSum_LightWeightedCountFrontend_row
attribute [local simp] ThreeSum.LightTernaryCountFrontend.row
attribute [local simp] ThreeSum.LightWeightedCountFrontend.row


set_option autoImplicit false
noncomputable section
namespace ThreeSum.WeightedGlobalArenaSelectedTerminal
open TernaryJointType WeightedGlobalLocalParameters WeightedGlobalCoverGoodMaps
open WeightedGlobalArenaSourceSetup WeightedGlobalArenaSeedCandidate WeightedGlobalArenaSeedData
open WeightedGlobalArenaBudgetExistence WeightedGlobalArenaSelectedBudgets
set_option maxHeartbeats 5000000
variable {p m F : ℕ} [Fact p.Prime]
def hashMap (A : Inputs) (s : State (p := p) A) (r : ℕ) :
    (Fin (A.J+2)→ZMod p)→ₗ[ZMod p] (Fin r→ZMod p) :=
  LinearMap.pi (fun j => s.row j.val)
def input (I : Input) (A : Inputs) (s : State (p := p) A) (L R O : ℕ→ℕ→ℤ) (r : ℕ) : Input :=
  WeightedGlobalArenaPrefixGroups.input I (fun i t => L i t.val) (fun i t => R i t.val) s.row
    (root s.row (fun i t => O i t.val)) r
variable (maps : Fin F→Weight m p) (τ cap : ℕ) (Q : WeightedGlobalGoodOutputCatalog.Output m)
    (I : Input) (A : Inputs) (K n U0 : ℕ) (L R O : ℕ→ℕ→ℤ) (r : ℕ) (s : State (p := p) A)
end ThreeSum.WeightedGlobalArenaSelectedTerminal


