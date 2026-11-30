-- Prove2me | Definitions.hex_20.hex_4f.Def_Submission_Weighted_Global_LightTernaryFastProgramProof
-- name    : Submission_Weighted_Global_LightTernaryFastProgramProof
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T17:40:57.877728+00:00
-- url     : https://prove2.me/theorems/204f9a76-6f17-4cb8-bc09-c8cc4f064426
-- title:
--   Light Ternary Fast Program Proof
-- statement:
--   Definitions and structural lemmas for Light Ternary Fast Program Proof, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/LightTernaryFastProgramProof.lean

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_de.hex_38.Def_Submission_Weighted_Global_LightTernaryFastProgram
import Definitions.hex_20.hex_c1.Def_Submission_Weighted_Global_TernaryGlobalPreludeTime
set_option autoImplicit false
noncomputable section
namespace ThreeSum.LightWeightedGlobalFastProgramProof
open Light LightWeightedGlobalFastProgram LightWeightedGlobalGlobalPrelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
def scanFree (M b p K κ n free : ℕ) : ℕ :=
  finish free (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
    (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ))
def Receipt (M b p K κ n free c : ℕ) [Fact p.Prime] (μ ν : ℕ→ℤ) : Prop :=
  Irreducible (TernaryExtensionEncoding.monicOfCode (p:=p)
    (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) c) ∧
  Seg ν free (header n (n^κ) (LightWeightedGlobalDimensions.r M n)
    (LightWeightedGlobalDimensions.J M b n (n^κ)) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
    (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) free c) ∧
  Seg ν (params free) (LightScales.values n) ∧
  LightWeightedGlobalGlobalPreludeProof.Menu ν (backend free) (LightWeightedGlobalDimensions.dim M b p K n (n^κ)) p
    (p^(LightWeightedGlobalDimensions.dim M b p K n (n^κ))) (LightWeightedGlobalDimensions.J M b n (n^κ)) c ∧
  Kept μ ν free
def time (M b p K κ colorTime n : ℕ) : ℕ :=
  WeightedGlobalGlobalPreludeTime.uniformTime M b p K κ n+LightColorScanHost.time colorTime n+1000
end ThreeSum.LightWeightedGlobalFastProgramProof


