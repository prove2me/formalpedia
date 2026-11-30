-- Prove2me | Definitions.hex_bf.hex_80.Def_Submission_ThreeSum_TernaryColorPreludeResources_w3sum_ac885d1
-- name    : Submission_ThreeSum_TernaryColorPreludeResources_w3sum_ac885d1
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-03T12:56:30.54838+00:00
-- url     : https://prove2.me/theorems/bf80d0c8-4971-4ae2-81ca-004750652f7b
-- title:
--   Ternary Color Prelude Resources
-- statement:
--   Definitions and structural lemmas for Ternary Color Prelude Resources, from the weighted-cache deterministic 3SUM development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryColorPreludeResources.lean

import Definitions.hex_c5.hex_0e.Def_Submission_ThreeSum_LightTernaryColorPrelude
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
set_option autoImplicit false
namespace ThreeSum.TernaryColorPreludeResources
open Light LightTernaryColorPrelude LightColorParametersCosts StageBounds
open Filter
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000
def need (n U : ℕ) : Light.Need :=
  ⟨word n U,14*n+width n+20,2*width n+n+20⟩
noncomputable section
end
end ThreeSum.TernaryColorPreludeResources


