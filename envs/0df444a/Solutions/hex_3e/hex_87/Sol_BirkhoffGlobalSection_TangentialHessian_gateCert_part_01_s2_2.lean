-- Prove2me | solution 2 for BirkhoffGlobalSection.TangentialHessian.gateCert_part_01_s2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:30.542689+00:00
-- url     : https://prove2.me/submissions/5e737bb0-2f51-4bd0-82cf-182001ac098d

import Definitions.hex_2d.hex_55.Def_BirkhoffGlobalSection_FiberGateCertificate
open BirkhoffGlobalSection.TangentialHessian.Checker BirkhoffGlobalSection.TangentialHessian.Checker.GateTM
  BirkhoffGlobalSection.TangentialHessian.Checker.GateAsm BirkhoffGlobalSection.TangentialHessian.Checker.GateCertData
set_option maxRecDepth 200000
set_option maxHeartbeats 0
open BirkhoffGlobalSection
theorem solution :
    (checkTree GQ.enc (gateCert gt_tree) gtc_18 (lowerHalf (upperHalf (upperHalf (lowerHalf (upperHalf (lowerHalf (lowerHalf rootBox 0) 1) 1) 0) 1) 2) 2) = true) ∧
    (checkTree GQ.enc (gateCert gt_tree) gtc_19 (lowerHalf (upperHalf (upperHalf (upperHalf (lowerHalf (upperHalf (lowerHalf (lowerHalf rootBox 0) 1) 1) 0) 1) 2) 2) 0) = true) ∧
    (checkTree GQ.enc (gateCert gt_tree) gtc_20 (upperHalf (upperHalf (upperHalf (upperHalf (lowerHalf (upperHalf (lowerHalf (lowerHalf rootBox 0) 1) 1) 0) 1) 2) 2) 0) = true) := by
  first | rfl | decide
