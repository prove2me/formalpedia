-- Prove2me | Definitions.hex_6e.hex_3f.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelCocoercivity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:29:01.770973+00:00
-- url     : https://prove2.me/theorems/6e3fd88b-4325-5e30-8943-27b8e48047a1
-- title:
--   Kernel Cocoercivity
-- statement:
--   Definitions and structural lemmas for Kernel Cocoercivity, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelCocoercivity.lean

import Definitions.hex_c9.hex_80.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelHessianStructure
import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
set_option autoImplicit true
open scoped Interval
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AGlobalC2
end V7.Stage5AboveTwoLowerS5A2Envelope


