-- Prove2me | Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:33:54.010632+00:00
-- url     : https://prove2.me/theorems/3347838f-381d-43c6-b9fd-85d7f6a5cf3e
-- title:
--   Envelope Derivative
-- statement:
--   Definitions and structural lemmas for Envelope Derivative, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/EnvelopeDerivative.lean

import Definitions.hex_42.hex_81.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_DimensionControl
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Asymptotics
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
noncomputable def selectedDisplacement (kernel : SmoothingKernelData p d)
    (chi : ℝ) (ell : Point d → ℝ) (x : Point d) : Point d :=
  by
    classical
    exact if h : ∃ v : Point d,
        IsInfimalMinimizer kernel chi ell x v ∧
          lpNorm p v ≤ chi - chi / 4 then Classical.choose h else 0
noncomputable def selectedEnvelopeGradient
    (kernel : SmoothingKernelData p d) (chi : ℝ)
    (ell : Point d → ℝ) (x : Point d) : Point d :=
  -kernel.gradPhi ((1 / chi) • selectedDisplacement kernel chi ell x)
end V7.Stage5AboveTwoLowerS5A2Envelope


