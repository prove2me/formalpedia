-- Prove2me | Definitions.hex_da.hex_54.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
-- name    : V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_KernelAssembly
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:35:21.453312+00:00
-- url     : https://prove2.me/theorems/da54b136-a4d5-4848-9ae1-471082290efa
-- title:
--   Kernel Assembly
-- statement:
--   Definitions and structural lemmas for Kernel Assembly, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5A2Envelope/KernelAssembly.lean

import Definitions.hex_33.hex_47.Def_V7_Proofs_Stage5AboveTwoLowerS5A2Envelope_EnvelopeDerivative
set_option autoImplicit true
namespace V7.Stage5AboveTwoLowerS5A2Envelope
open Stage5AboveTwoLower
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower.S5AGlobalC2
open Stage5AboveTwoLowerResume
noncomputable def repairMpd (p : ℝ) (d : ℕ) : ℝ :=
  if p ≤ 3 * Real.log d then 5 * p
  else 15 * Real.exp (2 / 3) * Real.log d
noncomputable def dormantOracle (d : ℕ) : PairOracle d :=
  { value := fun _ ↦ 0, gradient := fun _ ↦ 0 }
noncomputable def repairKernelBase (p : ℝ) (d : ℕ) :
    SmoothingKernelData p d :=
  { phi := lowerKernelPhi (kernelR0 p d) (repairTheta p d)
    gradPhi := kernelGradientVector (kernelR0 p d) (repairTheta p d)
    hessian := kernelHessian (kernelR0 p d) (repairTheta p d)
    Mpd := repairMpd p d
    smooth := fun _ _ ↦ dormantOracle d }
noncomputable def repairSelectedOracle (p : ℝ) (d : ℕ)
    (chi : ℝ) (ell : Point d → ℝ) : PairOracle d :=
  { value := localSmoothingValue (repairKernelBase p d) chi ell
    gradient := selectedEnvelopeGradient (repairKernelBase p d) chi ell }
noncomputable def repairKernel (p : ℝ) (d : ℕ) :
    SmoothingKernelData p d :=
  { phi := lowerKernelPhi (kernelR0 p d) (repairTheta p d)
    gradPhi := kernelGradientVector (kernelR0 p d) (repairTheta p d)
    hessian := kernelHessian (kernelR0 p d) (repairTheta p d)
    Mpd := repairMpd p d
    smooth := repairSelectedOracle p d }
end V7.Stage5AboveTwoLowerS5A2Envelope


