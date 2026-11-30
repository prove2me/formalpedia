-- Prove2me | Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
-- name    : V7_Proofs_Stage5AboveTwoLower_LocalityBridge
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T14:58:11.591796+00:00
-- url     : https://prove2.me/theorems/1112c11f-0316-5470-8c0d-d25536467996
-- title:
--   Locality Bridge
-- statement:
--   Definitions and structural lemmas for Locality Bridge, from Yuning Yang (yuningyang19/parameter_free_gradient_p; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Parameter-free gradient minimization in l_p geometry development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLower/LocalityBridge.lean

import Definitions.hex_8d.hex_89.Def_V7_LowerBoundStatements
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower
def LocalSmoothingNeighborhoodStability (kernel : SmoothingKernelData p d) : Prop :=
  ∀ (chi : ℝ), 0 < chi → ∀ ell₁ ell₂ : Point d → ℝ,
    O3.IsConvexObjective ell₁ → IsOneLipschitz p ell₁ →
    O3.IsConvexObjective ell₂ → IsOneLipschitz p ell₂ →
    ∀ x, (∀ v, lpNorm p v ≤ chi → ell₁ (x + v) = ell₂ (x + v)) →
      (kernel.smooth chi ell₁).value =ᶠ[nhds x]
        (kernel.smooth chi ell₂).value
def SmoothingCoordinateGradientCore (kernel : SmoothingKernelData p d) : Prop :=
  ∀ (chi : ℝ), 0 < chi → ∀ ell : Point d → ℝ,
    O3.IsConvexObjective ell → IsOneLipschitz p ell →
      O3.IsCoordinateGradient (kernel.smooth chi ell).value
        (kernel.smooth chi ell).gradient
end V7.Stage5AboveTwoLower


