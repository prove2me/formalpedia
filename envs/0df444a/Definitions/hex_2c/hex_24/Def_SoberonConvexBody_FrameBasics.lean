-- Prove2me | Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
-- name    : SoberonConvexBody_FrameBasics
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T23:01:47.498875+00:00
-- url     : https://prove2.me/theorems/2c242fac-44bb-51c2-93a9-e2796068691d
-- title:
--   Frame Basics
-- statement:
--   Definitions and structural lemmas for Frame Basics, from Arseniy Akopyan (akopjan/Grunbaum-counterexample; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Convex-body counterexample to Grünbaum's four-hyperplane mass-partition conjecture development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/Grunbaum-counterexample/blob/438da254d505b77d58461e35029b2bc6ebcf148e/SoberonConvexBody/FrameBasics.lean

import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_6d.hex_9a.Thm_SoberonConvexBody_Tensors_IsONFrame_norm_eq_one
attribute [local simp] SoberonConvexBody.Tensors.A_zero


set_option autoImplicit true
noncomputable section
namespace SoberonConvexBody
open scoped BigOperators
namespace Tensors
theorem IsONFrame.orthonormal {q : Fin 4 -> E4} (hq : IsONFrame q) :
    Orthonormal Real q := by
  constructor
  · exact hq.norm_eq_one
  · intro i j hij
    simpa [hij] using hq i j
def IsONFrame.toONBasis {q : Fin 4 -> E4} (hq : IsONFrame q) :
    OrthonormalBasis (Fin 4) Real E4 :=
  let b := basisOfOrthonormalOfCardEqFinrank hq.orthonormal (by simp [E4])
  b.toOrthonormalBasis (by
    simpa [b, coe_basisOfOrthonormalOfCardEqFinrank] using hq.orthonormal)
def IsONFrame.toIsometry {q : Fin 4 -> E4} (hq : IsONFrame q) :
    E4 ≃ₗᵢ[Real] E4 := hq.toONBasis.repr.symm
end Tensors
end SoberonConvexBody


