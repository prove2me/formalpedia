-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsCuspDifferential_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:59:03.294538+00:00
-- url     : https://prove2.me/submissions/c51f7a65-5a8e-4e1d-be7f-d4de87c66837

import Definitions.hex_db.hex_12.Def_QEC_Coding_ExpanderCodes_LPSHeckeCoefficients
import Mathlib.Analysis.Normed.Operator.Mul
import Definitions.hex_35.hex_f5.Def_QEC_Coding_ExpanderCodes_LPSCuspDifferential
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
open Complex
open scoped MatrixGroups UpperHalfPlane ModularForm Manifold
noncomputable section
theorem solution (N : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (τ : ℍ) (v : ℂ) : lpsCuspDifferential N f τ v = f τ*v := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
