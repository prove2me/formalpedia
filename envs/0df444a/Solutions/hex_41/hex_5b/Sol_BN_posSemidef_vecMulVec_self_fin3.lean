-- Prove2me | solution 1 for BN.posSemidef_vecMulVec_self_fin3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:47:22.595021+00:00
-- url     : https://prove2.me/submissions/a7055cbd-8848-4a22-9ddc-24c93999aa64

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Definitions.hex_e6.hex_26.Def_BN_Kernel_Data
import Theorems.hex_43.hex_da.Thm_BN_isHermitian_vecMulVec_self
import Theorems.hex_f9.hex_cf.Thm_BN_dotProduct_mulVec_vecMulVec_self

set_option autoImplicit true
open BN
open Matrix
open scoped Matrix
noncomputable section
namespace BN
theorem _root_.solution (w : Fin 3 → ℝ) :
    (vecMulVec w w).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self w) fun x ↦ ?_
  simpa [show star x = x from funext fun _ ↦ star_trivial _,
    dotProduct_mulVec_vecMulVec_self] using sq_nonneg (w ⬝ᵥ x)
end BN
