-- Prove2me | solution 1 for ContinuousBilinForm.ofMatrix_toMatrix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:52:07.279291+00:00
-- url     : https://prove2.me/submissions/7dbd0146-dd3a-4bfa-847c-4415f7af145c

import Theorems.hex_d5.hex_2c.Thm_ContinuousBilinForm_ofMatrix_basis
import Theorems.hex_41.hex_5f.Thm_ContinuousBilinForm_toMatrix_apply
import Theorems.hex_9c.hex_18.Thm_ContinuousBilinForm_toMatrix_ofMatrix
import Theorems.hex_33.hex_de.Thm_EuclideanSpace_real_inner_eq
import Theorems.hex_9f.hex_ed.Thm_LinearIsometryEquiv_coe_coe_eq_coe
import Theorems.hex_67.hex_7f.Thm_LinearMap_mkContinuous_u2082_OfFiniteDimensional_apply_p2m_f8609f8d1c09
import Theorems.hex_d6.hex_b3.Thm_Matrix_PosSemidef_nonneg_apply_self
import Theorems.hex_49.hex_bc.Thm_OrthonormalBasis_inner_eq
import Theorems.hex_e6.hex_c4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_left
import Theorems.hex_24.hex_b4.Thm_OrthonormalBasis_norm_sq_eq_sum_sq_inner_right
import Theorems.hex_8b.hex_d2.Thm_inner_toDual_symm_eq_self
import Definitions.hex_15.hex_c9.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F002
import Definitions.hex_4e.hex_1b.Def_BrownianMotion_Auxiliary_ContinuousBilinForm_F003


/-!
# Continuous bilinear forms
-/


open Module
open scoped Matrix

open ContinuousBilinForm

variable {𝕜 E n : Type*} [NormedAddCommGroup E]



variable [RCLike 𝕜] [NormedSpace 𝕜 E]

variable (f : ContinuousBilinForm 𝕜 E) (b : Basis n 𝕜 E)

section IsSymm

variable {f}

variable (f)

end IsSymm



variable [Fintype n] [DecidableEq n]

section toMatrix

end toMatrix



variable (M : Matrix n n 𝕜) (b : Basis n 𝕜 E)

theorem solution : (ofMatrix M b).toMatrix b = M := by
  ext i j
  rw [toMatrix_apply, ofMatrix_basis]
