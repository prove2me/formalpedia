-- Prove2me | solution 2 for QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreFrobenius_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:36:48.72449+00:00
-- url     : https://prove2.me/submissions/f023cb8c-cc21-4f90-bb9a-31eb06da2b40

import Definitions.hex_a7.hex_d9.Def_QEC_Coding_AlgebraicGeometry_Schemes_AbsoluteFrobenius
import Definitions.hex_fc.hex_0a.Def_QEC_Coding_ExpanderCodes_LPSOriginalIntegerProperModel
import Definitions.hex_0a.hex_71.Def_QEC_Coding_ExpanderCodes_LPSOriginalSpecialFibreFrobenius
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open QEC QEC.Coding QEC.Coding.TannerLiftedProduct
noncomputable section
open QEC.Coding.AlgebraicGeometry.SchemeFrobenius
variable (p : ℕ) [Fact p.Prime] (N : ℕ) (hN : 0<N)
theorem solution (U : (lpsOriginalSpecialFibre p N hN).Opens)
    (s : Γ(lpsOriginalSpecialFibre p N hN, U)) :
    (lpsOriginalSpecialFibreFrobenius p N hN).app U s = s^p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
