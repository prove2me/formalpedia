-- Prove2me | solution 3 for QEC.Coding.TannerLiftedProduct.lpsOriginalSpecialFibreFrobenius_app
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:23:22.217301+00:00
-- url     : https://prove2.me/submissions/b59393fa-d863-4601-8abd-6b79c2fd85fb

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold lpsOriginalSpecialFibreFrobenius; try unfold app; first | rfl | ring | abel | norm_num | simp_all | grind)
