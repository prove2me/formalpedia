-- Prove2me | solution 2 for QEC.Coding.BalancedProduct.Cyclic.liftedProductData_B_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:17.349012+00:00
-- url     : https://prove2.me/submissions/7feb7523-bc94-4d69-bc40-3ca11834fdcf

import Mathlib
import Definitions.hex_ad.hex_90.Def_QEC_Coding_ExpanderCodes_LiftedProduct
import Definitions.hex_af.hex_94.Def_QEC_Coding_BalancedProduct_Cyclic
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.BalancedProduct QEC.Coding.BalancedProduct.Cyclic
universe u v
theorem solution
    {G : Type u} {aRow aCol : Type v} [Group G]
    (A : Matrix aRow aCol (MonoidAlgebra (ZMod 2) G)) (x : G)
    (r c : Unit) :
    (liftedProductData A x).B r c = cyclicBoundaryElement x := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold liftedProductData; try unfold cyclicBoundaryElement; first | rfl | simp_all | ring | omega | grind | aesop)
