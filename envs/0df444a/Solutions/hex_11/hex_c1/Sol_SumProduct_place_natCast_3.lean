-- Prove2me | solution 3 for SumProduct.place_natCast
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:37:30.974481+00:00
-- url     : https://prove2.me/submissions/4aea4534-9286-484a-ab69-abd42b786f78

import Definitions.hex_d6.hex_bd.Def_SumProduct_Boxes
import Definitions.hex_e1.hex_b5.Def_SumProduct_GoldenRatio
import Definitions.hex_65.hex_0c.Def_SumProduct_UnitSeparation
import Definitions.hex_2f.hex_af.Def_SumProduct_Martinet
import Definitions.hex_0b.hex_ee.Def_SumProduct_AdditiveCount
import Definitions.hex_99.hex_51.Def_SumProduct_MultiplicativeCount
import Definitions.hex_e6.hex_ca.Def_SumProduct_RegulatorBound
import Definitions.hex_f7.hex_c7.Def_SumProduct_Construction
set_option autoImplicit true
open scoped NumberField
open Pointwise
open SumProduct
theorem solution {K : Type*} [Field K] [NumberField K]
    (w : NumberField.InfinitePlace K) (n : ℕ) : w (n : K) = n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
