-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.colomboP4
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:31.84471+00:00
-- url     : https://prove2.me/submissions/d6d19322-71f0-4b1f-83b2-a749bf781a67

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_2f.hex_13.Thm_ColomboGeneralK2_VandermondeKernel_colomboP4_of_weight_ne_zero
import Theorems.hex_07.hex_06.Thm_ColomboGeneralK2_VandermondeKernel_binomialWeight_ne_zero

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution [CharZero K] (m : Nat) (x : Fin (2 * m) → K) :
    ColomboGeneralK2.recursivePf m
        (fun i j ↦ (x j - x i) ^ (2 * m + 3)) =
      vandermondeProduct m x *
        (∏ t, binomialWeight (K := K) m t) *
          ColomboGeneralK2.pfFour
            (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x)
              (fun t ↦ (binomialWeight (K := K) m t)⁻¹) Finset.univ) := by
  exact colomboP4_of_weight_ne_zero m x (binomialWeight_ne_zero m)
end ColomboGeneralK2.VandermondeKernel
