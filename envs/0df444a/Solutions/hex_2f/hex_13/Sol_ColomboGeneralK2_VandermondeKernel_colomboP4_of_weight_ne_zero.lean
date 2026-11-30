-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.colomboP4_of_weight_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:25:24.972259+00:00
-- url     : https://prove2.me/submissions/ffd113c7-5c81-429f-9be1-bf07d493ccc6

import Definitions.hex_3d.hex_d1.Def_ColomboGeneralK2_P4Complement
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Definitions.hex_ba.hex_a9.Def_ColomboGeneralK2_ColomboP4
import Theorems.hex_f7.hex_08.Thm_ColomboGeneralK2_VandermondeKernel_p4_raw_of_weight_ne_zero
import Theorems.hex_31.hex_db.Thm_ColomboGeneralK2_VandermondeKernel_pullbackFinset_Xpair_binomialWeight


set_option autoImplicit true
open scoped BigOperators
open Finset Matrix
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K)
    (hw : ∀ t, binomialWeight (K := K) m t ≠ 0) :
    ColomboGeneralK2.recursivePf m
        (fun i j ↦ (x j - x i) ^ (2 * m + 3)) =
      vandermondeProduct m x *
        (∏ t, binomialWeight (K := K) m t) *
          ColomboGeneralK2.pfFour
            (ColomboGeneralK2.pullbackFinset (m := 2) (rawYpair m x)
              (fun t ↦ (binomialWeight (K := K) m t)⁻¹) Finset.univ) := by
  rw [← pullbackFinset_Xpair_binomialWeight m x]
  exact p4_raw_of_weight_ne_zero m x (binomialWeight m) hw
end ColomboGeneralK2.VandermondeKernel
