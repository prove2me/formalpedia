-- Prove2me | solution 1 for GlobalTheory.BSP.TopBasis.eq_zero_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:33:52.469116+00:00
-- url     : https://prove2.me/submissions/3a0dadd3-3dc0-442f-9f17-a8323678e282

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_c4.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DeltaStructureOfWittLengthTwoSection
import Definitions.hex_83.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Imports
import Definitions.hex_5c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RegularAndBoundedTorsionOfAdicTopologicalBasis
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP
variable {A Q : Type} [CommRing A] [CommRing Q] {i : A →+* Q} {J : Ideal A} {ι : Type}
namespace GlobalTheory.BSP
namespace TopBasis
theorem _root_.solution (B : TopBasis i J ι) {x : Q} (h : ∀ n : ℕ, x ∈ (J ^ n).map i) :
    x = 0 := by
  have := B.complete
  refine IsHausdorff.haus (I := J.map i) this.toIsHausdorff x fun n => ?_
  rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]
  exact h n
end TopBasis
end GlobalTheory.BSP
