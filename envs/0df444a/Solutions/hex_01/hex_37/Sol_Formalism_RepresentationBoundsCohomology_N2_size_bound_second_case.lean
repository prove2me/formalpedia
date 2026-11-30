-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.size_bound_second_case
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T21:24:36.572153+00:00
-- url     : https://prove2.me/submissions/40d757fb-34a8-4212-a4a9-c4eb0259e79f

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_eb.hex_35.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_card
import Theorems.hex_af.hex_84.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_JSet_sum
import Theorems.hex_06.hex_c0.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_val_factorial_le_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Finset
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : StatSizeB := by
  intro ℓ _ M h H s jumps hs hMH hj
  unfold eWB eUB
  have h1 := Size.JSet_card M h jumps hj
  have h2 := Size.JSet_sum ℓ M h jumps hj
  have h3 := Size.val_factorial_le_self ℓ (2 * H)
  have h4 := Size.val_factorial_le_self ℓ M
  have h5 := Size.val_factorial_le_self ℓ (h + M)
  have hsum : ∑ j ∈ JSet jumps M, (s + padicValInt ℓ j) =
      (JSet jumps M).card * s + ∑ j ∈ JSet jumps M, padicValInt ℓ j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul]
  rw [hsum]
  have h6 : (JSet jumps M).card * s ≤ (h + 2 * M) * s := Nat.mul_le_mul_right s h1
  have h7 : (h + 2 * M) * s ≤ 2 * H * s := Nat.mul_le_mul_right s (by omega)
  have h8 : M * s ≤ H * s := Nat.mul_le_mul_right s (by omega)
  have h9 : H ≤ H * s := Nat.le_mul_of_pos_right H hs
  nlinarith
end Formalism.RepresentationBoundsCohomology.N2
