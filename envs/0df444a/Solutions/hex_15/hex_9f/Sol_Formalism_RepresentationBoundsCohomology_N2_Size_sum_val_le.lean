-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.sum_val_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T19:53:25.370967+00:00
-- url     : https://prove2.me/submissions/d7d3ee88-8e47-4389-8f84-df2f40221aae

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_8f.hex_be.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_sum_val_half

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.N2.Size
open Finset
variable (ℓ : ℕ) [Fact ℓ.Prime]
namespace Formalism.RepresentationBoundsCohomology.N2.Size
theorem _root_.solution (a b : ℕ) (T : Finset ℤ) (hT : T ⊆ Icc (-(a : ℤ)) b) :
    (∑ j ∈ T, padicValInt ℓ j) ≤ padicValNat ℓ a.factorial + padicValNat ℓ b.factorial := by
  rw [← Finset.sum_filter_add_sum_filter_not T (fun j => j < 0)]
  apply add_le_add
  · apply sum_val_half ℓ a
    · intro j hj
      rw [Finset.mem_filter] at hj
      have h1 := Finset.mem_Icc.1 (hT hj.1)
      omega
    · left
      intro j hj
      exact (Finset.mem_filter.1 hj).2
  · apply sum_val_half ℓ b
    · intro j hj
      rw [Finset.mem_filter] at hj
      have h1 := Finset.mem_Icc.1 (hT hj.1)
      omega
    · right
      intro j hj
      have h1 := (Finset.mem_filter.1 hj).2
      omega
end Formalism.RepresentationBoundsCohomology.N2.Size
