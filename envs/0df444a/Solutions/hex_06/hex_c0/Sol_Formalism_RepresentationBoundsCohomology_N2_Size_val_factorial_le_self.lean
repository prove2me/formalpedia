-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.Size.val_factorial_le_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T19:38:58.247803+00:00
-- url     : https://prove2.me/submissions/65cdc079-aa9e-49f1-817e-e066d764f48b

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Theorems.hex_bd.hex_22.Thm_Formalism_RepresentationBoundsCohomology_N2_Size_legendre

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
theorem _root_.solution (n : ℕ) : padicValNat ℓ n.factorial ≤ n := by
  have h2 := (Fact.out : ℓ.Prime).two_le
  exact le_trans (Nat.le_mul_of_pos_left _ (by omega)) (legendre ℓ n)
end Formalism.RepresentationBoundsCohomology.N2.Size
