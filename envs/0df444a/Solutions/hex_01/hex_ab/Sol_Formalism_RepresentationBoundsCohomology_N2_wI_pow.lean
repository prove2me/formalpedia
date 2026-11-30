-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.wI_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T20:20:32.238913+00:00
-- url     : https://prove2.me/submissions/a0defd08-4797-4457-b809-7e537092c6d7

import Definitions.hex_ab.hex_37.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueQuotientHolds
import Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
import Theorems.hex_73.hex_d9.Thm_Formalism_RepresentationBoundsCohomology_N2_wI_mul
import Theorems.hex_64.hex_25.Thm_Formalism_RepresentationBoundsCohomology_N2_wI_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
variable {A : Type} [CommRing A]
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution (L Q : A) (W : ℕ) {e : ℕ} {z : A} (hz : z ∈ wI L Q W e) (n : ℕ) :
    z ^ n ∈ wI L Q W (n * e) := by
  induction n with
  | zero => simpa using wI_zero L Q W 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact wI_mul L Q W ih hz
end Formalism.RepresentationBoundsCohomology.N2
