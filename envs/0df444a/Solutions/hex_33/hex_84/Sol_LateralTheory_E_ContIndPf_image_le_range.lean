-- Prove2me | solution 1 for LateralTheory.E.ContIndPf.image_le_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T19:55:07.028178+00:00
-- url     : https://prove2.me/submissions/819713ad-da98-427f-8ad5-489ecc8f8652

import Definitions.hex_95.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_ContPf
import Definitions.hex_b1.hex_38.Def_Development_EtaleCohomology_EtaleSheaves_ContIndPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.ContIndPf
variable {X : Scheme.{0}}
namespace LateralTheory.E.ContIndPf
theorem _root_.solution {Y : Scheme.{0}} (f : Y ⟶ X) [IsOpenImmersion f] (A : Y.Opens) : f ''ᵁ A ≤ f.opensRange := by
  rw [← Scheme.Hom.image_top_eq_opensRange]
  exact (f.image_le_image_iff _ _).2 le_top
end LateralTheory.E.ContIndPf
