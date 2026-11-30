-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.det_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:14:06.019512+00:00
-- url     : https://prove2.me/submissions/ed53b5c5-407a-49e9-a0a7-6cd598317fe7

import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
import Definitions.hex_af.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InvariantSectionsRingChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {O₁ K₁ O₂ K₂ : Type} [CommRing O₁] [Field K₁] [Algebra O₁ K₁] [CommRing O₂] [Field K₂] [Algebra O₂ K₂]
  (J : Iso2 O₁ K₁ O₂ K₂)
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (k : ℕ) (g : Matrix (Fin k) (Fin k) K₁) : (g.map J.φF).det = J.φF g.det :=
  (RingHom.map_det (J.φF : K₁ →+* K₂) g).symm
end Formalism.MainNotions.flipOneThree.Pf
