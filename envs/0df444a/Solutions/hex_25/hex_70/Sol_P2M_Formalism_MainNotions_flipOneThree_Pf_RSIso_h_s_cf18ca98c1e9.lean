-- Prove2me | solution 1 for P2M_Formalism_MainNotions_flipOneThree_Pf_RSIso_h_s_cf18ca98c1e9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:21:17.617356+00:00
-- url     : https://prove2.me/submissions/29ece6d9-1e62-4178-9050-f012188f12ec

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
variable {p n' : ℕ} {R₁ R₂ : RS p n'} (I : RSIso R₁ R₂)
namespace Formalism.MainNotions.flipOneThree.Pf
namespace RSIso
theorem _root_.solution (s : ℕ) (x : R₁.Qq) : I.φQ ((R₁.σ ^ s) x) = (R₂.σ ^ s) (I.φQ x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    rw [pow_succ, pow_succ]
    show I.φQ ((R₁.σ ^ s) (R₁.σ x)) = (R₂.σ ^ s) (R₂.σ (I.φQ x))
    rw [ih, I.hσ]
end RSIso
end Formalism.MainNotions.flipOneThree.Pf
