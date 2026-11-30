-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.extO_RS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:13:59.963483+00:00
-- url     : https://prove2.me/submissions/15ca425e-6e7e-4646-a65a-0e1820f4d1c8

import Definitions.hex_7b.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorBoundOfOrderBound
import Definitions.hex_46.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_EdgeLatRS
import Theorems.hex_61.hex_95.Thm_Formalism_MainNotions_G_LatticeSystems_la_extO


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility MvPolynomial
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (s : ℕ) {k : ℕ} (g : Matrix (Fin k) (Fin k) R.Qq) :
    extO R.O R.ι R.σ s (colSpan R.W g) = colSpan R.O (la_tw R.ι R.σ s g) :=
  la_extO R.ι R.σ R.jO (fun x => by obtain ⟨y, hy⟩ := R.std.1.frob x; exact ⟨_, hy⟩) R.std.1.ι_comp s g
end Formalism.MainNotions.flipOneThree.Pf
