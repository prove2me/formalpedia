-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.Rep.ofP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:22:17.710726+00:00
-- url     : https://prove2.me/submissions/5a5eafed-dde9-45da-ace5-73451ae7ccd7

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
namespace Rep
theorem _root_.solution : Rep X (p : X.G.Kf) X.eO := by
  obtain ⟨u, hu⟩ := X.eO_spec
  refine ⟨u⁻¹, ?_⟩
  show (p : X.G.Kf) = algebraMap X.G.O X.G.Kf X.vp ^ (X.eO : ℤ) * algebraMap X.G.O X.G.Kf (↑u⁻¹ : X.G.O)
  rw [zpow_natCast, ← map_pow, ← map_mul, ← hu, mul_assoc, Units.mul_inv, mul_one, map_natCast]
end Rep
end Formalism.MainNotions.FormalGroupSystem.Pf
