-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.ContD.enat_le_of_forall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:30:10.894798+00:00
-- url     : https://prove2.me/submissions/2ded724b-9b29-4871-a5a5-dc5b551f36b4

import Definitions.hex_f4.hex_fa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantLeRpowOfThreeLe
import Definitions.hex_4d.hex_15.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffResidueUXPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
namespace ContD
theorem _root_.solution {a b : ℕ∞} (h : ∀ k : ℕ, (k : ℕ∞) ≤ a → (k : ℕ∞) ≤ b) : a ≤ b := by
  by_contra hab
  push_neg at hab
  have hb : b ≠ ⊤ := ne_top_of_lt hab
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.1 hb
  have h1 : ((m + 1 : ℕ) : ℕ∞) ≤ a := by
    first
    | exact_mod_cast Order.add_one_le_of_lt hab
    | exact_mod_cast (ENat.add_one_le_iff (ENat.coe_ne_top m)).2 hab
  have h2 := h (m + 1) h1
  norm_cast at h2
  omega
end ContD
end Formalism.MainNotions.N.FrobeniusPowerSeries
