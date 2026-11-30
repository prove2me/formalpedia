-- Prove2me | solution 1 for PI.TCS.mem_locInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:47:40.797931+00:00
-- url     : https://prove2.me/submissions/8e76e14d-e473-4622-8676-e822c4bdd686

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}
namespace PI.TCS
theorem _root_.solution {p : Ideal (𝓞 E)} [p.IsPrime] {c : E} :
    c ∈ locInt p ↔ ∃ s : 𝓞 E, s ∉ p ∧ ∃ a : 𝓞 E, (s : E) * c = a := Iff.rfl
end PI.TCS
