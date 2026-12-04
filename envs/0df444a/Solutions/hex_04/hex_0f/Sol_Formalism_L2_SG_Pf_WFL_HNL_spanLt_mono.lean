-- Prove2me | solution 1 for Formalism.L2.SG.Pf.WFL.HNL.spanLt_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:31:39.396155+00:00
-- url     : https://prove2.me/submissions/8eaa25b7-fcee-4829-9a6d-a98ccba4d860

import Definitions.hex_42.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_BesselLevi
import Definitions.hex_72.hex_61.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_SCompact
import Definitions.hex_55.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_WFLStepsLocHNProps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.SG.HidaSetting Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.WFL Formalism.L2.SG.Pf.WFL.HNL
variable {n r : ℕ} {ε : Fin n → Bool} {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ}
namespace Formalism.L2.SG.Pf.WFL.HNL
theorem _root_.solution (e : Fin r → Fin n → ℂ) {a a' : ℕ} (h : a ≤ a') : spanLt e a ≤ spanLt e a' :=
  Submodule.span_mono (by rintro _ ⟨b, hb, rfl⟩; exact ⟨b, lt_of_lt_of_le hb h, rfl⟩)
end Formalism.L2.SG.Pf.WFL.HNL
