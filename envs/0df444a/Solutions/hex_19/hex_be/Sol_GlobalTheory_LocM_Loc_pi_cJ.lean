-- Prove2me | solution 1 for GlobalTheory.LocM.Loc.pi_cJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:24:01.156142+00:00
-- url     : https://prove2.me/submissions/8d694253-851a-4dc3-81e1-4fa1ed75a513

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable (L : ι → ModuliIntegralCharts.Loc D r j p)
namespace GlobalTheory.LocM
namespace Loc
theorem _root_.solution {Z : (Loc.pi L).Mdl} (v : ι) (y : (L v).Pt (Z v)) (n DF : ℕ) :
    (Loc.pi L).cJ (Z := Z) ⟨v, y⟩ n DF = (L v).cJ y n DF := rfl
end Loc
end GlobalTheory.LocM
