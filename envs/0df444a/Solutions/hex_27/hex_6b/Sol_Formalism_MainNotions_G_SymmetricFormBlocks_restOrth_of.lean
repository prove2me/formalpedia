-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.restOrth_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:18:38.801721+00:00
-- url     : https://prove2.me/submissions/afda8f8d-f2b9-4585-bd8d-df16a94e8246

import Definitions.hex_d6.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BejjSmulLeft
import Definitions.hex_86.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_BePhiAddLeft
import Theorems.hex_a9.hex_db.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_bePhi_add_left
import Theorems.hex_8d.hex_ed.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_bePhi_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.GM.ProjS
variable (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst)
variable {C0 CE1 CE2 X}
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (CM : ℝ) (hp2 : X.p ≠ 2) (hO : OrthLat) (hS : RestSymm C0 CE1 CE2 X)
    (hF : RestLjjFin C0 CE1 CE2 X) : RestOrth C0 CE1 CE2 X CM := by
  intro dl hdl aTop ha x hx
  obtain ⟨hfg, W, hW, hLW⟩ := hF dl hdl aTop ha x hx
  exact hO X.p _ _ _ W _ hp2 hW hLW hfg
    (fun c u v => bePhi_smul_left _ _ _ _ c u v)
    (fun u u' v => bePhi_add_left _ _ _ _ u u' v)
    (hS dl hdl aTop ha x hx)
end Formalism.MainNotions.G.SymmetricFormBlocks
