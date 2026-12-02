-- Prove2me | solution 1 for LateralTheory.E.SecPrePf.SecPre_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:42:00.019707+00:00
-- url     : https://prove2.me/submissions/093ffce2-2926-410c-9712-41d03ff29b7e

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_41.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_SecPrePf
import Theorems.hex_9e.hex_6b.Thm_LateralTheory_E_SecPrePf_mem_of_cov
import Theorems.hex_29.hex_30.Thm_LateralTheory_E_SecPrePf_toSheafify_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.SecPrePf
open LateralTheory.E.t_E3Cut
variable {R : Type} [CommRing R]
namespace LateralTheory.E.SecPrePf
theorem _root_.solution (hSec : SHSection) : LateralTheory.E.SHEqvPf.SecPre := by
  intro _ q i A hA
  exact toSheafify_bij (R := ZMod q) (Spec A) (fun h S hS => mem_of_cov hSec A hA h S hS) (Scheme.Γ ⋙ twF q i)
end LateralTheory.E.SecPrePf
