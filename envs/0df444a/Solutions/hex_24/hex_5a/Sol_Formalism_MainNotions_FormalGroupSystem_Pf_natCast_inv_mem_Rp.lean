-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.natCast_inv_mem_Rp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:29.952049+00:00
-- url     : https://prove2.me/submissions/57f0f87e-7b8c-4eaf-82a1-49f42295ea9d

import Definitions.hex_a8.hex_f3.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_InClassOfExp
import Definitions.hex_35.hex_b0.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NatCastInvMemRp
import Theorems.hex_de.hex_72.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_W_mem_Rp
import Theorems.hex_9f.hex_19.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_natCast_unit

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
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (vp : K') (m : ℕ) (hm : ¬ p ∣ m) : ((m : K'))⁻¹ ∈ Rp p K' vp := by
  obtain ⟨w, hw⟩ := natCast_unit p K' m hm
  rw [inv_eq_of_mul_eq_one_right hw]
  exact W_mem_Rp p K' vp w
end Formalism.MainNotions.FormalGroupSystem.Pf
