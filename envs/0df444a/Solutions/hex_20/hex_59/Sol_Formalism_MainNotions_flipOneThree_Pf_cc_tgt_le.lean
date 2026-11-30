-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_tgt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:01:27.018658+00:00
-- url     : https://prove2.me/submissions/35d26f84-76b1-4dc9-ab0c-89f52cb18474

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_56.hex_c1.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_mem_scale
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne
import Theorems.hex_f6.hex_5a.Thm_Formalism_MainNotions_flipOneThree_Pf_steps_rev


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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
variable {R}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (hdom : IsDominant X₂) (hE : Elast X₂ = -Ar 1 X₂) (e : Edge R.W R.Qq (m + 1))
    (he : IsEdge p n' 1 e) : HL (O := R.O) R.ι R.σ X₂ e.tgt ≤ Re p R.ι R.σ R.w 1 X₂ e := by
  intro y hy
  have h := (steps_rev R X₂ hdom e he).2 _ hy
  rw [hE, neg_neg] at h
  refine (cc_mem_scale (zpow_ne_zero _ R.w_ne)).2 ?_
  rw [zpow_neg, inv_inv]
  exact h
end Formalism.MainNotions.flipOneThree.Pf
