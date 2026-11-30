-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.cc_latE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:59:40.410139+00:00
-- url     : https://prove2.me/submissions/e4c76caf-9d06-4a6b-8347-d31bad5382e6

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Theorems.hex_5d.hex_94.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_edge
import Theorems.hex_8a.hex_fc.Thm_Formalism_MainNotions_flipOneThree_Pf_cc_famD_lat
import Theorems.hex_7b.hex_2b.Thm_Formalism_MainNotions_flipOneThree_Pf_RS_w_ne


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
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (e : Edge R.W R.Qq (m + 1)) (he : IsEdge p n' 1 e) :
    (∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ s.val e.src)) ∧
    (∀ s : Fin n', IsLattice R.O (LeAt p R.ι R.σ R.w s.val e)) ∧
    (∀ s : Fin n', IsLattice R.O (extO R.O R.ι R.σ s.val e.tgt)) := by
  obtain ⟨G, hG, h1, h2, h3⟩ := cc_edge R e he
  have hw := R.w_ne
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_⟩
  · have := congrFun h1 s
    beta_reduce at this
    rw [this]
    exact cc_famD_lat R G hG 1 one_ne_zero s
  · have := congrFun h2 s
    beta_reduce at this
    rw [this]
    exact cc_famD_lat R G hG _ hw s
  · have := congrFun h3 s
    beta_reduce at this
    rw [this]
    exact cc_famD_lat R G hG _ (mul_ne_zero hw hw) s
end Formalism.MainNotions.flipOneThree.Pf
