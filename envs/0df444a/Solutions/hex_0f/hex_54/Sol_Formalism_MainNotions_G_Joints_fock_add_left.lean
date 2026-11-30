-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.fock_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T20:27:30.710263+00:00
-- url     : https://prove2.me/submissions/636aa24a-35d7-4936-b177-26b234b38f9f

import Definitions.hex_b0.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_Lemma5aAt
import Definitions.hex_f1.hex_3d.Def_Formalism_SharpRestriction_GrowthBounds_ProjectionOfIsotypicDecomposition
import Theorems.hex_dc.hex_d5.Thm_Formalism_MainNotions_G_Joints_fock_eq_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
variable {K : Type*} [Field K] {σ : Type*}
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (F F' G : MvPolynomial σ K) : fock (F + F') G = fock F G + fock F' G := by
  rw [fock_eq_sum (F + F') G (F.support ∪ F'.support ∪ (F + F').support) Finset.subset_union_right,
    fock_eq_sum F G (F.support ∪ F'.support ∪ (F + F').support)
      (Finset.subset_union_left.trans Finset.subset_union_left),
    fock_eq_sum F' G (F.support ∪ F'.support ∪ (F + F').support)
      (Finset.subset_union_right.trans Finset.subset_union_left), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [coeff_add]; ring
end Formalism.MainNotions.G.Joints
