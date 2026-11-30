-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedDegree_proof_50aef93bcde5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:46.074587+00:00
-- url     : https://prove2.me/submissions/478c0d0b-829f-4920-a062-e88e77e49256

import Mathlib
import Definitions.hex_34.hex_de.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedDegree
import Definitions.hex_40.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualLatticeIndex
import Definitions.hex_e9.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualTopLatticeChange
import Definitions.hex_c9.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGenIndexTrans
import Definitions.hex_ef.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesGenIndexDet
import Definitions.hex_31.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLatticeBasis
import Definitions.hex_c3.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesIsLattice
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Theorems.hex_d4.hex_41.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_degree_sub_4608648e188a
import Theorems.hex_c5.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_relIndex_stacked_ad0aef5506b1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open NumberField
noncomputable section
open DualStackedDegreeAlt
namespace GroundTheory.Heights₂.Heights
namespace DualStackedDegree
theorem _root_.solution (hIdx : DualLatticeIndex.Statement) : DualStackedDegree.Statement := by
  intro K _ _ i F F' T _ _ b b' a h hab
  have ha : ∀ t, a t ≠ 0 := fun t ht => b.ne_zero t (Subtype.ext (by rw [hab t, ht, zero_smul]; rfl))
  rw [degree_sub F F' h, ← hIdx K i F F' h, relIndex_stacked h b b' a hab,
    Real.log_prod (fun t _ => abs_ne_zero.mpr (Int.cast_ne_zero.mpr (ha t)))]
end DualStackedDegree
end GroundTheory.Heights₂.Heights
