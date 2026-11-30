-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_Reindex_continuous_reGL_88737358af81
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T17:16:47.316148+00:00
-- url     : https://prove2.me/submissions/7a76b524-4f7f-49d0-ad05-21c47155c2fe

import Mathlib
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_10.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_ReindexBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
open NumberField GroundTheory.Automorphic Module Matrix Topology
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
theorem _root_.solution (e : ι ≃ κ) : Continuous (reGL e) :=
  Units.continuous_map (continuous_id.matrix_reindex e e)
end GroundTheory.Heights₂.Heights.FiniteCovolume.Reindex
