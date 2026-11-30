-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.upqMat_inUJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:30.091136+00:00
-- url     : https://prove2.me/submissions/bb6b2070-f2e4-452b-8b64-c280a8885666

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
import Theorems.hex_fd.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Jm_eq_reindex
import Theorems.hex_8a.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_reindex_form
import Theorems.hex_84.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_mat_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology Filter
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ} {P Q : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (e : Fin P ⊕ Fin Q ≃ Fin n) {ε : Fin n → Bool}
    (he1 : ∀ i, ε (e (Sum.inl i)) = true) (he2 : ∀ j, ε (e (Sum.inr j)) = false)
    (g : Formalism.BasicNotions.UpqT P Q) : inUJ ε (upqMat e g) := by
  unfold inUJ upqMat
  rw [reindex_form e he1 he2, mat_mem, ← Jm_eq_reindex e he1 he2]
end ReciprocityTheory.ChartRestriction.DS
