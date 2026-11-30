-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.image_expBall
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:29:44.368413+00:00
-- url     : https://prove2.me/submissions/5602f51e-e37a-4dc4-b796-9a779780c9f2

import Definitions.hex_c6.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaPQ
import Definitions.hex_61.hex_f2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_MeasurableEmbeddingUpqMat
import Theorems.hex_dc.hex_56.Thm_ReciprocityTheory_ChartRestriction_DS_gToLie_surj
import Theorems.hex_65.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_exp_reindex
import Theorems.hex_37.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_upqMat_inUJ
import Theorems.hex_35.hex_2b.Thm_ReciprocityTheory_ChartRestriction_DS_range_upqMat
import Theorems.hex_5f.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_gToLie_val
import Theorems.hex_82.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_S7_range_toM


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
    (he1 : ∀ i, ε (e (Sum.inl i)) = true) (he2 : ∀ j, ε (e (Sum.inr j)) = false) (r : ℝ) :
    upqMat e '' {g : Formalism.BasicNotions.UpqT P Q | ∃ X ∈ Formalism.BasicNotions.ballU P Q r, Formalism.BasicNotions.UpqT.mat g =
        NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)} =
      (fun g : UJ ε => toM g) '' expSet {s : GCo ε | gToLie e he1 he2 s ∈ Formalism.BasicNotions.ballU P Q r} := by
  ext M
  constructor
  · rintro ⟨g, ⟨X, hX, hgX⟩, rfl⟩
    have hin : upqMat e g ∈ Set.range (fun u : UJ ε => toM u) := by
      rw [range_toM]; exact upqMat_inUJ e he1 he2 g
    obtain ⟨u, hu⟩ := hin
    refine ⟨u, ⟨sOfLie e ε X, ?_, ?_⟩, hu⟩
    · show gToLie e he1 he2 (sOfLie e ε X) ∈ Formalism.BasicNotions.ballU P Q r
      rw [gToLie_surj]; exact hX
    · have hu' : toM u = upqMat e g := hu
      rw [hu', upqMat, hgX, exp_reindex, ← gToLie_val e he1 he2, gToLie_surj]
  · rintro ⟨u, ⟨s, hs, hus⟩, rfl⟩
    have hin : toM u ∈ Set.range (upqMat e) := by
      rw [range_upqMat e he1 he2]; exact u.2
    obtain ⟨g, hg⟩ := hin
    refine ⟨g, ⟨gToLie e he1 he2 s, hs, ?_⟩, hg⟩
    apply (Matrix.reindex e e).injective
    rw [exp_reindex, gToLie_val e he1 he2]
    show upqMat e g = _
    rw [hg, hus]
end ReciprocityTheory.ChartRestriction.DS
