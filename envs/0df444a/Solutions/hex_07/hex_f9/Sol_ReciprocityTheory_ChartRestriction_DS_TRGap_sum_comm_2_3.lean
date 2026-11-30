-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.sum_comm_2_3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:18:19.84611+00:00
-- url     : https://prove2.me/submissions/b053a230-38fe-40b2-8908-73d7e9d6a44a

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_f4.hex_7b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_DSymmHypsInhabited
import Definitions.hex_7f.hex_57.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_IsInLieAlgebraISmulAddConjTranspose
import Definitions.hex_9e.hex_b1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdPhysApplySingle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution {M α β γ δ ζ : Type*} [AddCommMonoid M] [Fintype γ] [Fintype δ] [Fintype ζ]
    (s : Finset α) (t : Finset β) (F : α → β → γ → δ → ζ → M) :
    ∑ i ∈ s, ∑ a ∈ t, ∑ c, ∑ d, ∑ x, F i a c d x = ∑ c, ∑ d, ∑ x, ∑ i ∈ s, ∑ a ∈ t, F i a c d x := by
  calc ∑ i ∈ s, ∑ a ∈ t, ∑ c, ∑ d, ∑ x, F i a c d x
      = ∑ i ∈ s, ∑ c, ∑ a ∈ t, ∑ d, ∑ x, F i a c d x := Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ i ∈ s, ∑ a ∈ t, ∑ d, ∑ x, F i a c d x := Finset.sum_comm
    _ = ∑ c, ∑ i ∈ s, ∑ d, ∑ a ∈ t, ∑ x, F i a c d x :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i ∈ s, ∑ a ∈ t, ∑ x, F i a c d x := Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ i ∈ s, ∑ x, ∑ a ∈ t, F i a c d x :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ c, ∑ d, ∑ x, ∑ i ∈ s, ∑ a ∈ t, F i a c d x :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
end ReciprocityTheory.ChartRestriction.DS.TRGap
