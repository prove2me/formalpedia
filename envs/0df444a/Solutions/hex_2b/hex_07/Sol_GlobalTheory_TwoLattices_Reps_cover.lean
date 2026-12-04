-- Prove2me | solution 1 for GlobalTheory.TwoLattices.Reps.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:42:00.155159+00:00
-- url     : https://prove2.me/submissions/93bc6593-000c-49b4-8f7f-28200ece745e

import Mathlib
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_b0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexCj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.ClassRefine GlobalTheory.ClassPet
noncomputable section
open GlobalTheory GlobalTheory.TwoLattices
open scoped Classical
variable {G : Type} [Group G]
namespace GlobalTheory.TwoLattices
namespace Reps
theorem _root_.solution {Γ H : Subgroup G} {T : Finset G} (h : Reps Γ H T) : Cover Γ H :=
  ⟨T, fun g => by obtain ⟨t, ⟨ht, e⟩, -⟩ := h g; exact ⟨t, ht, e⟩⟩
end Reps
end GlobalTheory.TwoLattices
