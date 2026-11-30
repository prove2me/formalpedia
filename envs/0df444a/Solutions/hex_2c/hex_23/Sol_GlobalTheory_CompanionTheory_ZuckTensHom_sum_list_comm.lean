-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ZuckTensHom.sum_list_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:07:22.949801+00:00
-- url     : https://prove2.me/submissions/2b00cf39-7409-4754-82ff-be27f96d9f21

import Mathlib
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_dd.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SnTens2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory.Zuck BranchingSupport Matrix Finset
open scoped InnerProductSpace Kronecker
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZuckTensHom
variable {k r : ℕ}
namespace GlobalTheory.CompanionTheory.ZuckTensHom
theorem _root_.solution {α β : Type} [Fintype β] (l : List α) (a : α → β → ℝ) :
    ∑ e, (l.map fun w => a w e).sum = (l.map fun w => ∑ e, a w e).sum := by
  induction l with
  | nil => simp
  | cons w l ih => simp [Finset.sum_add_distrib, ih]
end GlobalTheory.CompanionTheory.ZuckTensHom
