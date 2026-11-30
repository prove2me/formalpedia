-- Prove2me | solution 1 for Formalism.ExponentWindows.E.S1.sm_pow_le_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:06:44.86852+00:00
-- url     : https://prove2.me/submissions/b2dc5062-7895-416c-ba89-8c20f3f12b32

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
import Theorems.hex_91.hex_e8.Thm_Formalism_ExponentWindows_E_S1_mem_sm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
namespace Formalism.ExponentWindows.E.S1
theorem _root_.solution {M : ℕ} (hM : 1 ≤ M) (S : Submodule (PowerSeries O) V) :
    sm (X ^ M) S ≤ sm X S := by
  intro v hv
  obtain ⟨u, hu, rfl⟩ := mem_sm.1 hv
  refine mem_sm.2 ⟨X ^ (M - 1) • u, S.smul_mem _ hu, ?_⟩
  rw [smul_smul, ← pow_succ', Nat.sub_add_cancel hM]
end Formalism.ExponentWindows.E.S1
