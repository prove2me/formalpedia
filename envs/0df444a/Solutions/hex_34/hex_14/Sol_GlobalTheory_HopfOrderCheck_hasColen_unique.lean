-- Prove2me | solution 1 for GlobalTheory.HopfOrderCheck.hasColen_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:12:06.226912+00:00
-- url     : https://prove2.me/submissions/d4835a48-51ec-489e-84c1-5c55b7bb9e97

import Mathlib
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Counterexamples_UpperHalfSurvey_HasColenNotUniqueWithoutGuard
import Theorems.hex_f5.hex_8d.Thm_GlobalTheory_HopfOrderCheck_vdet_le_of_span_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HopfOrderCheck
open ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
namespace GlobalTheory.HopfOrderCheck
theorem _root_.solution (v : Valuation C NNReal) (hv : ∀ r : R, v (algebraMap R C r) ≤ 1)
    {X : Type} [Fintype X] [DecidableEq X] {M : Submodule R (X → C)} {c c' : NNReal}
    (h : HasColen R v M c) (h' : HasColen R v M c') : c = c' := by
  obtain ⟨B, hB, rfl⟩ := h
  obtain ⟨B', hB', rfl⟩ := h'
  exact le_antisymm (vdet_le_of_span_le v hv B B' (by rw [← hB, ← hB']))
    (vdet_le_of_span_le v hv B' B (by rw [← hB, ← hB']))
end GlobalTheory.HopfOrderCheck
