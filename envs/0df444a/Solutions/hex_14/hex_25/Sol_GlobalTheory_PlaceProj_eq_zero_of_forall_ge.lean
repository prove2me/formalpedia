-- Prove2me | solution 1 for GlobalTheory.PlaceProj.eq_zero_of_forall_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:05:05.486278+00:00
-- url     : https://prove2.me/submissions/f6e2e199-b648-40f4-a326-f253decbf4c9

import Mathlib
import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_5d.hex_a6.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_LinEig
import Definitions.hex_6e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsNotMemForallMem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism.L2.FormalSeriesBounds Matrix
open GlobalTheory GlobalTheory.PlaceProj
variable {C : Type} [Field C] {V : VF C}
namespace GlobalTheory.PlaceProj
theorem _root_.solution {x : C} (h : ∀ N : ℕ, V.Ge N x) : x = 0 := by
  rw [← V.v.top_iff]
  unfold VF.Ge at h
  induction hv : V.v x using WithTop.recTopCoe with
  | top => rfl
  | coe t =>
    exfalso
    obtain ⟨N, hN⟩ := exists_nat_gt t
    have := h N
    rw [hv] at this
    have h2 : (N : ℝ) ≤ t := by exact_mod_cast this
    linarith
end GlobalTheory.PlaceProj
