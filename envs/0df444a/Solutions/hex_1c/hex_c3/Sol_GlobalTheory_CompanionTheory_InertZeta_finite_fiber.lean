-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.InertZeta.finite_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T17:41:43.75182+00:00
-- url     : https://prove2.me/submissions/14e99cde-da3c-46cf-85d8-2eb44259864e

import Mathlib
import Definitions.hex_b9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasLenOfLatLen
import Definitions.hex_de.hex_88.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_DoubleCosetSwap
import Theorems.hex_ef.hex_0a.Thm_GlobalTheory_CompanionTheory_InertZeta_dosetOf_eq_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG GlobalTheory.InertZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InertZeta
variable {G : Type} [Group G] {K : Subgroup G}
namespace GlobalTheory.CompanionTheory.InertZeta
theorem _root_.solution (hK : IsCommensurated K) (q : Set G) : Finite {y : G ⧸ K // dosetOf y = q} := by
  by_cases hne : ∃ y : G ⧸ K, dosetOf y = q
  · obtain ⟨x, rfl⟩ := hne
    exact Finite.of_equiv _ (Equiv.subtypeEquivRight
      (fun y => (dosetOf_eq_iff (hK := hK) (x := x) (y := y)))).symm
  · haveI : IsEmpty {y : G ⧸ K // dosetOf y = q} := ⟨fun c => hne ⟨c.1, c.2⟩⟩
    infer_instance
end GlobalTheory.CompanionTheory.InertZeta
