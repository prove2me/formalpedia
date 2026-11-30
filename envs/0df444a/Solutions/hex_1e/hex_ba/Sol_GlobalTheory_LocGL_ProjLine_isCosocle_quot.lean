-- Prove2me | solution 1 for GlobalTheory.LocGL.ProjLine.isCosocle_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:11:21.341139+00:00
-- url     : https://prove2.me/submissions/ae7fe17a-2ff8-4433-9163-afdd82b37f8a

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X]
  [Module ℂ X] {σ : Representation ℂ G W} {π : Representation ℂ G V}
namespace GlobalTheory.LocGL.ProjLine
theorem _root_.solution {L : Subrepresentation π} (h0 : L ≠ ⊤) (h : ∀ S : Subrepresentation π, S ≤ L ∨ S = ⊤) :
    IsCosocle (quot L) π := by
  have hk : (quotMk L).ker = L := SetLike.ext fun v => Submodule.Quotient.mk_eq_zero _
  refine ⟨?_, quotMk L, L.toSubmodule.mkQ_surjective, fun S hS => ?_⟩
  · have h1 : L.toSubmodule ≠ ⊤ := fun e => h0 (Subrepresentation.toSubmodule_injective e)
    have := Submodule.Quotient.nontrivial_iff.2 h1
    have : Nontrivial (Subrepresentation (quot L)) := ⟨⊥, ⊤, fun e =>
      bot_ne_top (α := Submodule ℂ (V ⧸ L.toSubmodule)) (congrArg Subrepresentation.toSubmodule e)⟩
    refine ⟨fun T => ?_⟩
    let T' : Subrepresentation π := ⟨T.toSubmodule.comap L.toSubmodule.mkQ, fun g v hv => T.apply_mem_toSubmodule g hv⟩
    refine (h T').imp (fun e => eq_bot_iff.2 fun y hy => ?_) fun e => eq_top_iff.2 fun y _ => ?_
    · obtain ⟨v, rfl⟩ := L.toSubmodule.mkQ_surjective y
      exact (Submodule.Quotient.mk_eq_zero _).2 (e hy)
    · obtain ⟨v, rfl⟩ := L.toSubmodule.mkQ_surjective y
      have : v ∈ T' := e ▸ trivial
      exact this
  · rw [hk]
    exact ((hS.le_iff.1 ((h S).resolve_right hS.1)).resolve_left h0).symm
end GlobalTheory.LocGL.ProjLine
