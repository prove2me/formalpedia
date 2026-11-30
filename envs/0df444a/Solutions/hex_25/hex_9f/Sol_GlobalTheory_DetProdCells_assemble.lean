-- Prove2me | solution 1 for GlobalTheory.DetProdCells.assemble
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:04:25.790399+00:00
-- url     : https://prove2.me/submissions/106c34fe-a5eb-43cb-b764-0daafe30da35

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Theorems.hex_66.hex_1d.Thm_GlobalTheory_DetProdCells_sub_smul_mem_of_equiv
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.DetProdCells
variable {G H V X Y : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
namespace GlobalTheory.DetProdCells
theorem _root_.solution (ρ : Representation ℂ G V) (s : H →* G) {N : ℕ} (S : Fin (N + 1) → Subrepresentation ρ)
    (hmono : Monotone S) (h0 : S 0 = ⊥) (htop : S (Fin.last N) = ⊤) (τ : Representation ℂ H X) (z : H) (c : ℂ)
    (t₀ : Fin N) (h1 : Nonempty (Representation.Equiv ((subQuot (S t₀.succ) (S t₀.castSucc)).comp s) τ))
    (h2 : ∀ t, t ≠ t₀ → ∀ x, subQuot (S t.succ) (S t.castSucc) (s z) x = c • x) :
    ∃ S' : Fin (N + 1) → Subrepresentation (ρ.comp s), Monotone S' ∧ S' 0 = ⊥ ∧ S' (Fin.last N) = ⊤ ∧
      ∃ t₀ : Fin N, Nonempty ((subQuot (S' t₀.succ) (S' t₀.castSucc)).Equiv τ) ∧
        ∀ t, t ≠ t₀ → ∀ w ∈ (S' t.succ).toSubmodule, ρ.comp s z w - c • w ∈ (S' t.castSucc).toSubmodule := by
  refine ⟨fun t => pullSub s (S t), fun a b hab x hx => hmono hab hx, ?_, ?_, t₀, ?_, ?_⟩
  · exact Subrepresentation.ext (show (S 0).toSubmodule = _ by rw [h0]; rfl)
  · exact Subrepresentation.ext (show (S (Fin.last N)).toSubmodule = _ by rw [htop]; rfl)
  · obtain ⟨φ⟩ := h1
    exact ⟨(pullSubQuotEquiv s _ _).trans φ⟩
  · intro t ht w hw
    exact sub_smul_mem_of_equiv (pullSub s (S t.succ)) (pullSub s (S t.castSucc))
      (pullSubQuotEquiv s _ _) z c (h2 t ht) w hw
end GlobalTheory.DetProdCells
