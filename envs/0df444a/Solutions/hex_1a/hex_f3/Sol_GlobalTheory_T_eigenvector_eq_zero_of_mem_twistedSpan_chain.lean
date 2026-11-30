-- Prove2me | solution 1 for GlobalTheory.T.eigenvector_eq_zero_of_mem_twistedSpan_chain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:41:06.110335+00:00
-- url     : https://prove2.me/submissions/bf179db7-e03e-4529-a920-6765184c27cc

import Mathlib
import Definitions.hex_ca.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChain
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_6f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EigenvectorEqZeroOfMemTwistedSpanChainStatement
import Theorems.hex_c8.hex_53.Thm_GlobalTheory_PsType_eig_eq_zero_of_mem_aug_chain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (J : Set G) (N : ℕ → Set G) (θ : G → ℂ) (z : G), Datum J θ → (∀ m, Datum (N m) (fun _ => 1)) → Monotone N → (∀ y ∈ N 0, y ∈ J ∧ θ y = 1) → (∀ m y, y ∈ N (m + 1) ↔ z * y * z⁻¹ ∈ N m) → (∀ y ∈ N 1, (y ∈ J ∧ θ y = 1) ∨ ∃ j ∈ J, y * j * y⁻¹ ∈ J ∧ θ j ≠ θ (y * j * y⁻¹)) → (∀ j ∈ J, ∃ y ∈ N 0, z⁻¹ * (y⁻¹ * j) * z ∈ J ∧ θ (z⁻¹ * (y⁻¹ * j) * z) = θ j) → ∀ (m : ℕ) (u : V), u ∈ aug π (N m) (fun _ => 1) → IsEig π J θ u → u = 0 := by
  first | exact @GlobalTheory.PsType.eig_eq_zero_of_mem_aug_chain | exact GlobalTheory.PsType.eig_eq_zero_of_mem_aug_chain | (intros; apply GlobalTheory.PsType.eig_eq_zero_of_mem_aug_chain <;> assumption)
end _root_.GlobalTheory.T
