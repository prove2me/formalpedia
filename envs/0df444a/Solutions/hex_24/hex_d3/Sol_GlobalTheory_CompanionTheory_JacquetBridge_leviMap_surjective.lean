-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.JacquetBridge.leviMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:06:57.324294+00:00
-- url     : https://prove2.me/submissions/1da8f49c-f5cd-43fa-aef1-6aa15369c348

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_97.hex_18.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_JacquetModuleFiniteLength
import Theorems.hex_f0.hex_c2.Thm_GlobalTheory_CompanionTheory_JacquetBridge_mem_blockUpper_iff
import Theorems.hex_36.hex_a1.Thm_GlobalTheory_JacquetBlocks_leviEmb_leviProj_of_blk
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacquetBlocks
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.JacquetBridge
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)]
  [∀ a, DecidableEq (m a)] {N : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.JacquetBridge
theorem _root_.solution (e : (Σ a, m a) ≃ Fin N) {β : Fin N → ℕ}
    (hβ : ∀ i j, β i < β j ↔ blk e i < blk e j) :
    Function.Surjective (leviMap (k := k) e hβ) := by
  intro x
  let p : parab k e :=
    ⟨x, (mem_blockUpper_iff e hβ _).1 (GroundTheory.Automorphic.Parabolic.levi_le_blockUpper x.2)⟩
  have hoff : ∀ i j, blk e i ≠ blk e j → ((p : GL (Fin N) k) : Matrix (Fin N) (Fin N) k) i j = 0 :=
    fun i j hij => GroundTheory.Automorphic.Parabolic.mem_levi.1 x.2 i j
      (fun h => hij ((eq_iff_of_lt_iff hβ i j).1 h))
  exact ⟨leviProj k e p, Subtype.ext (leviEmb_leviProj_of_blk e p hoff)⟩
end GlobalTheory.CompanionTheory.JacquetBridge
