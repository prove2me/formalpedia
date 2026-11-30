-- Prove2me | solution 1 for GlobalTheory.JacStagesProof.leviEmb_mem_unipRad_refine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:08:48.965016+00:00
-- url     : https://prove2.me/submissions/fb9916b6-39c4-421b-87f1-7ef6bbfebf27

import Mathlib
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_a8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStagesStatement
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Theorems.hex_19.hex_a2.Thm_P2M_GlobalTheory_JacStagesProof_mem_unipRad_iff_entries__42ce12e402cc
import Theorems.hex_d1.hex_50.Thm_GlobalTheory_JacStagesProof_blk_refine_lt_iff_same
import Theorems.hex_83.hex_82.Thm_GlobalTheory_JacStagesProof_one_apply_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.JacStages
open GlobalTheory GlobalTheory.JacStagesProof
open Matrix
variable {R : Type} [Field R] [ValuativeRel R] [TopologicalSpace R] [IsNonarchimedeanLocalField R] {s n : ℕ} {d : Fin s → ℕ} {t : Fin s → ℕ} {d' : ∀ a, Fin (t a) → ℕ}
namespace GlobalTheory.JacStagesProof
theorem _root_.solution (e : (Σ a, Fin (d a)) ≃ Fin n) (e' : ∀ a, (Σ b, Fin (d' a b)) ≃ Fin (d a))
    (l : ∀ a, GL (Fin (d a)) R) (hl : l ∈ relUnipD R e') :
    leviEmb R e l ∈ unipRad R (refinePlace e e') := by
  rw [mem_unipRad_iff_entries']
  intro i j h
  obtain ⟨⟨a, x⟩, rfl⟩ := e.surjective i
  obtain ⟨⟨b, y⟩, rfl⟩ := e.surjective j
  by_cases hab : a = b
  · subst hab
    rw [leviEmb_apply_same, one_apply_e]
    have := mem_unipRad_iff_entries'.1 (hl a (Set.mem_univ a)) x y
      (fun h' => h ((blk_refine_lt_iff_same e e' a x y).2 h'))
    exact this
  · rw [leviEmb_apply_ne R e l hab, one_apply_ne]
    intro h'
    exact hab (congrArg Sigma.fst (e.injective h'))
end GlobalTheory.JacStagesProof
