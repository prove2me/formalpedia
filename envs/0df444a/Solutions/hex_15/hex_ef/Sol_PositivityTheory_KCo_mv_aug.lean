-- Prove2me | solution 1 for PositivityTheory.KCo.mv_aug
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:29.61748+00:00
-- url     : https://prove2.me/submissions/1519a5da-34fa-4621-9a01-4170d0745db4

import Definitions.hex_e6.hex_f0.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_RightOnto
import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Theorems.hex_b9.hex_79.Thm_PositivityTheory_KCo_exists_gl
import Theorems.hex_2a.hex_b8.Thm_GlobalTheory_SplitFlip_omB_mem_SB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KCo
open GlobalTheory.WeilM GlobalTheory.SplitFlip Matrix ValuativeRel Topology
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n d : ℕ} (S : Finset (Fin n)) (i : Fin n)
variable {S i}
namespace PositivityTheory.KCo
theorem _root_.solution (hi : i ∉ S) (ν α : kˣ →* ℂˣ) (x : kˣ) (a : S → k) {Φ : Matrix (Fin n) (Fin d) k → ℂ}
    (hΦ : Φ ∈ SB (Matrix (Fin n) (Fin d) k)) :
    (((ν x : ℂ) * apow x ((d : ℂ) / 2)) • fun Y => Φ (mv S i x a Y)) ∈ SB (Matrix (Fin n) (Fin d) k) ∧
      (((ν x : ℂ) * apow x ((d : ℂ) / 2)) • fun Y => Φ (mv S i x a Y)) - Φ ∈ aug n d ν α := by
  obtain ⟨g, hg⟩ := exists_gl (d := d) hi ν α x a
  rw [← hg]
  exact ⟨omB_mem_SB ν α g 1 hΦ, Submodule.subset_span ⟨g, Φ, hΦ, rfl⟩⟩
end PositivityTheory.KCo
