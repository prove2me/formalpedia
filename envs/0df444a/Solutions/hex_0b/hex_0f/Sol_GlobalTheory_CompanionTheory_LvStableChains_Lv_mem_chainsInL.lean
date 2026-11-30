-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LvStableChains.Lv_mem_chainsInL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:04:16.048249+00:00
-- url     : https://prove2.me/submissions/bfb819b8-4486-4da4-9573-4cf9f4895dd3

import Mathlib
import Definitions.hex_b9.hex_7e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_InjectiveDecompositionAction
import Definitions.hex_cc.hex_c2.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_FarRegularity_LKTExists
import Definitions.hex_1a.hex_f8.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_CreationOperators_DifferentialBoundedSupport
import Definitions.hex_92.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwLMulSelf
import Definitions.hex_0c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFiniteLeviStableChains
import Theorems.hex_26.hex_fe.Thm_GlobalTheory_CompanionTheory_LvStableChains_Lv_apply
import Theorems.hex_d3.hex_f8.Thm_GlobalTheory_CompanionTheory_LvStableChains_creL_annL_mem
import Theorems.hex_b0.hex_c7.Thm_GlobalTheory_CompanionTheory_LvStableChains_Lv_ne
import Theorems.hex_b9.hex_4f.Thm_GlobalTheory_CompanionTheory_LvStableChains_term_suppL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.LvChain
open CompanionTheory.D.LK (Pos)
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LvStableChains
variable {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
namespace GlobalTheory.CompanionTheory.LvStableChains
theorem _root_.solution {lev : Fin n → ℕ} {d : ℕ} {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    {S : Submodule ℂ V} (hS : ∀ a b, ∀ w ∈ S, kA E1 E2 a b w ∈ S) {p q : Fin n} (hpq : lev p = lev q)
    {x : Cq n V} (hx : x ∈ chainsInL lev d S) : Lv lev E1 E2 p q x ∈ chainsInL lev d S := by
  obtain ⟨hx1, hx2, hx3⟩ := hx
  have hk : ∀ A, kA E1 E2 p q (x A) ≠ 0 → x A ≠ 0 := fun A h h0 => h (by rw [h0, map_zero])
  refine ⟨fun A h => ?_, fun A h => ?_, fun A => ?_⟩
  · rcases Lv_ne h with h' | ⟨l, k, -, h0, h'⟩
    · exact hx1 A (hk A h')
    · exact (term_suppL hpq hx1 hx2 h0 h').1
  · rcases Lv_ne h with h' | ⟨l, k, -, h0, h'⟩
    · exact hx2 A (hk A h')
    · exact (term_suppL hpq hx1 hx2 h0 h').2
  · rw [Lv_apply]
    refine S.add_mem (hS p q _ (hx3 A)) (S.sum_mem fun l _ => S.sum_mem fun k _ => ?_)
    split_ifs
    · exact S.smul_mem _ (creL_annL_mem hx3 l k A)
    · exact S.zero_mem
end GlobalTheory.CompanionTheory.LvStableChains
