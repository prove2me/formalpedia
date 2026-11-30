-- Prove2me | solution 1 for PositivityTheory.Mirab.Dim.finrank_mirabInducedSpace_eq_index
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:57:23.685572+00:00
-- url     : https://prove2.me/submissions/cbdd13b5-2254-4243-b237-33dd748ce73a

import Mathlib
import Definitions.hex_39.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_BlockTriangularOfSubOne
import Definitions.hex_29.hex_6e.Def_Formalism_MirabolicMackeyTheory_MirabolicIsMackey
import Definitions.hex_5e.hex_97.Def_Development_WeilBound_CoreStatements_RegularisedThetaMirabolic_CuspidalMirabolic_IndDim
import Theorems.hex_e9.hex_f2.Thm_PositivityTheory_Mirab_Dim_restr_injective
import Theorems.hex_00.hex_f6.Thm_PositivityTheory_Mirab_Dim_restr_surjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.FiniteGL Formalism.L2.Indef.Tree Formalism.EigenvalueLevelCeiling
open PositivityTheory PositivityTheory.Mirab PositivityTheory.Mirab.Dim
variable {k : Type} [Field k] [Fintype k] (n : ℕ)
variable (ψ₀ : AddChar k ℂ)
namespace PositivityTheory.Mirab.Dim
theorem _root_.solution (ψ₀ : AddChar k ℂ) :
    Module.finrank ℂ (MirabInducedSpace n ψ₀) = (uniSub k n).index := by
  classical
  have e := LinearEquiv.ofBijective (restr n ψ₀) ⟨restr_injective n ψ₀, restr_surjective n ψ₀⟩
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Subgroup.index_eq_card, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr (QuotientGroup.quotientRightRelEquivQuotientLeftRel (uniSub k n))
end PositivityTheory.Mirab.Dim
