-- Prove2me | solution 1 for GlobalTheory.T.gridParameter_regular_card_eq_rankFormula
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:25:06.604363+00:00
-- url     : https://prove2.me/submissions/f9958daf-dee6-4ba3-a8e8-aa6321fa9059

import Mathlib
import Definitions.hex_b0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormula
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_16.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridParameterRegularCardEqRankFormulaStatement
import Theorems.hex_3a.hex_a9.Thm_GlobalTheory_FunObj_Ms_lt
import Theorems.hex_a9.hex_32.Thm_GlobalTheory_FunObj_a_le
import Theorems.hex_83.hex_89.Thm_GlobalTheory_FunObj_blockC_bd
import Theorems.hex_ab.hex_f5.Thm_GlobalTheory_FunObj_card_Cs
import Theorems.hex_2d.hex_0b.Thm_GlobalTheory_FunObj_card_cloud
import Theorems.hex_64.hex_3e.Thm_GlobalTheory_FunObj_card_lows
import Theorems.hex_d5.hex_54.Thm_GlobalTheory_FunObj_cloud_gt
import Theorems.hex_96.hex_3c.Thm_GlobalTheory_FunObj_disj_lows_Ms
import Theorems.hex_90.hex_d9.Thm_GlobalTheory_FunObj_low_lt_a
import Theorems.hex_59.hex_bb.Thm_GlobalTheory_FunObj_lows_le
import Theorems.hex_e0.hex_0b.Thm_GlobalTheory_GridParDCount_Ms_sub
import Theorems.hex_4b.hex_00.Thm_GlobalTheory_GridParDCount_card_Ms_le
import Theorems.hex_11.hex_07.Thm_GlobalTheory_GridParDCount_grid_eq_num
import Theorems.hex_23.hex_85.Thm_GlobalTheory_SignedHC_GridData_entries_parD
import Theorems.hex_2b.hex_5c.Thm_GlobalTheory_SignedHC_isRegular_iff_card
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem card_entries_parD {i j : ℕ} (hi : i ≤ D.R.m) (hj : j ≤ D.R.m) :
    (entries ((Γ).parD i j)).card = rankV D i j := by
  have d1 : Disjoint (Γ).cloud (Γ).lows := disjoint_left.2 fun x h1 h2 => by
    linarith [(GlobalTheory.FunObj.cloud_gt D C τ h1).1, GlobalTheory.FunObj.lows_le D C τ h2]
  have d2 : Disjoint ((Γ).cloud ∪ (Γ).lows) ((Icc 1 j).biUnion (Γ).blockM) := by
    refine disjoint_union_left.2 ⟨disjoint_left.2 fun x h1 h2 => ?_,
      (GlobalTheory.FunObj.disj_lows_Ms D C τ).mono_right (Ms_sub D C τ hj)⟩
    linarith [(GlobalTheory.FunObj.cloud_gt D C τ h1).1, GlobalTheory.FunObj.Ms_lt D C τ (Ms_sub D C τ hj h2)]
  have d3 : Disjoint ((Γ).cloud ∪ (Γ).lows ∪ (Icc 1 j).biUnion (Γ).blockM)
      ((Icc ((Γ).m - i + 1) (Γ).m).biUnion (Γ).blockC) := by
    refine disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨u, hu, h2⟩ := mem_biUnion.1 h2
    have hu := mem_Icc.1 hu
    have hb := (GlobalTheory.FunObj.blockC_bd D C τ (by omega) hu.2 h2).1
    have ha := GlobalTheory.FunObj.a_le D C τ hu.2
    have : x < (Γ).a (Γ).m := by
      rcases mem_union.1 h1 with h1 | h1
      · rcases mem_union.1 h1 with h1 | h1
        · exact (GlobalTheory.FunObj.cloud_gt D C τ h1).2
        · exact GlobalTheory.FunObj.low_lt_a D C τ (GlobalTheory.FunObj.lows_le D C τ h1)
      · exact GlobalTheory.FunObj.low_lt_a D C τ (GlobalTheory.FunObj.Ms_lt D C τ (Ms_sub D C τ hj h1)).le
    linarith
  have hk : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  rw [GridData.entries_parD, card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1,
    GlobalTheory.FunObj.card_cloud, GlobalTheory.FunObj.card_lows, card_Ms_le D C τ hj, GlobalTheory.FunObj.card_Cs D C τ hi]
  simp only [rankV, Ranks.r]
  omega
end GlobalTheory.GridParDCount
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem card_parD {i j : ℕ} (hi : i ≤ D.R.m) (hj : j ≤ D.R.m) : ((Γ).parD i j).card = rankV D i j := by
  refine le_antisymm ?_ ((card_entries_parD D C τ hi hj).symm.le.trans card_image_le)
  have hk : 2 ≤ D.R.k := by have := D.R.m_add_three_le_k; omega
  have e : rankV D i j = (D.R.k - 1) + D.R.m + j * D.R.t + i * sLen D := by
    simp only [rankV, Ranks.r]
    omega
  rw [e, GridData.parD]
  refine (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
    (add_le_add ?_ ?_)) ?_)) ?_)
  · exact card_image_le.trans (GlobalTheory.FunObj.card_cloud D C τ).le
  · refine card_image_le.trans ?_
    rw [Nat.card_Icc]
    show D.R.m + 1 - 1 ≤ D.R.m
    omega
  · exact card_image_le.trans (card_Ms_le D C τ hj).le
  · exact card_image_le.trans (GlobalTheory.FunObj.card_Cs D C τ hi).le
end GlobalTheory.GridParDCount
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem isRegular_parD {i j : ℕ} (hi : i ≤ D.R.m) (hj : j ≤ D.R.m) : IsRegular ((Γ).parD i j) :=
  isRegular_iff_card.2 ((card_entries_parD D C τ hi hj).trans (card_parD D C τ hi hj).symm)
end GlobalTheory.GridParDCount
end
end
section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Finset
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.GridParDCount
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
theorem parD_regular_card : ∀ (D : D7), HostHyp D → ∀ (τ : D.what₂.Tau) (i j : ℕ), 1 ≤ i → i ≤ D.R.m → j ≤ D.R.m →
    GlobalTheory.SignedHC.IsRegular ((GlobalTheory.Grid.grid D τ).parD i j) ∧ ((GlobalTheory.Grid.grid D τ).parD i j).card = GlobalTheory.Grid.rkV D i j := by
  intro D _ τ i j _ hi hj
  rw [grid_eq_num D τ]
  exact ⟨isRegular_parD D 1 τ hi hj, card_parD D 1 τ hi hj⟩
end GlobalTheory.GridParDCount
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7), HostHyp D → ∀ (τ : D.what₂.Tau) (i j : ℕ), 1 ≤ i → i ≤ D.R.m → j ≤ D.R.m → GlobalTheory.SignedHC.IsRegular ((GlobalTheory.Grid.grid D τ).parD i j) ∧ ((GlobalTheory.Grid.grid D τ).parD i j).card = GlobalTheory.Grid.rkV D i j := by
  first | exact @GlobalTheory.GridParDCount.parD_regular_card | exact GlobalTheory.GridParDCount.parD_regular_card | (intros; apply GlobalTheory.GridParDCount.parD_regular_card <;> assumption)
