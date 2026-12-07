-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitNarrow.irred_of_setting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T01:23:25.441473+00:00
-- url     : https://prove2.me/submissions/5ba9a482-9fe2-4444-87dc-1d81c62a4096

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_7a.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCharOfCondLE
import Theorems.hex_db.hex_64.Thm_GlobalTheory_CompanionTheory_SplitNarrow_isSmoothChar_of_condLE
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_c5.hex_6e.Thm_Formalism_MainNotions_G_EpDef_lt
import Theorems.hex_d4.hex_81.Thm_GlobalTheory_HolDS_IsHolChamber_lt
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitNarrow
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict PositivityTheory.ThK.SplitAsm
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.CompanionTheory.SplitNarrow
theorem _root_.solution (hI : IndIrredNarrow) {a a' : ℕ} {ϖ : kˣ} {α β ν : kˣ →* ℂˣ} (H : HidaSetting a a' ϖ α β ν)
    (N : Submodule ℂ (GL (Fin (a + a')) k → ℂ)) (hN : N ≤ indSp a a' α β) (hst : ∀ h₁, ∀ F ∈ N, rtr h₁ F ∈ N) :
    N = ⊥ ∨ N = indSp a a' α β := by
  obtain ⟨e, h1, h2⟩ := H.cond
  exact hI k a a' α β (isSmoothChar_of_condLE h1) (isSmoothChar_of_condLE h2) H.unitα H.unitβ H.lt N hN hst
end GlobalTheory.CompanionTheory.SplitNarrow
