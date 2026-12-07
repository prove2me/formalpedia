-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitNarrow.ramMaps_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:19:47.165297+00:00
-- url     : https://prove2.me/submissions/602a577f-ccf5-4d28-bdc0-fbc19a217e17

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_7a.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCharOfCondLE
import Theorems.hex_d6.hex_c6.Thm_GlobalTheory_CompanionTheory_SplitNarrow_onto_of_irred
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c8.hex_a5.Thm_GlobalTheory_SplitFlip_omA_mem_SB
import Theorems.hex_2a.hex_b8.Thm_GlobalTheory_SplitFlip_omB_mem_SB
import Theorems.hex_05.hex_db.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__add_46858b977870
import Theorems.hex_54.hex_8a.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__equiv_af2fce689a22
import Theorems.hex_82.hex_c0.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__inv_190769985e0c
import Theorems.hex_f8.hex_ca.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__mem_26990a9e18df
import Theorems.hex_c0.hex_60.Thm_P2M_PositivityTheory_ThK_SplitLoc_pRam__ne_zero_c6d211ba8a20
import Theorems.hex_17.hex_3b.Thm_PositivityTheory_ThK_SplitLoc_Unr_onto_of_irred
import Theorems.hex_5c.hex_0f.Thm_PositivityTheory_ThK_SplitLoc_onto_of_irred
import Theorems.hex_1b.hex_fb.Thm_PositivityTheory_ThK_SplitLoc_pRam_add
import Theorems.hex_c3.hex_f6.Thm_PositivityTheory_ThK_SplitLoc_pRam_equiv
import Theorems.hex_15.hex_db.Thm_PositivityTheory_ThK_SplitLoc_pRam_inv
import Theorems.hex_0f.hex_f7.Thm_PositivityTheory_ThK_SplitLoc_pRam_mem
import Theorems.hex_48.hex_9f.Thm_PositivityTheory_ThK_SplitLoc_pRam_ne_zero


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
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
namespace GlobalTheory.CompanionTheory.SplitNarrow
theorem _root_.solution (hI : IndIrredNarrow) : RamMaps := by
  intro k _ _ _ _ _ _ a a' ϖ α β ν H hν
  exact ⟨fun _ h _ h₁ c => pRam_add H hν h h₁ c, fun _ h _ h₁ c => pRam'_add H h h₁ c, fun _ h => pRam_mem H hν h,
    fun _ h => pRam'_mem H h, fun _ h g => pRam_inv H hν h g, fun Ψ _ g => pRam'_inv Ψ g, fun Φ _ h => pRam_equiv Φ h,
    fun Ψ _ h => pRam'_equiv Ψ h,
    onto_of_irred hI H _ (fun _ h _ h₁ c => pRam_add H hν h h₁ c) (fun _ h => pRam_mem H hν h)
      (fun Φ h h₁ => ⟨_, omA_mem_SB ν β 1 h₁ h, pRam_equiv Φ h₁⟩) (pRam_ne_zero H),
    onto_of_irred hI H _ (fun _ h _ h₁ c => pRam'_add H h h₁ c) (fun _ h => pRam'_mem H h)
      (fun Ψ h h₁ => ⟨_, omB_mem_SB ν α 1 h₁ h, pRam'_equiv Ψ h₁⟩) (pRam'_ne_zero H)⟩
end GlobalTheory.CompanionTheory.SplitNarrow
