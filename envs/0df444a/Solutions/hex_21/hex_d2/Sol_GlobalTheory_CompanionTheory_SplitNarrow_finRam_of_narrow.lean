-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SplitNarrow.finRam_of_narrow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:41:15.970848+00:00
-- url     : https://prove2.me/submissions/aa936763-b89d-4bf6-a1e6-3eb16850dd4b

import Mathlib
import Definitions.hex_9e.hex_00.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_KCoinvOfDict
import Definitions.hex_2e.hex_62.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_SoCoinvariantsOfBernstein
import Definitions.hex_a9.hex_6b.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_RamifiedMultiplicityOneOfBernstein
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
import Definitions.hex_7a.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCharOfCondLE
import Theorems.hex_fd.hex_10.Thm_GlobalTheory_CompanionTheory_SplitNarrow_indIrredNarrow_of
import Theorems.hex_2a.hex_ff.Thm_GlobalTheory_CompanionTheory_SplitNarrow_ramMaps_of
import Theorems.hex_ca.hex_60.Thm_GlobalTheory_CompanionTheory_SplitNarrow_finRam_of
import Theorems.hex_ff.hex_b4.Thm_PositivityTheory_KCo_action_uniqueness
import Theorems.hex_95.hex_3c.Thm_PositivityTheory_ThK_SplitAsm_finRam_of
import Theorems.hex_5b.hex_30.Thm_PositivityTheory_ThK_SplitAsm_split_character_facts
import Theorems.hex_04.hex_af.Thm_PositivityTheory_ThK_SplitDict_ramified_map_ne_zero
import Theorems.hex_a4.hex_58.Thm_PositivityTheory_ThK_SplitDict_split_place_dictionary
import Theorems.hex_d9.hex_49.Thm_PositivityTheory_ThK_SplitLoc_ramMaps_of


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
namespace GlobalTheory.CompanionTheory.SplitNarrow
theorem _root_.solution :
    (∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (a b : ℕ)
      (χ₁ χ₂ : kˣ →* ℂˣ), IsSmoothChar χ₁ → IsSmoothChar χ₂ → IsUnitaryChar χ₁ → IsUnitaryChar χ₂ →
      (a ≠ b ∨ χ₁ ≠ χ₂) → (prod₂ (detRep (Fin a) χ₁) (detRep (Fin b) χ₂)).IsIrreducible) → PositivityTheory.ThK.FinRam :=
  fun NB => finRam_of (ramMaps_of (indIrredNarrow_of NB)) ramified_map_ne_zero (indIrredNarrow_of NB) split_place_dictionary
    PositivityTheory.KCo.action_uniqueness split_character_facts
end GlobalTheory.CompanionTheory.SplitNarrow
