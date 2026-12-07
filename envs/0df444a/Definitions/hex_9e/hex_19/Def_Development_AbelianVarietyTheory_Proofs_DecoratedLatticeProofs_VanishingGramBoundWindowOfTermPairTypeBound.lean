-- Prove2me | Definitions.hex_9e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VanishingGramBoundWindowOfTermPairTypeBound
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VanishingGramBoundWindowOfTermPairTypeBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T12:17:39.08121+00:00
-- url     : https://prove2.me/theorems/9e194879-20d9-5647-95fb-66a149f60dbe
-- title:
--   Vanishing Gram Bound Window Of Term Pair Type Bound
-- statement:
--   Definitions and structural lemmas for Vanishing Gram Bound Window Of Term Pair Type Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VanishingGramBoundWindowOfTermPairTypeBound.lean

import Mathlib
import Definitions.hex_94.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TermSumBoundOfPairsAmplitude
import Definitions.hex_de.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TermSumBoundOfPairsAmplitudeStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PairsAmplitudeBoundOfTypeBoundStatement
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_9b.hex_dd.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_Hyp_of
import Theorems.hex_82.hex_73.Thm_Formalism_MainNotions_NonGenericAndKTwoTheorems_Hyp_of
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_7d.hex_1d.Thm_GlobalTheory_T_deg_termSumBoundOfPairsAmplitude
import Theorems.hex_85.hex_99.Thm_GlobalTheory_T_pairsAmplitudeBound_of_typeBound
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.Core.Deg
theorem vanishingGramBoundWindow_of_termPairTypeBound (hT : GlobalTheory.TypeAsm.TypeP) : VanishingGramTermsBoundWindow := by
  intro Cg cb Cu cT CT C0 hcb hcT
  obtain ⟨CH, Ch, Cp, hCH, hCh, hCp, H⟩ := hT Cg cb Cu cT CT C0 hcb hcT
  obtain ⟨C₀, H2⟩ := H (Cp + 4) le_rfl
  obtain ⟨C'₀, Cl₀, H3⟩ := H2 (max C₀ (2 * (CH + 1))) (le_max_left _ _)
  obtain ⟨Cl₁, H4⟩ := GlobalTheory.T.pairsAmplitudeBound_of_typeBound CH Ch Cp (max C₀ (2 * (CH + 1))) hCH hCh hCp (le_max_right _ _)
  refine ⟨max C'₀ 1, max Cl₀ Cl₁, fun C' Cl hC' hCl D large₂ X Y _ _ u hTies _ h0 hC hAbs => ?_⟩
  have hK2 : Formalism.MainNotions.NonGenericAndKTwoTheorems.KTwoHypotheses D large₂ C' Cl Cg cb Cu cT CT C0 :=
    Formalism.MainNotions.NonGenericAndKTwoTheorems.Hyp_of D large₂ C' Cl Cg cb Cu cT CT C0 h0.2.1 h0.1 h0.2.2 ((le_max_right _ _).trans hC')
  have hType := H3 C' Cl ((le_max_left _ _).trans hC') ((le_max_left _ _).trans hCl) D large₂ X Y u hTies hK2 hC
  have hPairs := H4 C' Cl Cg cb Cu cT CT C0 D large₂ X Y u ((le_max_right _ _).trans hCl) hK2 hC hType
  exact GlobalTheory.T.deg_termSumBoundOfPairsAmplitude C' Cl Cg cb Cu cT CT C0 D large₂ X Y u hK2 hC hAbs hPairs
example : GlobalTheory.TypeAsm.TypeP → GlobalTheory.Core.Deg.VanishingGramTermsBoundWindow := vanishingGramBoundWindow_of_termPairTypeBound
end GlobalTheory.Core.Deg


