-- Prove2me | solution 1 for GlobalTheory.KZ.H3.KumFam.near_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:25:58.948223+00:00
-- url     : https://prove2.me/submissions/eda9f003-26f9-4365-ac71-de271e3b4332

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_9e.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LiftApplyOfMemAdmissibleSubalgebra
import Definitions.hex_8b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BinaryMonomialDegreeSubstExpansion
import Definitions.hex_50.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralConjugateSL2IntLawsStatement
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelAddZeroCongrStatement
import Definitions.hex_a3.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKummerCharacterAtLevelOfMemKummerModuleStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharacterAdditiveOnCongruenceStatement
import Definitions.hex_b9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelSuccReduceStatement
import Definitions.hex_26.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelIntegralMatrixConjStatement
import Definitions.hex_a3.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKummerCharacterAtLevelPadicIntSmulStatement
import Definitions.hex_16.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharactersEqOnPrincipalCongruenceStatement
import Definitions.hex_02.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCharactersInvariantCompatibleFamily
import Theorems.hex_9f.hex_85.Thm_GlobalTheory_KZ_H3_KumFam_gamma_dvd
import Theorems.hex_31.hex_17.Thm_GlobalTheory_KZ_H3_KumFam_common_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.H3 GlobalTheory.KZ.H3.KumFam
namespace GlobalTheory.KZ.H3.KumFam
theorem _root_.solution {V : Type} {k : ℕ} (φ ψ : Fin k → SL(2, ℤ) → V) (h : ∀ i, Near (φ i) (ψ i)) :
    ∃ M, 0 < M ∧ ∀ δ ∈ CongruenceSubgroup.Gamma M, ∀ i, φ i δ = ψ i δ := by
  obtain ⟨M, hM, hQ⟩ := common_level (fun i M => ∀ δ ∈ CongruenceSubgroup.Gamma M, φ i δ = ψ i δ)
    (fun _ _ _ hd hq δ hδ => hq δ (gamma_dvd hd hδ)) h
  exact ⟨M, hM, fun δ hδ i => hQ i δ hδ⟩
end GlobalTheory.KZ.H3.KumFam
