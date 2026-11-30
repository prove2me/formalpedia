-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ExpandKer.aTo1_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:33:03.58213+00:00
-- url     : https://prove2.me/submissions/f832e5a6-1ea1-4848-8a99-cda08a7e80f2

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_48.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionSurjectiveAdditiveLinearStatement
import Definitions.hex_b5.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineFiltrationMultiplicativeStatement
import Definitions.hex_84.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GradedFiltrationGeneratedByDividedXiStatement
import Definitions.hex_ec.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SharpSurjectiveKerSpan
import Definitions.hex_c9.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMem
import Theorems.hex_1b.hex_0b.Thm_CrystallineSemistableComparison_PAlg_aTo1_coeff
import Theorems.hex_e0.hex_5b.Thm_CrystallineSemistableComparison_PAlg_xi_coeff_zero
import Theorems.hex_6c.hex_08.Thm_GlobalTheory_T_crystalline_filtration_multiplicative
import Theorems.hex_1c.hex_47.Thm_GroundTheory_PAdicHodge_AInf_xi_coeff_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ExpandKer
variable {l : ℕ} [Fact l.Prime] (A : PAlg l)
namespace GlobalTheory.CompanionTheory.ExpandKer
theorem _root_.solution : A.aTo1 A.pi = -A.dxi 1 1 := by
  obtain ⟨-, -, hfac, -⟩ := GlobalTheory.T.crystalline_filtration_multiplicative A
  have h1 : A.dxi0 1 = algebraMap A.W A.Acr0 A.xi := by
    simpa using hfac 1
  have h2 : A.dxi 1 1 = A.toAcr 1 A.xi := by
    change A.mkAcr 1 (A.dxi0 1) = A.mkAcr 1 (algebraMap A.W A.Acr0 A.xi)
    rw [h1]
  rw [h2, ← A.aTo1_coeff, A.xi_coeff_zero, map_neg, neg_neg]
end GlobalTheory.CompanionTheory.ExpandKer
