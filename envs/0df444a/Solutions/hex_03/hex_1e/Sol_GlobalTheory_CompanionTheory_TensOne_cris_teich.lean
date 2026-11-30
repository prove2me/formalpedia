-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensOne.cris_teich
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T22:01:37.820626+00:00
-- url     : https://prove2.me/submissions/21833fd3-9b51-4a40-98f7-d0ba35efd7c7

import Mathlib
import Definitions.hex_bb.hex_01.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ConstantCoeffSurjective
import Definitions.hex_e1.hex_76.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_GaloisTwistIdentitySection
import Definitions.hex_9e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodRingComparisonOfBaseStatement
import Definitions.hex_5f.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRingAdicCompletePrimeRegular
import Definitions.hex_48.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionSurjectiveAdditiveLinearStatement
import Definitions.hex_9c.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExpansionEqZeroIffCoeffsMemStatement
import Definitions.hex_24.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorLiftKernelModPrime
import Theorems.hex_e6.hex_12.Thm_GlobalTheory_CompanionTheory_TensOne_sW_base
import Theorems.hex_1b.hex_0b.Thm_CrystallineSemistableComparison_PAlg_aTo1_coeff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.PAlg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensOne
open TensorProduct
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.TensOne
theorem _root_.solution (a : Ob l) :
    (base (l := l)).cris 1 (algebraMap (Ainf l) (Acris l) (WittVector.teichmuller l a)) =
      (base (l := l)).aTo1 a := by
  have h1 := (base (l := l)).aTo1_coeff (WittVector.teichmuller l a)
  rw [WittVector.teichmuller_coeff_zero] at h1
  have h2 := (base (l := l)).cris_algebraMap 1 (WittVector.teichmuller l a)
  rw [sW_base] at h2
  rw [h1]
  exact h2
end GlobalTheory.CompanionTheory.TensOne
