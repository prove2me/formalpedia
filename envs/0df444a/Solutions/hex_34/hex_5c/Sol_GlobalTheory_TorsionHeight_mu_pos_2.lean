-- Prove2me | solution 2 for GlobalTheory.TorsionHeight.mu_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:23:50.035881+00:00
-- url     : https://prove2.me/submissions/a2331353-1eb2-4a12-8bbc-f338d6fde000

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoundMeansPosLogAreaNormalisedTheta
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_7d.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstMulLogEqNSer
import Definitions.hex_19.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaTwoTorsionBasicProperties
import Definitions.hex_9a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AlgebraicTaylorTorsionTranslateEvenTheta
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormThetaTranslateValueAtZeroPadicPeriodic
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicModelEquationTangentAtLatticeParameter
import Definitions.hex_ca.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EvenThetaEqProdSigmaStarSquareQuotient
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_88.hex_65.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeierstrassPTorsionIntegralAndDistinctMod
import Definitions.hex_23.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZeroStatement
import Definitions.hex_77.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DuplicationFormulaMaxNormEqCpUnitDiscriminantStatement
import Definitions.hex_b3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeTranslateHalfPeriodSigmaStarPowEightMulEqStatement
import Definitions.hex_74.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointLocalHeightEqOne
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_TorsionHeight_setup
import Theorems.hex_31.hex_ae.Thm_GlobalTheory_TorsionHeight_lamC_eq
import Theorems.hex_8a.hex_d1.Thm_GlobalTheory_TorsionHeight_sigmaStarTranslate_zero_ne_zero_off_lattice
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fa.hex_cb.Thm_GlobalTheory_PadicComplexIso_exists_ringEquiv_extending


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.TorsionHeight
namespace GlobalTheory.TorsionHeight
theorem _root_.solution (D : D7) (p : ℕ) [Fact p.Prime] (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (g : GL3Theta.G1 p)
    (hg : GL3Theta.At D cc δ g) (v : ℂ) (hv : InRationalLattice g.abelian₂ v) : 0 < mu g v := by
  obtain ⟨hlat, -, -, -, -, hU, -⟩ := setup D p cc δ g hg
  obtain ⟨ι, hι⟩ := GlobalTheory.PadicComplexIso.exists_ringEquiv_extending p g.lam
  unfold mu
  split_ifs with hv0
  · exact one_pos
  · have hc : GlobalTheory.ThetaTransl.cval g v ≠ 0 := by
      rw [GlobalTheory.ThetaTransl.cval, lamC_eq hι (hU v hv)]
      exact (map_ne_zero ι).2 (sigmaStarTranslate_zero_ne_zero_off_lattice hlat hv0)
    exact mul_pos (pow_pos (norm_pos_iff.2 hc) 2) (lt_of_lt_of_le one_pos (le_max_left _ _))
end GlobalTheory.TorsionHeight
