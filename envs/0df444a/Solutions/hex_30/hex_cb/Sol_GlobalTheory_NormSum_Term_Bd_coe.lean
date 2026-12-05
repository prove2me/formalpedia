-- Prove2me | solution 1 for GlobalTheory.NormSum.Term.Bd.coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T23:44:33.912636+00:00
-- url     : https://prove2.me/submissions/5dc4383a-c783-4f33-b0f6-f03b023b277a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_b1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JetsTorsionTranslatesCmThetaProductStatement
import Definitions.hex_f2.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslatesStatement
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_cb.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicValuationThetaKernelJetBound
import Theorems.hex_d4.hex_cd.Thm_GlobalTheory_NormSum_Term_lamC_coe
import Theorems.hex_cb.hex_3e.Thm_Formalism_L2_KerInert_Sigma_lamC_coe
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5a.hex_9b.Thm_GlobalTheory_EvenTheta_lamC_coe
import Theorems.hex_e2.hex_0f.Thm_GlobalTheory_ModelDouble_lamC_coe
import Theorems.hex_04.hex_dc.Thm_GlobalTheory_ProductJets_lamC_coe
import Theorems.hex_f9.hex_8d.Thm_GlobalTheory_SerTransport_lamC_coe
import Theorems.hex_5c.hex_de.Thm_GlobalTheory_ThetaPar_ModelPoint_lamC_coe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Term
variable {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]}
namespace GlobalTheory.NormSum.Term
namespace Bd
theorem _root_.solution {B : ℝ} {x : Qbar} (h : ‖lam x‖ ≤ B) : Bd lam B (x : ℂ) :=
  ⟨x.2, by rwa [lamC_coe]⟩
end Bd
end GlobalTheory.NormSum.Term
