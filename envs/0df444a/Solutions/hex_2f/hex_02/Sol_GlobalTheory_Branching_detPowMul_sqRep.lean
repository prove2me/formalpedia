-- Prove2me | solution 1 for GlobalTheory.Branching.detPowMul_sqRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T13:18:22.849269+00:00
-- url     : https://prove2.me/submissions/a89cb214-dcf9-4637-86ca-4c5ff4e2e056

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_d7.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSystemOf
import Definitions.hex_25.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GenericDetPowMulHw
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSurjectiveDetPowMulDualWeyl
import Theorems.hex_53.hex_6d.Thm_GlobalTheory_Branching_detPow_detShift_eq
import Theorems.hex_55.hex_e6.Thm_GlobalTheory_Branching_detPowMul_coe
import Theorems.hex_49.hex_d1.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_transpose
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_24.hex_e8.Thm_GlobalTheory_Branching_genericDet_pow_mul
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_f4.hex_fd.Thm_GlobalTheory_HasLogGrowthEntries_transpose
import Theorems.hex_f4.hex_34.Thm_GlobalTheory_IsLogBounded_transpose


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU Formalism.BasicNotions Formalism.CohomologicalDescent.DepthNonnegative GlobalTheory.ExpFrame GlobalTheory.FrameAut
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.Branching
namespace GlobalTheory.Branching
theorem _root_.solution {n : ℕ} (ν : Fin n → ℕ) (c : ℤ) (lam : DomWeight n) (h : ∀ a, lam.w a = (ν a : ℤ) + c)
    (g : GL (Fin n) ℂ) (v : nablaSq ℂ n lam) :
    (detPowMul ν c lam h (GlobalTheory.Branching.sqRep ℂ n lam g v) : MvPolynomial (Fin n × Fin n) ℂ) =
      detPow ℂ n g c • Formalism.GradedWeylDivisibility.rowAct ℂ (n := n) (g : Matrix (Fin n) (Fin n) ℂ).transpose
        (detPowMul ν c lam h v : MvPolynomial (Fin n × Fin n) ℂ) := by
  rw [detPowMul_coe, detPowMul_coe, sqRep_coe, sqAct, (genericDet_pow_mul n (lastNat ν) (fun _ => 0)).2.1,
    Matrix.det_transpose, detPow_detShift_eq ν c lam h, mul_smul_comm, smul_smul]
end GlobalTheory.Branching
