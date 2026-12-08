-- Prove2me | solution 1 for GlobalTheory.IdeleAA.chi_tmul_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:07:42.860864+00:00
-- url     : https://prove2.me/submissions/bb1036ee-f191-4355-84d2-dd5ec84377b4

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_f2.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostInt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FactPrincipalDatum
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_20.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardCharacterConductorAlmostAll
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealLocalGeneratorAtBasePrimeStatement
import Definitions.hex_78.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealGeneratedByOneAlmostEverywhereStatement
import Definitions.hex_b0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FinitePartTraceCharacterIdempotentInverseDiffere
import Theorems.hex_88.hex_db.Thm_GlobalTheory_IdeleAA_trace_int_of_dual
import Theorems.hex_9a.hex_91.Thm_Formalism_FourierDecayAlt_P_A6x8_Adic_approx
import Theorems.hex_cc.hex_b4.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Adic_approx
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_24.hex_92.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_approx
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0f.hex_68.Thm_Formalism_FourierDecayAlt_P_Qx6_ev_ne
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_ba.hex_c8.Thm_Formalism_FourierDecayAlt_P_S6x6_approx
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_45.Thm_Formalism_L2_NCov_chi_add
import Theorems.hex_f5.hex_0b.Thm_Formalism_L2_NCov_chi_int
import Theorems.hex_fd.hex_3d.Thm_GlobalTheory_FinPl_Conductor_approx
import Theorems.hex_db.hex_de.Thm_GlobalTheory_FinPl_Conductor_chi_add
import Theorems.hex_3b.hex_b3.Thm_GlobalTheory_FinPl_Conductor_chi_int
import Theorems.hex_97.hex_4b.Thm_GlobalTheory_FinPl_Conductor_chi_rat
import Theorems.hex_01.hex_1a.Thm_GlobalTheory_FinPl_Conductor_chi_zero
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_FinPl_Conductor_ev_ne
import Theorems.hex_f4.hex_0c.Thm_GlobalTheory_FinPl_Conductor_ev_same
import Theorems.hex_c9.hex_a6.Thm_GlobalTheory_FinPl_Conductor_lift_mem
import Theorems.hex_e2.hex_6f.Thm_GlobalTheory_FinPl_Conductor_mul_mem_int
import Theorems.hex_15.hex_ae.Thm_GlobalTheory_FinPl_Conductor_psiE_eq_chi
import Theorems.hex_89.hex_2a.Thm_GlobalTheory_FinPl_Conductor_tmul_mem
import Theorems.hex_41.hex_c5.Thm_GlobalTheory_IntDense_addChar_eq_one_of_integral
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_ec.hex_82.Thm_GlobalTheory_LatVac_approx
import Theorems.hex_d7.hex_a8.Thm_GlobalTheory_LatVac_char_rat
import Theorems.hex_74.hex_1f.Thm_GlobalTheory_LatVac_trace_tmul
import Theorems.hex_a2.hex_75.Thm_GlobalTheory_Mem_ClassFinite_mul_mem_int
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_6f.hex_26.Thm_GlobalTheory_SelfDualAt_algebraMap_placeIdempotent_mul
import Theorems.hex_80.hex_4e.Thm_GlobalTheory_SelfDualAt_cA_alg
import Theorems.hex_59.hex_58.Thm_GlobalTheory_SelfDualAt_evalV_indP
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel IsLocalRing GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.FinPl
open IsDedekindDomain NumberField
open scoped TensorProduct
noncomputable section
open Classical
set_option synthInstance.maxHeartbeats 160000
open GlobalTheory GlobalTheory.IdeleAA
open GlobalTheory.SelfDualAt (cP indP evalV_indP algebraMap_placeIdempotent_mul cA_alg)
open GlobalTheory.FinPl.Conductor (chi chi_add chi_zero psiE_eq_chi approx tmul_mem mul_mem_int lift_mem chi_rat chi_int ev_same ev_ne)
variable {D : D7}
namespace GlobalTheory.IdeleAA
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {γ : Af D.host.F}
    (hγ : γ ∈ intAf D.host.F) {d : D.host.E} (hd : d ∈ Dual D) : chi ψ (γ ⊗ₜ[D.host.F] d) = 1 := by
  rw [chi, GlobalTheory.LatVac.trace_tmul]
  refine GlobalTheory.IntDense.addChar_eq_one_of_integral D.host.F ψ hψ.1.1 _ (fun a => ?_) _ hγ
  rw [← smul_eq_mul, ← map_smul, GlobalTheory.LatVac.char_rat hψ]
  have hi : IsIntegral ℤ (algebraMap D.host.F D.host.E (a : D.host.F)) :=
    a.isIntegral_coe.map (IsScalarTower.toAlgHom ℤ D.host.F D.host.E)
  obtain ⟨n, hn⟩ := trace_int_of_dual hd ⟨_, hi⟩
  refine ⟨n, ?_⟩
  rw [← hn, Algebra.smul_def, mul_comm]
  rfl
end GlobalTheory.IdeleAA
