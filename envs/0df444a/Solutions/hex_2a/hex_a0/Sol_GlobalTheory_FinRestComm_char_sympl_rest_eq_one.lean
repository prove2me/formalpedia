-- Prove2me | solution 1 for GlobalTheory.FinRestComm.char_sympl_rest_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T15:28:53.675524+00:00
-- url     : https://prove2.me/submissions/2e6cfbb8-f27c-4b2d-bd26-512eedd3b80a

import Mathlib
import Definitions.hex_cf.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfAComponentsMemCompletedLatticeOffPrimesStatement
import Definitions.hex_a5.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HalfBComponentsMemCompletedLatticeOffConjStatement
import Definitions.hex_dd.hex_88.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SplitPart
import Definitions.hex_fb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GaussianReadingFiniteRationalHeisenbergTranslateStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmAtSmulRight
import Definitions.hex_5a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_EventuallyFinEqOne
import Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_2e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaSupportInDivLattice
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_8c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergOperatorFinitePartLatticeVacuumSign
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirst
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_59.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharSymplecticFinitePartRestEqOne
import Theorems.hex_81.hex_87.Thm_GlobalTheory_FinRestComm_infPart_of_idemSum
import Theorems.hex_ac.hex_00.Thm_GlobalTheory_FinRestComm_smul_rest_eq_zero
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_15.hex_04.Thm_GlobalTheory_LatVac_symplHom_apply
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_7b.hex_6d.Thm_GlobalTheory_PlaceModel_symplO_smul
import Theorems.hex_2a.hex_ef.Thm_GlobalTheory_PlaceModel_symplO_zero_left
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_24.hex_75.Thm_GlobalTheory_SplitScalar_symplO_smul
import Theorems.hex_d8.hex_27.Thm_GlobalTheory_SplitScalar_symplO_zero_left
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_5d.hex_68.Thm_GlobalTheory_T_halfA_components_mem_completedLattice_offPrimes
import Theorems.hex_83.hex_10.Thm_GlobalTheory_T_halfB_components_mem_completedLattice_offConj
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker Formalism.UG
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.Core.Rk GlobalTheory.AdForm
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinRestComm
variable {D : D7}
namespace GlobalTheory.FinRestComm
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (δ : ℂ) (sc : ℝ), StdPair θ S T δ sc ψ → ∀ (e : AE D) (SS : Finset (Formalism.L2.DIV.Pl D.host.E)), IsIdemSum e SS → (∀ Q ∈ SS, ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) ∉ Q.asIdeal) → ∀ (N : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S N → IsSelfDualC T N' → ∀ (c : ℕ), 0 < c → Odd c → ∀ x' ∈ halfAO SS (perO (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) N N') c, ∀ y' ∈ halfBO SS (perO (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) N N') c, ψ (symplO S T ((GlobalTheory.VacUnique.finRat S T (LinearMap.toMatrix' x')) - ((LinearMap.toMatrix' x').map fun r => e * incA D r)) (GlobalTheory.VacUnique.finRat S T (LinearMap.toMatrix' y'))) = 1 := by
  intro D ψ θ S T δ sc hP e SS hI h2 N N' hN hN' c hc hcP x' hx' y' hy'
  have hZ := GlobalTheory.T.halfA_components_mem_completedLattice_offPrimes D ψ θ S T δ sc hP e SS hI h2 N N' hN hN' c hc hcP x' hx'
  have hY := GlobalTheory.T.halfB_components_mem_completedLattice_offConj D ψ θ S T δ sc hP e SS hI h2 N N' hN hN' c hc hcP y' hy'
  have heZ := smul_rest_eq_zero (S := S) (T := T) (GlobalTheory.PlaceDatum.idemSum_mul_self hI) (infPart_of_idemSum hI)
    (LinearMap.toMatrix' x')
  have hsplit : GlobalTheory.VacUnique.finRat S T (LinearMap.toMatrix' y') =
      (GlobalTheory.VacUnique.finRat S T (LinearMap.toMatrix' y') -
        (LinearMap.toMatrix' y').map (fun r => cA D e * incA D r)) +
      cA D e • (LinearMap.toMatrix' y').map (incA D) := by
    have : (LinearMap.toMatrix' y').map (fun r => cA D e * incA D r) =
        cA D e • (LinearMap.toMatrix' y').map (incA D) := Matrix.ext fun i j => rfl
    rw [this, sub_add_cancel]
  rw [hsplit, ← GlobalTheory.LatVac.symplHom_apply, map_add, AddChar.map_add_eq_mul, GlobalTheory.LatVac.symplHom_apply,
    GlobalTheory.LatVac.symplHom_apply, ← GlobalTheory.SplitScalar.symplO_smul, heZ, GlobalTheory.SplitScalar.symplO_zero_left,
    AddChar.map_zero_eq_one, mul_one]
  exact GlobalTheory.LatVac.char_sympl_eq_one hP.std hN hN' hZ hY
end GlobalTheory.FinRestComm
