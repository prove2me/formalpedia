-- Prove2me | solution 1 for GlobalTheory.AdForm.HalfASign.char_symplO_halfA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:38.081606+00:00
-- url     : https://prove2.me/submissions/f82b419a-d7fa-42bd-b275-7faa5299d2a1

import Mathlib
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
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_9d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ConjPEqCP
import Definitions.hex_f3.hex_09.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EmbHInjective
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_40.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrincipalFractionalIntegralIdempotentSum
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_4c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AlVEmbHEqNegOneZpow
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_f8.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StdCharSymplecticHalfPeriodLatticeEqOne
import Definitions.hex_b7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NotIsConjPlOfIdemSum
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_03.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SemicharacterSqEqOneOnHalfA
import Theorems.hex_ad.hex_6f.Thm_GlobalTheory_AdForm_HalfASign_compP_mem
import Theorems.hex_46.hex_fe.Thm_GlobalTheory_AdForm_HalfASign_compC_mem
import Theorems.hex_0c.hex_61.Thm_GlobalTheory_AdForm_HalfASign_map_mul_incA
import Theorems.hex_26.hex_44.Thm_GlobalTheory_AdForm_HalfASign_symplO_split
import Theorems.hex_d8.hex_99.Thm_GlobalTheory_AdForm_HalfASign_exists_den
import Theorems.hex_d4.hex_3e.Thm_GlobalTheory_AdForm_HalfASign_off_den_int
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_30.hex_dc.Thm_Formalism_FourierDecayAlt_P_B4_cast_ne_zero
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_3b.hex_98.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_std
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_35.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_compC
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_b8.hex_66.Thm_Formalism_FourierDecayAlt_P_Mx7_compC
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_84.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationBoundaryCriterion_CompactFixesLatticeTheory_AdeleIntA_exists_den
import Theorems.hex_6b.hex_25.Thm_Formalism_L2_LamCM_A2_exists_den
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_31.hex_a9.Thm_Formalism_MainNotions_BridgeLemma_exists_den
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d2.hex_75.Thm_GlobalTheory_AdForm_HalfPairing_toMatrix_mem_latRat
import Theorems.hex_ea.hex_b4.Thm_GlobalTheory_AdelicU_SelfDual_exists_den
import Theorems.hex_f7.hex_be.Thm_GlobalTheory_Doubling_adele_ext
import Theorems.hex_67.hex_b2.Thm_GlobalTheory_DualLat_exists_den
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0b.hex_b4.Thm_GlobalTheory_LatLocBasis_one_mem_intAf
import Theorems.hex_0d.hex_a7.Thm_GlobalTheory_LatVacSign_symplO_smul_smul
import Theorems.hex_29.hex_54.Thm_GlobalTheory_LatVac_char_sympl_eq_one
import Theorems.hex_ad.hex_5c.Thm_GlobalTheory_LatVac_finPart_incA
import Theorems.hex_17.hex_b8.Thm_GlobalTheory_LatVac_finPart_pair
import Theorems.hex_03.hex_e4.Thm_GlobalTheory_LatVac_finTens_mem_latO
import Theorems.hex_ae.hex_53.Thm_GlobalTheory_LatVac_infPart_pair
import Theorems.hex_69.hex_47.Thm_GlobalTheory_LatVac_one_mem_intAf
import Theorems.hex_1b.hex_80.Thm_GlobalTheory_LatticeStable_smul_mem_latO
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_d9.hex_d8.Thm_GlobalTheory_PlaceIdem_adele_ext
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_fd.hex_d9.Thm_GlobalTheory_PlaceVec_idemSum_infPart
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_06.hex_74.Thm_GlobalTheory_PlaceVec_infPart_cA
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_8e.hex_76.Thm_GlobalTheory_SW_CharLink_exists_den
import Theorems.hex_79.hex_64.Thm_GlobalTheory_SW_FourierJ_exists_den
import Theorems.hex_c2.hex_3f.Thm_GlobalTheory_SW_LinChange_exists_den
import Theorems.hex_d3.hex_19.Thm_GlobalTheory_SplitScalar_adele_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_SuppLocal_adele_ext
import Theorems.hex_d8.hex_65.Thm_PI_WAU_exists_den
import Theorems.hex_61.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_hcc
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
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
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.HalfASign
open GlobalTheory.LatVac
set_option maxHeartbeats 4000000
namespace GlobalTheory.AdForm.HalfASign
theorem _root_.solution : ∀ (D : D7) (ψ : AddChar (AF D.host.F) ℂ) (θ : InfFam D) (S T : HSp D) (δ : ℂ) (sc : ℝ), StdPair θ S T δ sc ψ → ∀ (e : AE D) (SS : Finset (Formalism.L2.DIV.Pl D.host.E)), IsIdemSum e SS → (∀ Q ∈ SS, ((D.host.QS * D.host.q * D.host.d : ℕ) : 𝓞 D.host.E) ∉ Q.asIdeal) → ∀ (N : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)) (N' : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)), IsSelfDualC S N → IsSelfDualC T N' → ∀ (c : ℕ), 0 < c → Odd c → ∀ x' ∈ halfAO SS (perO (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) N N') c, ∀ y' ∈ halfAO SS (perO (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) N N') c, ψ (symplO S T (finTens 1 (LinearMap.toMatrix' y')) (finTens 1 (LinearMap.toMatrix' x'))) = 1 := by
  intro D ψ θ S T δ sc hP e SS hE h2qd N N' hN hN' c hc hcQ x' hx y' hy
  have hinf : infPart D e = 0 := GlobalTheory.PlaceVec.idemSum_infPart hE
  have hinfc : infPart D (cA D e) = 0 := GlobalTheory.PlaceVec.infPart_cA hinf
  have h1 : e * e = e := GlobalTheory.PlaceVec.idemSum_mul_self hE
  have h2 : e * cA D e = 0 := hE.2
  have hcE : (c : D.host.E) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have tm : ∀ (a : D.host.E) (z : Formalism.L2.Col.HomE D.host.E S.rank T.rank), LinearMap.toMatrix' (a • z) = a • LinearMap.toMatrix' z :=
    fun a z => LinearEquiv.map_smul _ a z
  have compE : ∀ z : Formalism.L2.Col.HomE D.host.E S.rank T.rank, e • finTens 1 (LinearMap.toMatrix' z) =
      incA D (c : D.host.E)⁻¹ • ((LinearMap.toMatrix' ((c : D.host.E) • z)).map fun r => e * incA D r) := by
    intro z
    rw [← map_mul_incA hinf, tm]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul (incA D), mul_left_comm e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hcE, map_one, one_mul]
  have compC : ∀ z : Formalism.L2.Col.HomE D.host.E S.rank T.rank, cA D e • finTens 1 (LinearMap.toMatrix' z) =
      incA D (c : D.host.E) • ((LinearMap.toMatrix' ((c : D.host.E)⁻¹ • z)).map fun r => cA D e * incA D r) := by
    intro z
    rw [← map_mul_incA hinfc, tm]
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
      map_mul (incA D), mul_left_comm (cA D e), ← mul_assoc, ← map_mul, mul_inv_cancel₀ hcE, map_one, one_mul]
  have hoe : (1 - e - cA D e) * e = 0 := by
    rw [sub_mul, sub_mul, one_mul, h1, mul_comm (cA D e), h2, sub_self, sub_zero]
  have ho : (1 - e - cA D e) * (1 - e - cA D e) = 1 - e - cA D e := by
    have h1' : cA D e * cA D e = cA D e := by rw [← map_mul, h1]
    linear_combination h1 + h1' + 2 * h2
  have compO : ∀ z ∈ halfAO SS (perO (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) N N') c,
      (1 - e - cA D e) • finTens 1 (LinearMap.toMatrix' z) ∈
        (latO S T (N : Set (Fin S.rank → D.host.E)) (N' : Set (Fin T.rank → D.host.E)) fun _ => True) := by
    intro z hz
    obtain ⟨r, hr0, hrz, hrQ⟩ := exists_den hc hz
    have hrE : (r : D.host.E) ≠ 0 := fun h => hr0 (by exact_mod_cast h)
    have hrz' : (r : D.host.E) • z ∈ perO (D.host.AA0 : Submodule (𝓞 D.host.E) D.host.E) N N' := by
      rwa [← algebraMap_smul D.host.E] at hrz
    have hB : ((1 - e - cA D e) * incA D ((r : D.host.E))⁻¹) •
        GlobalTheory.LatVac.finTens 1 (LinearMap.toMatrix' ((r : D.host.E) • z)) ∈
        latO S T (N : Set (Fin S.rank → D.host.E)) (N' : Set (Fin T.rank → D.host.E)) fun _ => True :=
      GlobalTheory.LatticeStable.smul_mem_latO D S T _ _ _ _ (off_den_int D e SS hE r hr0 hrQ) _
        (GlobalTheory.LatVac.finTens_mem_latO (GlobalTheory.LatVac.one_mem_intAf _)
          (GlobalTheory.AdForm.HalfPairing.toMatrix_mem_latRat hP.cc hN hrz'))
    have e2 : incA D ((r : D.host.E))⁻¹ • finTens 1 (LinearMap.toMatrix' ((r : D.host.E) • z)) =
        finTens 1 (LinearMap.toMatrix' z) := by
      rw [tm]
      ext i j
      rw [Matrix.smul_apply, smul_eq_mul, finTens, finTens, Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
      refine GlobalTheory.SplitScalar.adele_ext ?_ ?_
      · rw [RingHom.map_mul, infPart_pair, infPart_pair, mul_zero]
      · rw [RingHom.map_mul, finPart_incA, finPart_pair, finPart_pair, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          inv_mul_cancel_left₀ hrE]
    rwa [mul_smul, e2] at hB
  have sc1 : ∀ u v : WO S T, symplO S T (incA D (c : D.host.E)⁻¹ • u) (incA D (c : D.host.E) • v) = symplO S T u v := by
    intro u v
    rw [GlobalTheory.LatVacSign.symplO_smul_smul, star_natCast, inv_mul_cancel₀ hcE, mul_one]
    rfl
  have sc2 : ∀ u v : WO S T, symplO S T (incA D (c : D.host.E) • u) (incA D (c : D.host.E)⁻¹ • v) = symplO S T u v := by
    intro u v
    rw [GlobalTheory.LatVacSign.symplO_smul_smul, star_inv₀, star_natCast, mul_inv_cancel₀ hcE, mul_one]
    rfl
  have hcc := hP.cc
  rw [symplO_split h1 h2, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, compE y', compC x', compC y', compE x', sc1, sc2,
    char_sympl_eq_one hP.std hN hN' (compP_mem D hcc S T e SS hE N N' hN c hc y' hy) (compC_mem D hcc S T e SS hE N N' hN c hc x' hx),
    char_sympl_eq_one hP.std hN hN' (compC_mem D hcc S T e SS hE N N' hN c hc y' hy) (compP_mem D hcc S T e SS hE N N' hN c hc x' hx),
    char_sympl_eq_one hP.std hN hN' (compO y' hy) (compO x' hx), mul_one, mul_one]
end GlobalTheory.AdForm.HalfASign
