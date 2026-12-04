-- Prove2me | solution 1 for UpperTheory.lattice_pairs_odd_degree_isometric
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T13:15:23.849402+00:00
-- url     : https://prove2.me/submissions/df837aaa-1248-4632-92fa-ff6ed3a31f41

import Mathlib
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_ec.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_StdBases
import Definitions.hex_82.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_BeData
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsConstantCoeffOne
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
import Definitions.hex_fd.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SubstUnitaryLogarithmicCoordinatesStatement
import Definitions.hex_1b.hex_be.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsUnitQuotientOfNormOneUnramifiedUltrametric
import Definitions.hex_2d.hex_a7.Def_Development_AutomorphicArithmetic_OrbitLabellings_IntegralMvExpSumLogSOfOddPeriod
import Definitions.hex_f0.hex_a4.Def_Development_AutomorphicArithmetic_OrbitLabellings_StdSeriesOrbitCoordinateChangeOfOddInert
import Definitions.hex_0e.hex_8c.Def_Development_AutomorphicArithmetic_OrbitLabellings_LatticePairsOddDegreeIsometric
import Theorems.hex_3c.hex_9d.Thm_Formalism_BasicNotions_posPl_add
import Theorems.hex_3f.hex_ec.Thm_Formalism_BasicNotions_posPl_period
import Theorems.hex_35.hex_d8.Thm_Formalism_BasicNotions_posPl_zero
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_0c.hex_c1.Thm_Formalism_FG_InjVAux_HasOrd_add
import Theorems.hex_e6.hex_18.Thm_Formalism_FG_InvIntVAux_Low_add
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_b6.hex_48.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_add
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_c3.hex_db.Thm_Formalism_L2_Th1_E_AnaSysW_Rd_add
import Theorems.hex_28.hex_3b.Thm_Formalism_L2_Th1_E_AnaSys_Rd_add
import Theorems.hex_47.hex_63.Thm_Formalism_L2_Th1_E_TransW_Sim_refl
import Theorems.hex_f3.hex_36.Thm_Formalism_L2_Th1_E_TransW_Sim_symm
import Theorems.hex_49.hex_3d.Thm_Formalism_L2_Th1_E_TransW_Sim_trans
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_f2.hex_51.Thm_Formalism_L2_Th1_F_TaylorWp_T_add
import Theorems.hex_3c.hex_0b.Thm_Formalism_L2_Th1_F_Universal_IsU_add
import Theorems.hex_fc.hex_9e.Thm_Formalism_L2_Th1_F_Universal_IsU_congr
import Theorems.hex_68.hex_8a.Thm_Formalism_LT_InvIntP_Low_add
import Theorems.hex_5d.hex_73.Thm_Formalism_MainNotions_OrbitPlaces_VGe_add
import Theorems.hex_2c.hex_fa.Thm_Formalism_MainNotions_OrbitPlaces_VGe_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cd.hex_7f.Thm_Formalism_ThetaLiftIndependence_DefiniteClassRepresentatives_exists_reps
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_KerStd_HypPair_symm
import Theorems.hex_f5.hex_d5.Thm_GlobalTheory_T_subst_unitary_logarithmic_coordinates
import Theorems.hex_44.hex_7d.Thm_KStar_Cstarloc_restr_apply
import Theorems.hex_b6.hex_4f.Thm_KStar_Cstarloc_unitForm_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_64.hex_0b.Thm_UpperTheory_exists_unit_quotient_of_normOne_unramified_ultrametric
import Theorems.hex_2a.hex_cd.Thm_UpperTheory_integral_mvExp_sum_logS_of_odd_period
import Theorems.hex_f5.hex_58.Thm_UpperTheory_stdSeries_orbit_coordinate_change_of_odd_inert
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] KStar.Cstarloc.restr_apply
attribute [local simp] KStar.Cstarloc.unitForm_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd UpperTheory.G2 Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
namespace UpperTheory.LinearSubstitutionRepresentatives
private lemma exists_reps {Lt : Type} [Fintype Lt] {i : ℕ} [NeZero i] {pos : Lt → ℕ → Lt} (hp : IsPos i pos) :
    ∃ R : Finset Lt, ∀ z, ∃! r, r ∈ R ∧ ∃ e : ℕ, pos r e = z := by
  have hmul : ∀ z k, pos z (i * k) = z := fun z k => by
    induction k with
    | zero => rw [mul_zero, hp.zero]
    | succ k ih => rw [mul_add, mul_one, ← hp.add, ih, hp.period]
  let S : Setoid Lt :=
    { r := fun a b => ∃ e : ℕ, pos a e = b
      iseqv :=
        { refl := fun a => ⟨0, hp.zero a⟩
          symm := by
            rintro a _ ⟨e, rfl⟩
            obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne i)
            refine ⟨j * e, ?_⟩
            rw [hp.add, show e + j * e = i * e by rw [hj, Nat.succ_mul, add_comm], hmul]
          trans := by
            rintro a _ _ ⟨e, rfl⟩ ⟨f, rfl⟩
            exact ⟨e + f, (hp.add a e f).symm⟩ } }
  refine ⟨Finset.univ.image fun z => (Quotient.mk S z).out, fun z => ⟨(Quotient.mk S z).out,
    ⟨Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩, Quotient.mk_out (s := S) z⟩, ?_⟩⟩
  rintro r ⟨hr, hz⟩
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 hr
  have h : Quotient.mk S (Quotient.mk S w).out = Quotient.mk S z := Quotient.sound hz
  rw [Quotient.out_eq] at h
  rw [h]
private lemma subst_lin_comp {K n m τ : Type} [Field K] [Fintype n] [Fintype m] (γ : n → m → K)
    (a : m → MvPowerSeries τ K) (ha : ∀ e, MvPowerSeries.constantCoeff (a e) = 0) (Θ : MvPowerSeries n K) :
    (MvPowerSeries.subst (fun k => (∑ e, MvPowerSeries.C (γ k e) * a e : MvPowerSeries τ K)) Θ : MvPowerSeries τ K) =
      MvPowerSeries.subst a (MvPowerSeries.subst
        (fun k => (∑ e, MvPowerSeries.C (γ k e) * MvPowerSeries.X e : MvPowerSeries m K)) Θ : MvPowerSeries m K) := by
  have hs := MvPowerSeries.hasSubst_of_constantCoeff_zero ha
  rw [MvPowerSeries.subst_comp_subst_apply (MvPowerSeries.hasSubst_of_constantCoeff_zero fun k => by simp) hs]
  congr 1
  funext k
  rw [← MvPowerSeries.coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X hs, MvPowerSeries.subst_C]
private lemma cc_linS {K K0 Lt β : Type} [Field K] [Field K0] (j : K0 →+* K) (σ : K0 →+* K0) (i : ℕ) [NeZero i]
    (pos : Lt → ℕ → Lt) (c : K0) (r : Lt) (b : β) : MvPowerSeries.constantCoeff (linS j σ i pos c r b) = 0 := by
  unfold linS
  rw [map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  split_ifs <;> simp
end UpperTheory.LinearSubstitutionRepresentatives
end

set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.TaylorLogMetric GlobalTheory.KerStd UpperTheory.G2 Classical
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.Th1.D (F1 F2 OwOK TrDual phFF)
open Formalism.InvariantFactorPaths.G7 (UnrOK IsLawOfLog cob)
open UpperTheory.LinearSubstitutionRepresentatives
namespace UpperTheory
theorem _root_.solution :
    ∀ (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Formalism.L2.Ker.Base D cc δ) (χ : IdE D → ℂ) (p : ℕ) [Fact p.Prime]
    (lam : Qbar →+* ℂ_[p]), HostAt B χ p lam → 5 ≤ p → IsResidueClassZero D p → ∀ [NeZero (nP D p)], Odd (nP D p) →
    ∀ (N N' : ℕ) (L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)) (L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E))
    (P : D.what₂.Tau → Matrix (Fin N) (Fin N) D.host.E) (P' : D.what₂.Tau → Matrix (Fin N') (Fin N') D.host.E),
    admitted D N N' L L' → StdBases D lam L P → StdBases D lam L' P' →
    ∀ G, IsComb D B.tor (B.eNat χ) lam L L' G → HasThetaProductForm p (nP D p) (posPl D p) (stdSer D lam (fun _ => 1) P P' G) := by
  intro D cc δ B χ p _ lam hHost h5 hC _ hi N N' L L' P P' hAdm hS hS' G hG
  obtain ⟨c, g2, g3, s2, ε, σ, F, hc, hcd, hfam⟩ := hHost
  obtain ⟨r, b, hLB, hON, hInt⟩ := hfam N N' L L' hAdm
  have hσ : UnrOK (MaximalUnramifiedExtension p) p σ := hcd.2.2.2.2.2.1
  have hp : IsPos (nP D p) (posPl D p) := ⟨posPl_zero D p, posPl_add D p, posPl_period D p⟩
  obtain ⟨om, hOw, hTr⟩ := UpperTheory.exists_unit_quotient_of_normOne_unramified_ultrametric p h5 σ hσ (nP D p) hi
  obtain ⟨R, hR⟩ := exists_reps hp
  obtain ⟨γ, hγ1, hγ2, hγ3⟩ := UpperTheory.stdSeries_orbit_coordinate_change_of_odd_inert D p lam σ hσ h5 hC hi om hOw hTr R hR N N' L L' P P' hAdm hS hS' r b hLB hON
  have hU := GlobalTheory.T.subst_unitary_logarithmic_coordinates p g2 g3 s2 ε σ F hcd (Fin r) (({z // z ∈ R} × Fin (nP D p)) × Fin N × Fin N') γ hγ1
    (by convert hγ2) _ (hInt G hG)
  refine UpperTheory.integral_mvExp_sum_logS_of_odd_period p g2 g3 s2 ε σ F hcd (nP D p) hi om hOw hTr _ _ (posPl D p) hp R _ hU c _ hc ?_
  exact (hγ3 c G).trans (subst_lin_comp (fun k e => (γ k e : ℂ_[p])) _ (fun e => cc_linS _ _ _ _ _ _ _) _)
end UpperTheory
