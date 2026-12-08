-- Prove2me | solution 1 for GlobalTheory.LatStabScalar.weilLatticeVacuum_placeSet_induction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:45:30.626482+00:00
-- url     : https://prove2.me/submissions/55aec624-d32b-470f-94fe-76871c8ea31a

import Mathlib
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_bd.hex_04.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsEqSum
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MovFn
import Definitions.hex_aa.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetIdlVal
import Definitions.hex_8f.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepLatticeStabilizerVacuumEqDetCharSmul
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_37.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsLocalVacuumOfIsLatticeVacuumCoprimeLevel
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
import Definitions.hex_e5.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EvalVCutIdemOfNotMem
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumEqProdSplitPlaceFactors
import Theorems.hex_65.hex_a3.Thm_GlobalTheory_LatStabScalar_keeps_inv
import Theorems.hex_24.hex_49.Thm_GlobalTheory_LatStabScalar_keeps_mul
import Theorems.hex_14.hex_32.Thm_GlobalTheory_LatStabScalar_inStabAt_locPart
import Theorems.hex_d5.hex_5f.Thm_GlobalTheory_LatStabScalar_locPart_mem
import Theorems.hex_26.hex_a0.Thm_GlobalTheory_LatStabScalar_locPart_locPart_ne
import Theorems.hex_da.hex_8b.Thm_GlobalTheory_LatStabScalar_locPart_locPart_self
import Theorems.hex_e2.hex_75.Thm_GlobalTheory_LatStabScalar_detIdl_locPart
import Theorems.hex_8b.hex_b2.Thm_GlobalTheory_LatStabScalar_om_fixed
import Theorems.hex_93.hex_94.Thm_GlobalTheory_LatStabScalar_pair_split
import Theorems.hex_cf.hex_15.Thm_GlobalTheory_LatStabScalar_om_locPart_pair
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_b0.hex_44.Thm_GlobalTheory_CommonField_DefinedOver_mono
import Theorems.hex_50.hex_2a.Thm_GlobalTheory_Forms_IsBalanced_smul_smul
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_RowTest_NumbersIn_mono
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_20.hex_b5.Thm_GlobalTheory_VacLat_place_of_primeIdem
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.ExpansionInvariance GlobalTheory.RowVertexInv GlobalTheory.SplitFlip
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.RowVacScalar
noncomputable section
open GlobalTheory GlobalTheory.LatStabScalar
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter
variable {D : D7}
open Classical
namespace GlobalTheory.LatStabScalar
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om)
    {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
    (hΛS : IsSelfDualC S ΛS) (hΛT : IsSelfDualC T ΛT) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    (hvac : IsLatVac (heisO ψ S T) (latO S T (ΛS : Set (Fin S.rank → D.host.E)) (ΛT : Set (Fin T.rank → D.host.E))
      fun _ => True) f) :
    ∀ P : Finset (Pl D.host.E), (∀ w ∈ P, Formalism.L2.NTheta.IsIdemAt (GlobalTheory.RowVacScalar.idemAt w) w) →
    Set.InjOn (fun w : Pl D.host.E => w.under (𝓞 D.host.F)) (P : Set (Pl D.host.E)) →
    ∀ g ∈ GfC S, (∀ y, y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt S g).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛS : Set (Fin S.rank → D.host.E))) →
    ∀ h ∈ GfC T, (∀ y, y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E)) ↔
      ((Formalism.L2.Theta.mt T h).map (finPart D)).mulVec y ∈ latHat D.host.F D.host.E (ΛT : Set (Fin T.rank → D.host.E))) →
    (∀ v, (∀ w ∈ P, w.under (𝓞 D.host.F) ≠ v) → (CharUnramAt D χS v ∧ CharUnramAt D χT v) ∨
      (GlobalTheory.VacStab.locPart S v g = 1 ∧ GlobalTheory.VacStab.locPart T v h = 1)) →
    om (g, h) f = (∏ w ∈ P, ((splitFacO χS χT (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) S g)
      (GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w) T h) : Circle) : ℂ)) • f := by
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ _ g hg hgk h hh hhk H
    rw [Finset.prod_empty, one_smul]
    exact om_fixed hW hΛS hΛT hf hvac hg hgk hh hhk fun v => H v fun w hw => absurd hw (Finset.notMem_empty w)
  | insert w P hw ih =>
    intro hP hinj g hg hgk h hh hhk H

    have place : ∀ w' ∈ insert w P, ∃ v ε, IsPlaceIdem D v ε ∧
        GlobalTheory.RowVacScalar.idemAt w' + cA D (GlobalTheory.RowVacScalar.idemAt w') = algebraMap (AF D.host.F) (AE D) ε ∧
        w'.under (𝓞 D.host.F) = v := fun w' hw' =>
      GlobalTheory.VacLat.place_of_primeIdem (Or.inl ⟨hP w' hw', rfl⟩)
    have supp : ∀ w' ∈ insert w P, ∀ {v ε}, IsPlaceIdem D v ε →
        GlobalTheory.RowVacScalar.idemAt w' + cA D (GlobalTheory.RowVacScalar.idemAt w') = algebraMap (AF D.host.F) (AE D) ε →
        algebraMap (AF D.host.F) (AE D) ε * GlobalTheory.RowVacScalar.idemAt w' = GlobalTheory.RowVacScalar.idemAt w' :=
      fun w' hw' v ε _ hb => by
        have he := (hP w' hw').1
        rw [← hb]; linear_combination he.1 + he.2.1
    obtain ⟨v, ε, hε, hb, hvw⟩ := place w (Finset.mem_insert_self w P)
    have ka := (inStabAt_locPart (L := ΛS) hgk v).2.2
    have kb := (inStabAt_locPart (L := ΛT) hhk v).2.2

    have hg' : (GlobalTheory.VacStab.locPart S v g)⁻¹ * g ∈ GfC S := mul_mem (inv_mem (locPart_mem v g)) hg
    have hh' : (GlobalTheory.VacStab.locPart T v h)⁻¹ * h ∈ GfC T := mul_mem (inv_mem (locPart_mem v h)) hh
    have hgk' := keeps_mul (keeps_inv ka) hgk
    have hhk' := keeps_mul (keeps_inv kb) hhk
    have hPs : ∀ w' ∈ P, w' ∈ insert w P := fun w' hw' => Finset.mem_insert_of_mem hw'
    have hinj' : Set.InjOn (fun w : Pl D.host.E => w.under (𝓞 D.host.F)) (P : Set (Pl D.host.E)) :=
      hinj.mono (by intro x hx; exact Finset.mem_coe.2 (hPs x (Finset.mem_coe.1 hx)))

    have hne : ∀ w' ∈ P, w'.under (𝓞 D.host.F) ≠ v := fun w' hw' e' => by
      have := hinj (Finset.mem_coe.2 (hPs w' hw')) (Finset.mem_coe.2 (Finset.mem_insert_self w P)) (e'.trans hvw.symm)
      exact hw (this ▸ hw')
    have rest : ∀ {V : HSp D} (k : GA D V) (u : HeightOneSpectrum (𝓞 D.host.F)), u ≠ v →
        GlobalTheory.VacStab.locPart V u ((GlobalTheory.VacStab.locPart V v k)⁻¹ * k) = GlobalTheory.VacStab.locPart V u k := by
      intro V k u hu
      rw [map_mul, map_inv, locPart_locPart_ne hu, inv_one, one_mul]
    have restv : ∀ {V : HSp D} (k : GA D V),
        GlobalTheory.VacStab.locPart V v ((GlobalTheory.VacStab.locPart V v k)⁻¹ * k) = 1 := by
      intro V k
      rw [map_mul, map_inv, locPart_locPart_self, inv_mul_cancel]
    have IH := ih (fun w' hw' => hP w' (hPs w' hw')) hinj' _ hg' hgk' _ hh' hhk' fun u hu => by
      by_cases huv : u = v
      · subst huv
        exact Or.inr ⟨restv g, restv h⟩
      · have hu' : ∀ w' ∈ insert w P, w'.under (𝓞 D.host.F) ≠ u := fun w' hw' => by
          rcases Finset.mem_insert.1 hw' with rfl | hw'
          · exact fun e' => huv (e'.symm.trans hvw)
          · exact hu w' hw'
        rcases H u hu' with hc | ⟨e1, e2⟩
        · exact Or.inl hc
        · exact Or.inr ⟨by rw [rest g u huv, e1], by rw [rest h u huv, e2]⟩

    have fac : ∀ w' ∈ P, ∀ {V : HSp D} (k : GA D V),
        GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w') V ((GlobalTheory.VacStab.locPart V v k)⁻¹ * k) =
          GlobalTheory.RowVacScalar.detIdl (GlobalTheory.RowVacScalar.idemAt w') V k := by
      intro w' hw' V k
      obtain ⟨v', ε', hε', hb', hvw'⟩ := place w' (hPs w' hw')
      have s' := supp w' (hPs w' hw') hε' hb'
      have he' := (hP w' (hPs w' hw')).1.1
      have hvv : v' ≠ v := hvw' ▸ hne w' hw'
      rw [← detIdl_locPart he' hε' s', rest k v' hvv, detIdl_locPart he' hε' s']
    rw [Finset.prod_congr rfl fun w' hw' => by rw [fac w' hw' g, fac w' hw' h]] at IH
    rw [pair_split om g (GlobalTheory.VacStab.locPart S v g) h (GlobalTheory.VacStab.locPart T v h), Module.End.mul_apply, IH, map_smul,
      om_locPart_pair hW hΛS hΛT hf hvac (hP w (Finset.mem_insert_self w P)) hε hb hgk hhk, smul_smul,
      Finset.prod_insert hw, mul_comm]
end GlobalTheory.LatStabScalar
