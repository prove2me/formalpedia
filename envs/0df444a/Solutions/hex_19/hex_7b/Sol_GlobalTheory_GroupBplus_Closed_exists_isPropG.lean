-- Prove2me | solution 1 for GlobalTheory.GroupBplus.Closed.exists_isPropG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T00:12:24.287219+00:00
-- url     : https://prove2.me/submissions/9a1297e4-c5b2-40d9-b70b-01882f5e98da

import Mathlib
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaSuccPow
import Definitions.hex_43.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivisibleGroupTorsionTowerStatement
import Definitions.hex_38.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleHeightEqSignatureDegreeStatement
import Definitions.hex_a7.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateMapEquivariantIntegersStatement
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TatePointSurjectiveOnFiniteLevelStatement
import Definitions.hex_ea.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolarizationWeilPairingEqStatement
import Definitions.hex_5d.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMapsEqOfEqualPairingsStatement
import Definitions.hex_23.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilPairingFormulaAllPointsStatement
import Definitions.hex_2c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueOfPairingInjectiveStatement
import Definitions.hex_a5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarizationUniqueAmongDualMapsStatement
import Definitions.hex_8d.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProperPolarizationFromPairingStatement
import Definitions.hex_cc.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaTrivialOfPUnitStatement
import Definitions.hex_87.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmAbelianTypePropagation
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_2a.hex_61.Thm_GlobalTheory_DeRham_act_apply
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_2b.hex_6e.Thm_GlobalTheory_FlagZ_charZero
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_03.hex_a7.Thm_GlobalTheory_GroupBplus_Closed_muRoot_eps
import Theorems.hex_8c.hex_fb.Thm_GlobalTheory_GroupBplus_IsOfType_charZero
import Theorems.hex_90.hex_96.Thm_GlobalTheory_GroupBplus_TorsionMap_ofTower_intertwines
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_51.hex_78.Thm_GlobalTheory_HeckeTate_IsUnimod_adj
import Theorems.hex_68.hex_57.Thm_GlobalTheory_HeckeTate_IsUnimod_skew
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_15.hex_c4.Thm_GlobalTheory_MemLoc_CrisUnique_equivariant
import Theorems.hex_ce.hex_c6.Thm_GlobalTheory_PDivGroup_TorsionTower_act_apply
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_63.hex_22.Thm_GlobalTheory_T_dualHom_bidual_comp_eq_neg_of_weil_pairing
import Theorems.hex_6e.hex_9b.Thm_GlobalTheory_T_dual_maps_eq_of_equal_pairings
import Theorems.hex_38.hex_00.Thm_GlobalTheory_T_exists_p_divisible_group_torsion_tower
import Theorems.hex_f7.hex_bc.Thm_GlobalTheory_T_exists_polarization_weil_pairing_eq
import Theorems.hex_33.hex_e8.Thm_GlobalTheory_T_omega_trivial_of_p_unit
import Theorems.hex_b0.hex_49.Thm_GlobalTheory_T_p_divisible_height_eq_signature_degree
import Theorems.hex_0f.hex_bf.Thm_GlobalTheory_T_polarization_unique_of_pairing_injective
import Theorems.hex_26.hex_87.Thm_GlobalTheory_T_proper_polarization_from_pairing
import Theorems.hex_be.hex_27.Thm_GlobalTheory_T_tate_map_equivariant_integers
import Theorems.hex_19.hex_b0.Thm_GlobalTheory_T_tate_point_surjective_on_finite_level
import Theorems.hex_ae.hex_d0.Thm_GlobalTheory_T_weil_pairing_formula_all_points
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_5f.hex_18.Thm_GlobalTheory_ToSplit_act_apply
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_39.hex_a4.Thm_GlobalTheory_UT_SymFrame_GRep_out
import Theorems.hex_29.hex_d1.Thm_GlobalTheory_UU_BoxSec_Rep_out
import Theorems.hex_3a.hex_5e.Thm_GlobalTheory_ZH_TestVal_charZero
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_a8.hex_d2.Thm_GlobalTheory_ZH_WeightZeroUnit_charZero
import Theorems.hex_59.hex_4c.Thm_GlobalTheory_ZJ_Core_Test_charZero
import Theorems.hex_d3.hex_cc.Thm_GlobalTheory_ZM_CycBase_zeta_prim
import Theorems.hex_b3.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hsub
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.GroupBplus.Closed.muRoot_eps



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PDiv GlobalTheory.PDivGroup WithConv
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Closed
namespace GlobalTheory.GroupBplus.Closed
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (Dw : Datum H) (p : ℕ)
    [Fact p.Prime] (k : Type) [Field k] [IsAlgClosed k] (t : SAB H (Sp k)), IsOfType Dw t →
      ∃ GG act pol θ ε τ, IsPropG (p := p) Dw t GG act pol θ ε τ := by
  intro E _ _ _ H Dw p _ k _ _ t ht
  haveI : CharZero k := ht.charZero
  obtain ⟨hP, -, -, ⟨I⟩⟩ := ht
  obtain ⟨GG, ⟨tw⟩⟩ := GlobalTheory.T.exists_p_divisible_group_torsion_tower t p hP
  obtain ⟨pol, hpol⟩ := GlobalTheory.T.exists_polarization_weil_pairing_eq tw I
  have hext := GlobalTheory.T.dual_maps_eq_of_equal_pairings tw I
  have hp : IsUnit (p : k) := (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero).isUnit
  obtain ⟨hsub, hom⟩ := GlobalTheory.T.omega_trivial_of_p_unit (TorsionMap.ofTower tw) hp
  refine ⟨GG, tw.act t.act, pol, TorsionMap.ofTower tw, eps p I, tau tw I, ?_⟩
  exact
    { height := GlobalTheory.T.p_divisible_height_eq_signature_degree tw I
      equivariant := fun a => by
        haveI := t.act.hom a
        rw [TorsionTower.act_apply]
        exact TorsionMap.ofTower_intertwines tw _
      interior := TorsionMap.ofTower_isIsoOver tw _
      nearZero := TorsionMap.ofTower_isOpenNearZero tw
      omega := ⟨0, hom, fun _ _ _ _ => Subsingleton.elim _ _⟩
      adj := GlobalTheory.T.polarization_unique_of_pairing_injective tw I pol.hom hext hpol
      skew := GlobalTheory.T.dualHom_bidual_comp_eq_neg_of_weil_pairing tw I pol.hom hext hpol
      prim := fun n => by rw [muRoot_eps]; exact zeta_prim p I n
      lin := GlobalTheory.T.tate_map_equivariant_integers tw I
      pair := GlobalTheory.T.weil_pairing_formula_all_points tw I pol.hom hpol
      onto := fun n K _ _ _ φ => GlobalTheory.T.tate_point_surjective_on_finite_level tw I n K φ
      weil := fun n K _ _ _ _ _ x x' y u h1 h2 => GlobalTheory.T.proper_polarization_from_pairing tw I hP pol.hom hpol n K x x' y u h1 h2 }
end GlobalTheory.GroupBplus.Closed
