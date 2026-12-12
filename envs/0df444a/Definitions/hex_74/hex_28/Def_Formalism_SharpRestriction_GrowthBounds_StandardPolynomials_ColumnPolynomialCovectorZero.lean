-- Prove2me | Definitions.hex_74.hex_28.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColumnPolynomialCovectorZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:45:51.503329+00:00
-- url     : https://prove2.me/theorems/74282a2e-008a-5113-a6a2-01359e632e74
-- title:
--   Column Polynomial Covector Zero
-- statement:
--   Definitions and structural lemmas for Column Polynomial Covector Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColumnPolynomialCovectorZero.lean

import Definitions.hex_50.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_RigFactorWeightedHomogeneousLetter
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_57.hex_3a.Thm_Formalism_MainNotions_ColumnSystems_Pf_algebra_mul_mem
import Theorems.hex_84.hex_32.Thm_Formalism_MainNotions_ColumnSystems_Pf_algebra_prod_pow_mem
import Theorems.hex_27.hex_1b.Thm_Formalism_MainNotions_ColumnSystems_Pf_cleaned_product_order_family_eq
import Theorems.hex_71.hex_62.Thm_Formalism_MainNotions_ColumnSystems_Pf_cthL_apply
import Theorems.hex_91.hex_67.Thm_Formalism_MainNotions_ColumnSystems_Pf_dgMk_Y
import Theorems.hex_a5.hex_fb.Thm_Formalism_MainNotions_ColumnSystems_Pf_dgMk_le
import Theorems.hex_be.hex_83.Thm_Formalism_MainNotions_ColumnSystems_Pf_hTop_inA
import Theorems.hex_4e.hex_b1.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_mem_Pol
import Theorems.hex_94.hex_82.Thm_Formalism_MainNotions_ColumnSystems_Pf_identity_lift_normal_homog
import Theorems.hex_3a.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_lifted_block_generator
import Theorems.hex_49.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_mem_Pol_iff
import Theorems.hex_ce.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_monomial_in_algebra
import Theorems.hex_92.hex_94.Thm_Formalism_MainNotions_ColumnSystems_Pf_multidegree_sum_eq_target_degrees
import Theorems.hex_bb.hex_fd.Thm_Formalism_MainNotions_ColumnSystems_Pf_ndHom_iff
import Theorems.hex_0e.hex_65.Thm_Formalism_MainNotions_ColumnSystems_Pf_order_sum_eq_order_family
import Theorems.hex_7d.hex_6f.Thm_Formalism_MainNotions_ColumnSystems_Pf_rig_factor_weighted_homogeneous_letter
import Theorems.hex_c0.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_rig_factor_weighted_homogeneous_total
import Theorems.hex_b2.hex_a8.Thm_Formalism_MainNotions_ColumnSystems_Pf_rigid_factor_product
import Theorems.hex_69.hex_5d.Thm_Formalism_MainNotions_ColumnSystems_Pf_softMk
import Theorems.hex_ad.hex_6c.Thm_Formalism_MainNotions_ColumnSystems_Pf_soft_height_bound_segment_power
import Theorems.hex_db.hex_30.Thm_Formalism_MainNotions_ColumnSystems_Pf_topOdd_ne_endAny
import Theorems.hex_99.hex_1e.Thm_Formalism_MainNotions_ColumnSystems_Pf_total_product_mem_polynomials
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_79.hex_39.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_mem_Pol_iff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.ColumnSystems.Pf.cthL_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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


set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
attribute [local instance] ColSys.fin
section Ctx
variable {C0 Cde CE1 CE2 mu E : ℝ} {X : Loc} [NeZero X.m] [Fact X.p.Prime] {O : Type} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [Algebra (WF X.p X.n') O] {β : GlobalTheory X} {L : LvDat C0 CE1 CE2 mu X β}
  {G : ∀ j, MvPolynomial (Fin (2 * segS X.TT j + 1) × Fin X.m) (KK O)}
theorem column_polynomial_covector_zero {w : O} (Cs : ∀ j, ColSys C0 CE1 CE2 X O w mu β L j (G j)) (j : Fin (numSeg X.TT)) (a : (Cs j).ι)
    (j' : Fin (numSeg X.TT)) : multideg ((Cs j).pl a) (topEnd X j', false) = 0 := by
  classical
  have h : ∀ c, (Cs j).pl a ((topEnd X j', false), c) = 0 := by
    intro c
    have hle : (Cs j).pl a ≤ ∑ b, (Cs j).pl b :=
      Finset.single_le_sum (f := (Cs j).pl) (fun _ _ => zero_le) (Finset.mem_univ a)
    have h2 := hle ((topEnd X j', false), c)
    rw [(Cs j).plSum] at h2
    simp [Finsupp.single_apply] at h2
    exact h2
  simp [multideg, h]
theorem level_degree_le_prime_pow (hp : 0 < X.p) (hGle : ∀ j, segG X.TT j ≤ X.G') (j : Fin (numSeg X.TT))
    (i : Fin (BDk C0 CE1 CE2 mu X β j).T.t) (l : X.TT × Bool) :
    l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) l ≤ X.p ^ X.G' := by
  have hd : dgH (l2x C0 CE1 CE2 mu X β j i) l ≤ 1 := by
    rcases l with ⟨y, b⟩
    simp only [dgH, dX, Prod.mk.injEq]
    cases b <;> split_ifs <;> simp_all
  have hP : l2P C0 CE1 CE2 mu X β j i ≤ X.p ^ X.G' := by
    simp only [l2P, SegData.P]
    exact Nat.pow_le_pow_right hp (le_trans (Nat.sub_le _ _) (hGle j))
  calc _ ≤ X.p ^ X.G' * 1 := Nat.mul_le_mul hP hd
    _ = _ := mul_one _
theorem level_degree_covector_zero (j : Fin (numSeg X.TT)) (i : Fin (BDk C0 CE1 CE2 mu X β j).T.t) (j' : Fin (numSeg X.TT)) :
    l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) (topEnd X j', false) = 0 := by
  have hne := topOdd_ne_endAny X j (uTop (X.seg C0 CE1 CE2 j) i) j'
  simp [dgH, dX, l2x, hne]
theorem monomial_mem_support (M : MonH X) : M ∈ (monomial M (1 : KK O) : RHH O X).support := by
  classical
  rw [support_monomial, if_neg one_ne_zero]
  exact Finset.mem_singleton_self _
def lemmaRData (S : UniformizedDVR X.p O) (hS : S.SqP) (hD : D1num X) (h2 : 2 ≤ numSeg X.TT) (hGle : ∀ j, segG X.TT j ≤ X.G')
    (hβ : ∀ j, BLk C0 Cde CE1 CE2 X E j (β j))
    (Cs : ∀ j, ColSys C0 CE1 CE2 X O S.w mu β L j (G j)) (hG0 : ∀ j, G j ≠ 0) (j0 : Fin (numSeg X.TT)) (Std : MonH X)
    (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j)
    (stdEq : Std = rig L (fun j => (Cs j).a0) j0 +
      ((∑ j, ∑ a, (Cs j).pl a) + ∑ a, multMk X β a • aMk C0 CE1 CE2 X a)) :
    PreSys C0 CE1 CE2 X O S.w mu β L G Std where
  ιC := fun j => (Cs j).ι
  finC := fun j => (Cs j).fin
  Kc := fun j => (Cs j).Kc
  dK := fun j => (Cs j).dK
  pl := fun j => (Cs j).pl
  fC := fun j => (Cs j).fC
  oC := fun j => (Cs j).oC
  dgC := fun j => (Cs j).dgC
  fH := fun j i => hTop O X (l2x C0 CE1 CE2 mu X β j i) ^ l2P C0 CE1 CE2 mu X β j i
  oH := fun j i => l2P C0 CE1 CE2 mu X β j i
  dgH := fun j i l => l2P C0 CE1 CE2 mu X β j i * dgH (l2x C0 CE1 CE2 mu X β j i) l
  ιM := IM X
  finM := inferInstance
  multM := multMk X β
  fM := fMk O C0 CE1 CE2 X
  aM := aMk C0 CE1 CE2 X
  oM := oMk C0 CE1 CE2 X
  dgM := dgMk C0 CE1 CE2 X
  fR := l2sR O L (fun j => (Cs j).a0) j0
  R := rig L (fun j => (Cs j).a0) j0
  oR := ∑ j, L.jp j
  dR := fun l => (∑ j, L.jp j * dgH (topEnd X j) l) + multideg (rig L (fun j => (Cs j).a0) j0) l
  KInt := fun j => (Cs j).KInt
  KPol := fun j => (Cs j).KPol
  digit_le_one := fun j => (Cs j).digit_le_one
  dKsum := fun j => (Cs j).dKsum
  Kprod := fun j => (Cs j).Kprod
  facC := fun j => (Cs j).facC
  homC := fun j => (Cs j).homC
  liftC := fun j a => identity_lift_mem_Pol S.w ((Cs j).fPol a)
  polC := fun j => (Cs j).polC
  plQ := fun j => (Cs j).plQ
  plY := column_polynomial_covector_zero Cs
  facH := fun j i => by rw [lifted_block_generator]; exact (soft_height_bound_segment_power S hS j i).fac
  homH := fun j i => by rw [lifted_block_generator]; exact (soft_height_bound_segment_power S hS j i).sgHom
  liftH := fun j i => (soft_height_bound_segment_power S hS j i).liftPol
  polH := fun j i => by rw [lifted_block_generator]; exact (soft_height_bound_segment_power S hS j i).sgPol
  facM := fun a => (softMk S hS hD h2 C0 CE1 CE2 a).fac
  homM := fun a => (softMk (O := O) S hS hD h2 C0 CE1 CE2 a).sgHom _ (monomial_mem_support _)
  liftM := fun a => (softMk S hS hD h2 C0 CE1 CE2 a).liftPol
  polM := fun a l => ((mem_restrictSupport_iff _).1 (softMk (O := O) S hS hD h2 C0 CE1 CE2 a).sgPol)
    (Finset.mem_coe.2 (monomial_mem_support _)) l
  rigA := algebra_mul_mem (algebra_prod_pow_mem _ _ _ fun j _ => hTop_inA _) (monomial_in_algebra _)
  rigLift := by rw [rigid_factor_product]; exact identity_lift_normal_homog S.w (rig_factor_weighted_homogeneous_total L _ j0)
  rigHom := by rw [rigid_factor_product]; exact ndHom_iff.2 (rig_factor_weighted_homogeneous_total L _ j0)
  rigPol := by rw [rigid_factor_product]; exact mem_Pol_iff.2 (rig_factor_weighted_homogeneous_letter L _ j0)
  rigInt := by
    rw [rigid_factor_product]; exact algebra_mul_mem (algebra_prod_pow_mem _ _ _ fun j _ => hTop_inA _) (monomial_in_algebra _)
  dgCQ := fun j => (Cs j).dgCQ
  dgHQ := level_degree_le_prime_pow (by have := hD.2.1; omega) hGle
  dgMQ := dgMk_le hD hGle C0 CE1 CE2
  dgCY := fun j => (Cs j).dgCY
  dgHY := level_degree_covector_zero
  dgMY := dgMk_Y C0 CE1 CE2
  degEq := multidegree_sum_eq_target_degrees S hS hD h2 hβ Cs hG0 j0 Std hStd stdEq
  stdEq := stdEq
  clean := cleaned_product_order_family_eq S hS hD h2 Cs hG0 j0 Std hStd stdEq
  total := total_product_mem_polynomials S hS hD h2 hβ Cs hG0 j0 Std hStd stdEq
  ordEq := order_sum_eq_order_family S hS hD h2 Cs hG0 j0 Std hStd stdEq
end Ctx
end Formalism.MainNotions.ColumnSystems.Pf


