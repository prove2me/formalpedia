-- Prove2me | Definitions.hex_91.hex_03.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_TermTiesEmptyOfLargeIndex
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T08:58:10.680059+00:00
-- url     : https://prove2.me/theorems/91032682-2037-5128-b6d2-7b7a2480b6e3
-- title:
--   Term Ties Empty Of Large Index
-- statement:
--   Definitions and structural lemmas for Term Ties Empty Of Large Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/TermTiesEmptyOfLargeIndex.lean

import Definitions.hex_de.hex_6a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FlagEEqHyperbolic
import Definitions.hex_e9.hex_45.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalGroupInFamilyNontrivial
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_8c.hex_53.Thm_Formalism_TwoAdicCyclotomicDecomposition_UnitConjugation_conj_iff
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
namespace Formalism.MainNotions.S.Inh
section Comparison₂
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
theorem tie_star (D : D7) (x : D.host.E) : star x = D.host.conj x := by
  haveI : IsCMField D.host.E := D.host.der.cm
  have hc : D.host.conj = (IsCMField.complexConj D.host.E).restrictScalars ℚ := by
    have hg := (D.host.der.conj_iff D.host.φ₀ ((IsCMField.complexConj D.host.E).restrictScalars ℚ)).1
      (fun y => IsCMField.complexEmbedding_complexConj _ D.host.φ₀ y)
    show D.host.gal.symm _ = _
    rw [← hg, MulEquiv.symm_apply_apply]
  rw [hc]
  rfl
theorem tie_hypFE (D : D7) (i j : Fin D.R.rS) :
    (VS D).hT (D.sp.hypF j) (D.sp.hypE i) = if i = j then 1 else 0 := by
  have h1 : (VS D).hT (D.sp.hypE i) (D.sp.hypF j) = if i = j then 1 else 0 := D.sp.hyp_ef i j
  rw [← (VS D).herm.eq (D.sp.hypE i) (D.sp.hypF j), h1]
  split_ifs <;> simp
theorem tie_hypE_indep (D : D7) : LinearIndependent D.host.E D.sp.hypE := by
  apply LinearIndependent.of_comp (LinearMap.pi (fun j => (VS D).hT (D.sp.hypF j)))
  have hfun : ⇑(LinearMap.pi (fun j => (VS D).hT (D.sp.hypF j))) ∘ D.sp.hypE =
      ⇑(Pi.basisFun D.host.E (Fin D.R.rS)) := by
    funext i j
    simp only [Function.comp_apply, LinearMap.pi_apply, Pi.basisFun_apply]
    rw [tie_hypFE]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h, Pi.single_apply]
  rw [hfun]
  exact (Pi.basisFun D.host.E (Fin D.R.rS)).linearIndependent
theorem tie_hypE_zm (D : D7) (a : Fin D.R.rS) : (VS D).hT (D.sp.hypE a) D.sp.zm = 0 := by
  have h1 : (VS D).hT D.sp.zm (D.sp.hypE a) = 0 := (D.sp.hyp_orthz a).1
  rw [← (VS D).herm.eq D.sp.zm (D.sp.hypE a), h1, map_zero]
theorem tie_zmOf_norm (D : D7) (u : D.what₂.Word) :
    (VS D).hT (D.zmOf u) (D.zmOf u) = -((Tu D u : ℕ) : D.host.E) := by
  have hc : D.cOf u ≠ 0 := D.cOf_ne u
  have hcc : D.host.conj (D.cOf u) ≠ 0 := by
    intro h; apply hc; rw [← tie_star] at h; exact star_eq_zero.1 h
  have hq := D.cOf_eq u
  have hsp : D.sp.T = (D.mem D.u₀).A.T := D.sp_T
  have hz : (VS D).hT D.sp.zm D.sp.zm = -((D.mem D.u₀).A.T : D.host.E) := by
    have h0 : (VS D).hT D.sp.zm D.sp.zm = -(D.sp.T : D.host.E) := D.sp.zm_norm
    rw [h0, hsp]
  show (VS D).hT ((D.cOf u)⁻¹ • D.sp.zm) ((D.cOf u)⁻¹ • D.sp.zm) = _
  rw [LinearMap.map_smulₛₗ₂, map_smul, hz, ← hq]
  simp only [Tu, smul_eq_mul, starRingEnd_apply, star_inv₀, tie_star]
  field_simp
  <;> ring
def tie_flag0 (D : D7) (u : D.what₂.Word) : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E) where
  e := D.sp.hypE
  z := D.zmOf u
  e_indep := tie_hypE_indep D
  e_iso := D.sp.hyp_ee
  z_orth := fun a => by
    unfold D7.zmOf
    rw [map_smul, tie_hypE_zm, smul_zero]
  z_norm := tie_zmOf_norm D u
section Gen
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
end Gen
section Gen2
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ}
end Gen2
def tie_HRows (D : D7) (u : D.what₂.Word) : Prop :=
  ∃ what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V), IsRowReps D (tie_flag0 D u) what₂
def tie_HRowsPos (D : D7) (u : D.what₂.Word) : Prop :=
  ∃ what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V), IsRowReps D (tie_flag0 D u) what₂ ∧
    0 < ∑ Λ ∈ what₂, Formalism.MainNotions.S.wRow D (tie_flag0 D u) Λ
def tie_HAmp (D : D7) (large₂ : SizeData₂ D) (u u' : D.what₂.Word) (C1 : ℝ) : Prop :=
  ∃ θ : ℝ, normWin D large₂ C1 θ ∧ ∃ W : D.what₂.Tau → LocW D.R.k D.R.rS, (∀ τ, GoodW D τ u u' θ (W τ)) ∧
    ∃ A : ∀ τ, LocS (W τ), (∀ τ, GoodS D (lamD D τ) (A τ)) ∧ ∀ τ, (A τ).deg = D.dsig τ
section BC
open Formalism.MainNotions.S.LocalSplitGroups
theorem tie_gram_det_ne {E : Type} [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E) :
    S.gram.det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hcol : ∀ i, S.hT (S.frame i) (∑ j, v j • S.frame j) = 0 := by
    intro i
    have hi := congrFun hv i
    simp only [Matrix.mulVec, dotProduct, HSpace.gram, Pi.zero_apply] at hi
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    rw [← hi]
    exact Finset.sum_congr rfl (fun j _ => mul_comm _ _)
  have hall : ∀ x, S.hT x (∑ j, v j • S.frame j) = 0 := by
    intro x
    have hx : x ∈ Submodule.span E (Set.range S.frame) := by
      rw [S.frame.span_eq]; exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      exact hcol i
    | zero => rw [map_zero, LinearMap.zero_apply]
    | add u w _ _ hu hw => rw [map_add, LinearMap.add_apply, hu, hw, add_zero]
    | smul c u _ hu => rw [map_smulₛₗ, LinearMap.smul_apply, hu, smul_zero]
  have hy0 : ∑ j, v j • S.frame j = 0 := S.nondeg.2 _ hall
  exact hv0 (funext (Fintype.linearIndependent_iff.mp S.frame.linearIndependent v hy0))
variable (D : D7) (p : PlF D)
def tie_Gp : Matrix (Fin (hS D).rank) (Fin (hS D).rank) (D.s.atP p).Ep := (hS D).gram.map (D.s.atP p).ιE
theorem tie_Gp_unit : IsUnit (tie_Gp D p).det := by
  unfold tie_Gp
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (isUnit_iff_ne_zero.mpr (tie_gram_det_ne (hS D))).map _
theorem tie_cj_iota (x : D.host.E) : (D.s.atP p).cj ((D.s.atP p).ιE x) = (D.s.atP p).ιE (star x) := by
  rw [(D.s.atP p).cj_ιE, D.conjF_eq, tie_star]
theorem tie_Gp_cj (i j : Fin (hS D).rank) : (D.s.atP p).cj (tie_Gp D p j i) = tie_Gp D p i j := by
  simp only [tie_Gp, Matrix.map_apply]
  rw [tie_cj_iota]
  congr 1
  simp only [HSpace.gram]
  exact (hS D).herm.eq _ _
def tie_hp (x y : Fin (hS D).rank → (D.s.atP p).Ep) : (D.s.atP p).Ep :=
  ∑ j, ∑ i, (D.s.atP p).cj (y j) * (tie_Gp D p j i * x i)
def tie_Hp (M : Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hcj : M.L.cj = (D.s.atP p).cj) :
    Loc.HermSp M (Fin (hS D).rank → (D.s.atP p).Ep) where
  h := tie_hp D p
  h_add_left := fun x x' y => by
    simp only [tie_hp, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  h_smul_left := fun a x y => by
    simp only [tie_hp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  h_herm := fun x y => by
    have hcc : ∀ z, (D.s.atP p).cj ((D.s.atP p).cj z) = z := fun z => by
      have := M.L.cj_cj z; rwa [hcj] at this
    rw [hcj]
    simp only [tie_hp, map_sum, map_mul, hcc, tie_Gp_cj]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))
  nondeg := fun x hx => by
    classical
    have h1 : (tie_Gp D p).mulVec x = 0 := by
      funext j
      have := hx (Pi.single j 1)
      simp only [tie_hp] at this
      rw [Finset.sum_eq_single j] at this
      · simpa [Matrix.mulVec, dotProduct] using this
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    have h2 : (tie_Gp D p)⁻¹ * tie_Gp D p = 1 := Matrix.nonsing_inv_mul _ (tie_Gp_unit D p)
    calc x = ((tie_Gp D p)⁻¹ * tie_Gp D p).mulVec x := by rw [h2, Matrix.one_mulVec]
      _ = 0 := by rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_zero]
  free := inferInstance
  fin := inferInstance
def tie_bc : (hS D).V →+ (Fin (hS D).rank → (D.s.atP p).Ep) where
  toFun x := fun i => (D.s.atP p).ιE ((hS D).frame.repr x i)
  map_zero' := by funext i; simp
  map_add' x y := by funext i; simp
end BC
section Pt0
open Formalism.MainNotions.S.LocalSplitGroups
def tie_diagPt {K : Type*} [Zero K] {n : ℕ} (f : Fin n → K) (hf : ∀ a, f a ≠ 0) : Point K n :=
  ⟨(List.ofFn f).map (fun t => (t, 1)), by
    intro b hb
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
    obtain ⟨a, rfl⟩ := (List.mem_ofFn' f t).1 ht
    exact ⟨hf a, le_refl 1⟩, by
    have h : ((List.ofFn f).map (fun t => (t, 1))).map Prod.snd = List.replicate n 1 := by
      rw [List.map_map]
      apply List.ext_getElem <;> simp
    rw [h]; simp⟩
end Pt0
def tie_HRowLat (D : D7) (u : D.what₂.Word) : Prop :=
  ∃ Λ : Submodule (𝓞 D.host.E) (VS D).V, IsRowLat D (tie_flag0 D u) Λ
end Comparison₂
end Formalism.MainNotions.S.Inh


