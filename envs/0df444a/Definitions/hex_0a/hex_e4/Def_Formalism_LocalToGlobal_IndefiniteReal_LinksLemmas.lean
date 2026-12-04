-- Prove2me | Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T19:53:58.604312+00:00
-- url     : https://prove2.me/theorems/0ae40265-4ecc-5e92-9fc5-64a54079af7d
-- title:
--   Links Lemmas
-- statement:
--   Definitions and structural lemmas for Links Lemmas, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksLemmas.lean

import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_bb.hex_eb.Def_Formalism_LocalToGlobal_IndefiniteReal_CxCore
import Definitions.hex_21.hex_a4.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftGoodPartComplexEqRange
import Definitions.hex_a8.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_BridgeLemmas
import Definitions.hex_4b.hex_6f.Def_Formalism_LocalToGlobal_IndefiniteReal_ArithLemmas
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_a6.hex_ef.Thm_Formalism_DivisionValues_ValuationRepresentative_conjPl_conjPl
import Theorems.hex_18.hex_e7.Thm_Formalism_DivisionValues_interlace
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a3.hex_48.Thm_Formalism_IndefR_Bridge_ClassPres_extBij_holds
import Theorems.hex_8a.hex_71.Thm_Formalism_IndefR_Bridge_ClassPres_isom_holds
import Theorems.hex_7f.hex_67.Thm_Formalism_IndefR_Bridge_ClassPres_span_eq
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2c.hex_b3.Thm_Formalism_IndefR_Cx_links_of_core
import Theorems.hex_2f.hex_66.Thm_Formalism_IndefR_Links_cj_ofReal
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_15.hex_db.Thm_Formalism_L2_DIV_map_injective_of_injective
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
namespace Formalism.IndefR.Links
namespace Tw
variable {s : Bool} {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
theorem adjoint_map [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] (f : E →ₗ[ℂ] F) :
    LinearMap.adjoint (Tw.map s f) = Tw.map s (LinearMap.adjoint f) := by
  symm
  rw [LinearMap.eq_adjoint_iff]
  intro x y
  show cj s (inner ℂ (LinearMap.adjoint f (out x)) (out y)) = cj s (inner ℂ (out x) (f (out y)))
  rw [LinearMap.adjoint_inner_left]
theorem linInd' (s : Bool) {ι : Type} {v : ι → E} (h : LinearIndependent ℂ v) :
    LinearIndependent ℂ fun i => mk s (v i) := by
  rw [linearIndependent_iff'] at h ⊢
  intro u g hg i hi
  have h1 : ∑ i ∈ u, cj s (g i) • v i = 0 := hg
  have := congrArg (cj s) (h u (fun i => cj s (g i)) h1 i hi)
  rwa [cj_cj, map_zero] at this
theorem mk_smul (s : Bool) (c : ℂ) (y : E) : mk s (c • y) = cj s c • mk s y := by
  show c • y = cj s (cj s c) • y
  rw [cj_cj]
theorem span_top' (s : Bool) {ι : Type} {v : ι → E} (h : Submodule.span ℂ (Set.range v) = ⊤) :
    Submodule.span ℂ (Set.range fun i => mk s (v i)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : out x ∈ Submodule.span ℂ (Set.range v) := h ▸ Submodule.mem_top
  change mk s (out x) ∈ _
  generalize out x = y at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    exact Submodule.subset_span ⟨i, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [mk_smul]
    exact Submodule.smul_mem _ _ hy
end Tw
section Semi
variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module ℂ W] {σ : K →+* ℂ}
theorem span_semi (f : V →ₛₗ[σ] W) {κ : Type} (c : Module.Basis κ K V) :
    Submodule.span ℂ (Set.range fun i => f (c i)) = Submodule.span ℂ (Set.range f) := by
  apply le_antisymm
  · exact Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨c i, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ Submodule.span K (Set.range c) := c.span_eq ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact Submodule.subset_span ⟨i, rfl⟩
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
    | smul a y _ hy => rw [map_smulₛₗ]; exact Submodule.smul_mem _ _ hy
theorem linInd_semi (f : V →ₛₗ[σ] W) {ι ι' : Type} [Finite ι] (b : Module.Basis ι K V) (b' : Module.Basis ι' K V)
    (h : LinearIndependent ℂ fun i => f (b i)) : LinearIndependent ℂ fun i => f (b' i) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have : FiniteDimensional K V := Module.Finite.of_basis b
  have : Finite ι' := Module.Finite.finite_basis b'
  have : Fintype ι' := Fintype.ofFinite ι'
  rw [linearIndependent_iff_card_eq_finrank_span] at h ⊢
  unfold Set.finrank at h ⊢
  rw [span_semi f b']
  rw [span_semi f b] at h
  rw [← h]
  exact (Module.finrank_eq_card_basis b').symm.trans (Module.finrank_eq_card_basis b)
theorem kForm_semi {H X : Type} [AddCommGroup H] [Module ℂ H] [AddCommGroup X] [Module ℂ X] (g : V →ₛₗ[σ] H)
    (e : H →ₗ[ℂ] X) (f : V →ₛₗ[σ] X) (hj : ∀ x, e (g x) = f x) (hinj : Function.Injective e)
    (hrange : LinearMap.range e = Submodule.span ℂ (Set.range f)) {ι ι' : Type} [Finite ι] (b : Module.Basis ι K V) (b' : Module.Basis ι' K V)
    (h : LinearIndependent ℂ fun i => f (b i)) :
    LinearIndependent ℂ (fun i => g (b' i)) ∧ Submodule.span ℂ (Set.range fun i => g (b' i)) = ⊤ := by
  refine ⟨LinearIndependent.of_comp e ?_, ?_⟩
  · have e1 : (e ∘ fun i => g (b' i)) = fun i => f (b' i) := funext fun i => hj _
    rw [e1]
    exact linInd_semi f b b' h
  · apply Submodule.map_injective_of_injective hinj
    rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, hrange]
    have e1 : (e ∘ fun i => g (b' i)) = fun i => f (b' i) := funext fun i => hj _
    rw [e1, span_semi f b']
end Semi
theorem vw_root {K : Type} [Field K] [NumberField K] [StarRing K] (w : HeightOneSpectrum (𝓞 K)) (a : K) (n : ℕ) (hn : 0 < n)
    (h : a ^ n = 1) : Formalism.DivisionValues.vw w a = 0 := by
  have h1 : (n : ℤ) * Formalism.DivisionValues.vw w a = 0 := by
    unfold Formalism.DivisionValues.vw
    rw [← FractionalIdeal.count_pow, FractionalIdeal.spanSingleton_pow, h, FractionalIdeal.spanSingleton_one,
      FractionalIdeal.count_one]
  exact (mul_eq_zero.1 h1).resolve_left (by exact_mod_cast hn.ne')
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Links
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable {R : RealDat D A Ks} {F : Face D A}
set_option maxHeartbeats 1000000 in
theorem kFormR_of (hM : R.IsModels) : (R.toCx F).KFormR := by
  intro t
  have hB := Formalism.IndefR.Bridge.ClassPres.extBij_holds (R.B.R t).pres
  obtain ⟨hinj, hrange, -⟩ := hM.HX t
  have h := kForm_semi (R.jX t) (R.HX t).e (R.B.R t).pres.extL (fun x => hM.jX t x) hinj (hrange.trans hB.2.symm)
    (Formalism.L2.DIV.CSD.basis _) (Module.Basis.ofVectorSpace _ _) hB.1
  exact ⟨Tw.linInd' (E := (R.HX t).H) _ h.1, Tw.span_top' (E := (R.HX t).H) _ h.2⟩
set_option maxHeartbeats 1000000 in
theorem kFormL_of (hM : R.IsModels) : (R.toCx F).KFormL := by
  intro i t
  have hB := Formalism.IndefR.Bridge.ClassPres.extBij_holds (R.B.L i t).pres
  obtain ⟨hinj, hrange, -⟩ := hM.HV i t
  have h := kForm_semi (R.jV i t) (R.HV i t).e (R.B.L i t).pres.extL (fun x => hM.jV i t x) hinj (hrange.trans hB.2.symm)
    (Formalism.L2.DIV.CSD.basis _) (Module.Basis.ofVectorSpace _ _) hB.1
  exact ⟨Tw.linInd' (E := (R.HV i t).H) _ h.1, Tw.span_top' (E := (R.HV i t).H) _ h.2⟩
set_option maxHeartbeats 1000000 in

theorem jIsoR_gen (hM : R.IsModels) (cv : CrdV A.fam.amb)
    (hcv : ∀ t x y, cv.hR t x y = (A.fam.R t).S.csum ((x : (A.fam.R t).S.Forms) : (A.fam.R t).S.Cl → (A.fam.R t).S.V) ((y : (A.fam.R t).S.Forms) : (A.fam.R t).S.Cl → (A.fam.R t).S.V)) :
    (R.toCx F).JIsoR cv := by
  intro t x y
  have key : cj (twAt D.what₂.embLL A.v0) (inner ℂ (R.jX t x) (R.jX t y)) =
      A.v0.embedding ((A.fam.R t).S.csum ((x : (A.fam.R t).S.Forms) : (A.fam.R t).S.Cl → (A.fam.R t).S.V) ((y : (A.fam.R t).S.Forms) : (A.fam.R t).S.Cl → (A.fam.R t).S.V)) := by
    rw [(hM.HX t).2.2, hM.jX, hM.jX, R.emb0]
    congr 1
    exact Formalism.IndefR.Bridge.ClassPres.isom_holds (R.B.R t).pres x y
  rw [hcv]
  exact key
theorem jIsoR_of (hM : R.IsModels) : (R.toCx F).JIsoR (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) :=
  jIsoR_gen hM _ fun _ _ _ => rfl
set_option maxHeartbeats 1000000 in

theorem jIsoL_gen (hM : R.IsModels) (cv : CrdV A.fam.amb)
    (hcv : ∀ i t x y, cv.hL i t x y = (A.fam.L i t).S.csum ((x : (A.fam.L i t).S.Forms) : (A.fam.L i t).S.Cl → (A.fam.L i t).S.V) ((y : (A.fam.L i t).S.Forms) : (A.fam.L i t).S.Cl → (A.fam.L i t).S.V)) :
    (R.toCx F).JIsoL cv := by
  intro i t x y
  have key : cj (twAt D.what₂.embLL A.v0) (inner ℂ (R.jV i t x) (R.jV i t y)) =
      A.v0.embedding ((A.fam.L i t).S.csum ((x : (A.fam.L i t).S.Forms) : (A.fam.L i t).S.Cl → (A.fam.L i t).S.V) ((y : (A.fam.L i t).S.Forms) : (A.fam.L i t).S.Cl → (A.fam.L i t).S.V)) := by
    rw [(hM.HV i t).2.2, hM.jV, hM.jV, R.emb0]
    congr 1
    exact Formalism.IndefR.Bridge.ClassPres.isom_holds (R.B.L i t).pres x y
  rw [hcv]
  exact key
theorem jIsoL_of (hM : R.IsModels) : (R.toCx F).JIsoL (cvOf A F.P0 F.ψ0 F.P1 F.ψ1) :=
  jIsoL_gen hM _ fun _ _ _ _ => rfl
theorem prod_lamN (t : T) (p : A.fam.base.Ix) :
    ∏ j ∈ Finset.Icc 1 D.R.m, R.lamN t j p = ∏ j : Fin D.R.m, R.lam j t p A.v0 := by
  have h1 : ∀ n : ℕ, ∀ g : ℕ → ℝ, ∏ j ∈ Finset.Icc 1 n, g j = ∏ j ∈ Finset.range n, g (j + 1) := by
    intro n g
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Finset.prod_range_succ]
  rw [h1, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  unfold lamN
  rw [dif_pos (by simp)]
  exact congrArg (fun k => R.lam k t p A.v0) (Fin.ext (Nat.add_sub_cancel _ _))
set_option maxHeartbeats 1000000 in
theorem thmAop_of (h : ∀ i t, Lift.IsLamP (R.thG i t) (LinearMap.adjoint (R.thG i t)) (R.Wp i) fun p => R.lam i t p A.v0)
    (b : Bool) : (R.toCx F).ThmAop b := by
  intro j t p w hw
  have hw1 : Tw.out (s := twAt D.what₂.embLL A.v0) (E := (R.HW j (sg0 D A)).H) w ∈ R.Wp j p := hw.1
  have key : Tw.map (twAt D.what₂.embLL A.v0) (R.thG j t) (LinearMap.adjoint (Tw.map (twAt D.what₂.embLL A.v0) (R.thG j t)) w) =
      ((R.lam j t p A.v0 : ℝ) : ℂ) • w := by
    rw [Tw.adjoint_map]
    show Tw.mk _ (R.thG j t (LinearMap.adjoint (R.thG j t) (Tw.out (s := twAt D.what₂.embLL A.v0) (E := (R.HW j (sg0 D A)).H) w))) = _
    rw [h j t p _ hw1, Tw.mk_smul, cj_ofReal]
    rfl
  exact key
set_option maxHeartbeats 1000000 in
theorem thmBop_of (h : Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp R.lamN R.kap) (b : Bool) :
    (R.toCx F).ThmBop b := by
  intro t p e he
  have he1 : Tw.out (s := twAt D.what₂.embLL A.v0) (E := R.HE.H) e ∈ R.EEp p := he.1
  have key : Tw.map (twAt D.what₂.embLL A.v0) (R.Th t) (LinearMap.adjoint (Tw.map (twAt D.what₂.embLL A.v0) (R.Th t)) e) =
      ((R.kap * ∏ j : Fin D.R.m, R.lam j t p A.v0 : ℝ) : ℂ) • e := by
    rw [Tw.adjoint_map]
    show Tw.mk _ (R.Th t (LinearMap.adjoint (R.Th t) (Tw.out (s := twAt D.what₂.embLL A.v0) (E := R.HE.H) e))) = _
    have h2 := h t p (Tw.out (s := twAt D.what₂.embLL A.v0) (E := R.HE.H) e) he1
    rw [LinearMap.comp_apply] at h2
    rw [h2, Tw.mk_smul, cj_ofReal, prod_lamN]
    rfl
  exact key
theorem zetaOK_of (Y : RealCol R F) (hY : Y.Char) : (R.toCx F).ZetaOK (fc := F.fc) Y.ζ := by
  refine ⟨hY.zeta0, fun u t h0 => ?_, fun u w => ?_⟩
  · obtain ⟨n, hn, h⟩ := hY.zeta u t
    rw [h0, zero_pow hn.ne'] at h
    exact zero_ne_one h
  · obtain ⟨n, hn, h⟩ := hY.zeta u ((R.toCx F).μ w)
    exact vw_root w _ n hn h
end RealDat
end Links
section Prim
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable (R : RealDat D A Ks) (F : Face D A)
abbrev cv : CrdV A.fam.amb := cvOf A F.P0 F.ψ0 F.P1 F.ψ1
def PThmA : Prop :=
  ∀ i t, Lift.IsLamP (R.thG i t) (LinearMap.adjoint (R.thG i t)) (R.Wp i) fun p => R.lam i t p A.v0
def PThmB : Prop := Lift.IsKap D.R.m (fun t => R.Th t ∘ₗ LinearMap.adjoint (R.Th t)) R.EEp R.lamN R.kap
def TopMult : Prop :=
  ∀ t, LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) =
    MultT R.θ R.MX (levS _ R.βX (R.datXt t)) (levChi _ R.βX (R.datXt t))
def PConj : Prop := ∀ i, (R.FW i).GalA
def PEig : Prop :=
  ∃ C0 C1, LiftsEig A (R.toCx F) F.P0 F.ψ0 C0 ∧ LiftsEig A (R.toCx F) F.P1 F.ψ1 C1 ∧ LiftsTyp A C0 ∧ LiftsTyp A C1
def PHecke : Prop := (∃ hE, HeckeThetaR A (R.toCx F) hE) ∧ ∃ hW, HeckeThetaL A (R.toCx F) hW
def PGUnit : Prop := CxPass.GUnit A (R.toCx F) (R.gEx F) ∧ CxPass.GUnitL A (R.toCx F) (R.gWx F)
def PGEquiv : Prop := CxPass.GEquiv A (R.toCx F) (R.gEx F) ∧ CxPass.GEquivL A (R.toCx F) (R.gWx F)
def PLevE : Prop :=
  CxPass.LevType A (R.toCx F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gEx F) false F.P0 F.ψ0 ∧
    CxPass.LevType A (R.toCx F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gEx F) true F.P1 F.ψ1 ∧
    CxPass.PrincipalInjectiveCommonRange A (R.toCx F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc)
def PLevW : Prop :=
  CxPass.LevTypeL A (R.toCx F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gWx F) false F.P0 F.ψ0 ∧
    CxPass.LevTypeL A (R.toCx F) (P1 := F.P1) (ψ1 := F.ψ1) (Dc := F.Dc) (Sp := F.Sp) (Zsc := F.Zsc) (R.gWx F) true F.P1 F.ψ1
variable {R F}
theorem inNonzeroPlaces_recursive_iff (C CH : ℝ) (w : HeightOneSpectrum (𝓞 D.what₂.LL)) : R.NonzeroIndexPlace F w ↔ (R.toCx F).W1 F.cr (R.num F C CH) w := by
  constructor
  · rintro ⟨w', hw | hw, i, h⟩
    · subst hw
      rcases h with h | h | h | h | h
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr (Or.inl h)⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inl h))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
    · subst hw
      rw [ValuationRepresentative.conjPl_conjPl] at h
      rcases h with h | h | h | h | h
      · exact ⟨i, Or.inr (Or.inl h)⟩
      · exact ⟨i, Or.inl h⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩
      · exact ⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  · rintro ⟨i, h | h | h | h | h | h⟩
    · exact ⟨w, Or.inl rfl, i, Or.inl h⟩
    · exact ⟨w, Or.inl rfl, i, Or.inr (Or.inl h)⟩
    · exact ⟨w, Or.inl rfl, i, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨conjPl w, Or.inr rfl, i, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨w, Or.inl rfl, i, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
    · exact ⟨w, Or.inl rfl, i, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
end RealDat
open RealDat in

structure PrimLinks (R : RealDat D A Ks) (F : Face D A) (Y : RealDat.RealCol R F) (C CH : ℝ) : Prop where
  heckeR : HeckeRatAllR A
  heckeL : HeckeRatAllL A
  hecke : R.PHecke F
  gUnit : R.PGUnit F
  gEquiv : R.PGEquiv F
  block : R.LBlock F
  ratZ : R.LRatZ F
  eig : R.PEig F
  pos : R.LPos F
  posScal : R.LPosScal
  levE : R.PLevE F
  thmB : R.PThmB
  sumE : ∀ b, (R.toCx F).PartsE b
  ratMu : R.LRatMu F
  unif : R.LUnif
  conj : R.PConj
  levelW : R.LLevelW F
  integral : R.LIntegral
  mLat : R.LMLat F
  levW : R.PLevW F
  thmA : R.PThmA
  sumW : ∀ b, (R.toCx F).PartsW b
  ratTh : R.LRatTh F
  scalConj : R.LScalConj F
  dimParts : ∀ b, (R.toCx F).DimParts b
  covol : R.LCovol F C CH
  onto : R.LOnto F C CH
  lamLow : R.LLamLow F C CH
  btVanish : (R.toCx F).BtVanish (fc := F.fc)
  mi0 : (R.toCx F).MatrixIdentityOffBase F.cr Y.ζ
  period : LPeriod Y
  passage : R.LPassage F C CH
  fun0 : R.LFun F C CH
theorem cxLinks_of_prims {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep) {R : RealDat D A Ks} {F : Face D A}
    {Y : RealDat.RealCol R F} {C CH : ℝ} (hC : R.Char F) (hY : Y.Char) (hP : PrimLinks R F Y C CH) :
    (R.toCx F).CxLinks F.cr Y.toCol C CH := by
  obtain ⟨C0, C1, e0, e1, t0, t1⟩ := hP.eig
  obtain ⟨⟨hE, hhE⟩, ⟨hW, hhW⟩⟩ := hP.hecke
  have kR := RealDat.kFormR_of (F := F) hC.models
  have kL := RealDat.kFormL_of (F := F) hC.models
  have jR := RealDat.jIsoR_of (F := F) hC.models
  have jL := RealDat.jIsoL_of (F := F) hC.models
  exact links_of_core (s := s) (C0 := C0) (C1 := C1) (hE := hE) (hW := hW) (gE := R.gEx F) (gW := R.gWx F)
    { kFormR := kR
      kFormL := kL
      jIsoR := jR
      jIsoL := jL
      npTie := ⟨rfl, rfl⟩
      ok := hOk
      sep := hsep
      heckeR := hP.heckeR
      heckeL := hP.heckeL
      thetaR := hhE
      thetaL := hhW
      gUnit := hP.gUnit.1
      gEquiv := hP.gEquiv.1
      lev0 := hP.levE.1
      lev1 := hP.levE.2.1
      h2P := hP.levE.2.2
      gUnitL := hP.gUnit.2
      gEquivL := hP.gEquiv.2
      lower_level_lift_type := hP.levW.1
      upper_level_lift_type := hP.levW.2
      inBlock := hP.block
      ratZ := hP.ratZ
      eig0 := e0
      eig1 := e1
      typ0 := t0
      typ1 := t1
      pos := hP.pos
      h0 := RealDat.h0 hC.tup
      w1 := fun w hw => hC.tup.tw w ((RealDat.inNonzeroPlaces_recursive_iff C CH w).2 hw)
      h4pos := ⟨fun _ => hP.posScal.1, hP.posScal.2, RealDat.nP_pos⟩
      thmBop := RealDat.thmBop_of hP.thmB
      partsE := hP.sumE
      ratMu := hP.ratMu
      kForm := RealDat.kForm hP.unif
      mLat := hP.mLat
      ewNorm := RealDat.ewNorm
      thmAop := RealDat.thmAop_of hP.thmA
      partsW := hP.sumW
      ratTh := hP.ratTh
      galD := hP.scalConj
      dimParts := hP.dimParts
      l3 := hP.covol
      on := hP.onto
      l6 := hP.lamLow
      btVanish := hP.btVanish
      mi0 := hP.mi0
      zetaOK := RealDat.zetaOK_of Y hY
      l1e := hP.period
      fun0 := hP.fun0 } hP.passage
def primPkg {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep) (R : RealDat D A Ks) (F : Face D A) (Y : RealDat.RealCol R F)
    (C CH : ℝ) (hC : R.Char F) (hY : Y.Char) (hP : PrimLinks R F Y C CH) :
    IndefPkg A.fam.amb (faceOf A F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc) C CH :=
  cxPkgF A hOk hsep F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc (R.toCx F) Y.toCol C CH (cxLinks_of_prims hOk hsep hC hY hP)
end Prim
section Geo
open Formalism.L2.Geo Formalism.MainNotions
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Gm : DV.Geo D.what₂.LL} {Lv : Type} {Fam : ShimFam D Gm Lv} (Kp : FormsKPkg Fam) [Algebra Kp.fs.KO D.what₂.LL]
def posEmb (σ : D.what₂.LL →+* ℂ) : Prop := ∀ ρ, labE σ (lab σ ρ) = tauE D ρ
def GeoTied (R : RealDat D A Kp.fs.KO) (e : G ≃* Kp.Hb) : Prop :=
  Arith.FormsL.PosOK posEmb D.what₂.embLL ∧ ∀ i : Fin D.R.m, ∃ (w : WeightFamilies.Wt D ((i : ℕ) + 1)) (ι : Kp.fs.Cusp ((i : ℕ) + 1) w →ₗ[Kp.fs.KO] (Fin (R.nW i) → D.what₂.LL)),
    Arith.CompatibleAtCompactLevel Kp e posEmb (R.νW i (R.fdW i)).toReal ((i : ℕ) + 1) w (R.FW i) ι
def CharG (R : RealDat D A Kp.fs.KO) (F : Face D A) (e : G ≃* Kp.Hb) : Prop := R.Char F ∧ GeoTied Kp R e
end Geo
section Exist
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable (D) in

def WeilExists : Prop :=
  ∀ (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (χS χT : (AE D)ˣ →* Circle), IsStdChar D ψ (-1) → IsHeckeChar D χS →
    IsHeckeChar D χT → ResEta D χS S.rank → ResEta D χT T.rank → ∃ ω, IsWeilDatumO ψ S T χS χT ω
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable (R : RealDat D A Ks) (F : Face D A)
def Base : Prop := R.toLevCh.Is A.μ0 ∧ R.IsGrp F ∧ R.IsFam ∧ R.IsModels
end RealDat
variable (D A Ks) in

def BaseExists (F : Face D A) : Prop := ∃ R : RealDat D A Ks, R.Base F
def ChainExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Base F → IsStdChar D R.ψ (-1) → ∃ ωY ωX vac vacX vY vX ItY ItX ioY ioX Th,
    RealDat.IsChain { R with ωY := ωY, ωX := ωX, vac := vac, vacX := vacX, vY := vY, vX := vX, ItY := ItY, ItX := ItX,
                             ioY := ioY, ioX := ioX, Th := Th }
def ThPExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Base F → IsStdChar D R.ψ (-1) → ∃ ωP vacP vP ioP thF thG,
    RealDat.IsThP { R with ωP := ωP, vacP := vacP, vP := vP, ioP := ioP, thF := thF, thG := thG }
def TupExists (R : RealDat D A Ks) (F : Face D A) : Prop :=
  ∃ mu twPl, RealDat.IsTup { R with mu := mu, twPl := twPl } F
end Exist
section Host
variable (D) in

structure HostHyp : Prop where
  interlace : (Ptw D).Interlace
  gap : ∀ (τ : D.what₂.Tau) (j : Fin D.R.m), ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).e j - (D.hc τ).b j ∧
    ∀ h : (j : ℕ) + 1 < D.R.m, ((D.R.t : ℚ) + 3) / 2 ≤ (D.hc τ).b ⟨(j : ℕ) + 1, h⟩ - (D.hc τ).e j
  gapR : ∀ (τ : D.what₂.Tau) (n : ℕ), n + 1 < D.R.r →
    100 * (D.R.r : ℚ) ^ 4 ≤ Formalism.L2.NTheta.lamAt (D.hc τ) n - Formalism.L2.NTheta.lamAt (D.hc τ) (n + 1)
  cloudGap : ∀ τ : D.what₂.Tau, 100 * (D.R.r : ℚ) ^ 4 ≤ Formalism.L2.NTheta.lamAt (D.hc τ) (D.R.k - 2) - Formalism.L2.NTheta.lamAt (D.hc τ) (D.R.k - 1)
  nodeGap : D.NodeGap (4 * ((D.R.N D.R.m : ℕ) : ℝ) ^ 3 + 2 * D.R.t + 6)
  nodeGapR : D.NodeGap (256 * (D.R.r : ℝ) ^ 4)
open Formalism.L2.Geo Formalism.MainNotions Formalism.IndefR.Cx in

def geoPkg {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {Gm : DV.Geo D.what₂.LL} {Lv : Type}
    {Fam : ShimFam D Gm Lv} (Kp : FormsKPkg Fam) [Algebra Kp.fs.KO D.what₂.LL] {s : ℕ} (hOk : A.fam.Ok s) (hsep : A.fam.TypesSep)
    (R : RealDat D A Kp.fs.KO) (F : Face D A) (e : G ≃* Kp.Hb) (Y : RealDat.RealCol R F) (C CH : ℝ) (_hH : HostHyp D)
    (hG : CharG Kp R F e) (hY : Y.Char) (hP : PrimLinks R F Y C CH) :
    IndefPkg A.fam.amb (faceOf A F.P0 F.ψ0 F.P1 F.ψ1 F.Dc F.Sp F.Zsc) C CH :=
  primPkg hOk hsep R F Y C CH hG.1 hY hP
end Host
end Formalism.IndefR.Links
end


