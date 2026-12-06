-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.exists_coord_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:48:17.340865+00:00
-- url     : https://prove2.me/submissions/e48c04e2-4bf1-4c7e-badb-7c3a12e2ea1f

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_6e.hex_4f.Thm_GlobalTheory_Mem_LiftForms_ker_eq_comap
import Theorems.hex_ff.hex_36.Thm_GlobalTheory_Mem_LiftForms_jMt_injective
import Theorems.hex_70.hex_5a.Thm_GlobalTheory_Mem_LiftForms_carrier_subset
import Theorems.hex_b3.hex_bf.Thm_GlobalTheory_Mem_LiftForms_inner_jV
import Theorems.hex_8a.hex_0f.Thm_GlobalTheory_Mem_LiftForms_jV_injective
import Theorems.hex_92.hex_d6.Thm_GlobalTheory_Mem_LiftForms_mem_Zl
import Theorems.hex_81.hex_1e.Thm_GlobalTheory_Mem_LiftForms_mem_ker_of_orth
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_31.hex_fd.Thm_GlobalTheory_Mem_LiftForms_coord_facts
import Theorems.hex_50.hex_28.Thm_GlobalTheory_Mem_LiftForms_coord_lattice
import Theorems.hex_6a.hex_c0.Thm_GlobalTheory_Mem_LiftForms_exists_coord
import Theorems.hex_0f.hex_b4.Thm_GlobalTheory_Mem_LiftForms_inj_of_norm_sq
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
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A}
set_option maxHeartbeats 1000000
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution {s : ℕ} (R : RealDat D A Ks) (F : Face D A) (X0 : BaseLevelRowSide D) (hC : R.Char F) (hOk : A.fam.Ok s)
    (hZ : R.LRatZ F) (hS : R.LStable F) (Y : RowsTie R F X0) :
    ∃ e : ∀ (i : Fin D.R.m) (t : T),
        (Fin ((A.fam.L i t).S.lvlDim (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ) → D.what₂.LL) ≃ₗ[D.what₂.LL]
          D.what₂.MtL (Y.tup t) ((i : ℕ) + 1),
      ∀ (i : Fin D.R.m) (t : T),
        (∀ x, Y.eV i t (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t x)) =
          R.jV i t (lvlForm (A.fam.L i t).S (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ x)) ∧
        (∀ x y, inner ℂ (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t x)) (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t y)) =
          D.what₂.embLL (hform ((A.fam.L i t).S.lvlH (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ) x y)) ∧
        (∀ x, D.what₂.eMt (Y.tup t) ((i : ℕ) + 1) (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t x)) =
          D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t
            ((A.fam.L i t).S.lvlOp (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ (idemOf A.X) *ᵥ x))) ∧
        Submodule.span (𝓞 D.what₂.LL)
            {x | D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) x ∈ (D.what₂.MtLat (Y.tup t) ((i : ℕ) + 1)).carrier} =
          ((A.fam.L i t).S.lvlNab (A.fam.L i t).r (A.fam.lvlA F.P0 F.ψ0).P (A.fam.lvlA F.P0 F.ψ0).ψ).map
            ((e i t).toLinearMap.restrictScalars (𝓞 D.what₂.LL)) ∧
        Idx.Z0 D (Y.tup t) ((i : ℕ) + 1) = Submodule.span ℂ (Set.range fun k => D.what₂.jMt (Y.tup t) ((i : ℕ) + 1)
          (e i t ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ Pi.single k 1))) ∧
        (∀ y, D.what₂.eMt (Y.tup t) ((i : ℕ) + 1) ((D.what₂.Zj (Y.tup t) ((i : ℕ) + 1)).starProjection y) =
          (Idx.Z0 D (Y.tup t) ((i : ℕ) + 1)).starProjection y) ∧
        (∀ x, (Idx.Z0 D (Y.tup t) ((i : ℕ) + 1)).starProjection (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t x)) =
          D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ
            ((A.fam.L i t).lPr (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ x)))) ∧
        Idx.TjL D (Y.tup t) ((i : ℕ) + 1) =
          (matLat ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t))
            ((A.fam.L i t).Tl (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t))).map
            ((e i t).toLinearMap.restrictScalars (𝓞 D.what₂.LL)) := by
  have hn : 0 < RealDat.nP F false := RealDat.nP_pos false
  have hjV := jV_injective hC
  have heV : ∀ i t, Function.Injective (Y.eV i t) := fun i t => inj_of_norm_sq _ hn (Y.eV_norm i t)
  have hex := fun i t => exists_coord (B := A.fam.L i t) (ℓ := A.fam.lvlA F.P0 F.ψ0) (R.jV i t) (hjV i t)
    (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1)) (jMt_injective _ _) (Y.eV i t) (heV i t) (Y.eV_rat i t)
  choose e he using hex
  refine ⟨e, fun i t => ?_⟩
  have hB : BlockHyp (A.fam.L i t) (A.fam.lvlA F.P0 F.ψ0) A.v0 s := ⟨hOk.conj, hOk.irr, hOk.lifts i t⟩
  have hst : ∀ g, ∀ f ∈ (R.toCx F).zs.Zl i t, (A.fam.L i t).r g f ∈ (R.toCx F).zs.Zl i t :=
    fun g f hf => hS.2 i t (Sum.inr g) ⟨f, hf, rfl⟩
  have hker : LinearMap.ker (D.what₂.thetaP (Y.tup t) ((i : ℕ) + 1)) = (LinearMap.ker (R.thG i t)).comap (Y.eV i t) := by
    exact ker_eq_comap _ _ _ _ (inj_of_norm_sq _ hn (Y.eW_norm i)) (Y.theta_tie i t)
  have hZj : D.what₂.Zj (Y.tup t) ((i : ℕ) + 1) = ((LinearMap.ker (R.thG i t)).comap (Y.eV i t))ᗮ := by
    rw [← hker, LinearMap.orthogonal_ker]
    rfl
  have hZ0 : Idx.Z0 D (Y.tup t) ((i : ℕ) + 1) =
      ((LinearMap.ker (R.thG i t)).comap (Y.eV i t))ᗮ ⊓ LinearMap.range (D.what₂.eMt (Y.tup t) ((i : ℕ) + 1)) := by
    rw [← hker]
    rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := coord_facts (Z := (R.toCx F).zs.Zl i t) hB hst (R.jV i t) (inner_jV hC i t)
    (LinearMap.ker (R.thG i t)) (mem_Zl i t) (mem_ker_of_orth hZ i t) (Y.eV i t) (Y.eV_norm i t) (Y.eV_range i t)
    (D.what₂.eMt (Y.tup t) ((i : ℕ) + 1)) (D.what₂.eMt_idem _ _) (D.what₂.eMt_sa _ _) (Y.eMt_tie i t)
    ((D.what₂.jMt (Y.tup t) ((i : ℕ) + 1)).comp (e i t).toLinearMap) (he i t)
  have h6 := coord_lattice (B := A.fam.L i t) (ℓ := A.fam.lvlA F.P0 F.ψ0) (R.jV i t) _ (jMt_injective _ _) (Y.eV i t) (heV i t)
    (e i t) (he i t) _ (carrier_subset _ _) (congrArg id (Y.eV_lat i t))
  have h4' : ∀ y, D.what₂.eMt (Y.tup t) ((i : ℕ) + 1) ((D.what₂.Zj (Y.tup t) ((i : ℕ) + 1)).starProjection y) =
      (Idx.Z0 D (Y.tup t) ((i : ℕ) + 1)).starProjection y := by
    intro y
    simp only [hZj, hZ0]
    exact h4 y
  have h5' : ∀ x, (Idx.Z0 D (Y.tup t) ((i : ℕ) + 1)).starProjection (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t x)) =
      D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (e i t ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ
        ((A.fam.L i t).lPr (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ x))) := by
    intro x
    simp only [hZ0]
    exact h5 x
  refine ⟨he i t, h1, h2, h6, hZ0.trans h3, h4', h5', ?_⟩
  let π : D.what₂.MtL (Y.tup t) ((i : ℕ) + 1) →ₗ[𝓞 D.what₂.LL] D.what₂.MtL (Y.tup t) ((i : ℕ) + 1) :=
    ((e i t).toLinearMap ∘ₗ ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t)).mulVecLin ∘ₗ
      ((A.fam.L i t).lPr (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t)).mulVecLin ∘ₗ (e i t).symm.toLinearMap).restrictScalars
      (𝓞 D.what₂.LL)
  have hπe : ∀ x, π (e i t x) = e i t ((A.fam.L i t).lE (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ
      ((A.fam.L i t).lPr (A.fam.lvlA F.P0 F.ψ0) ((R.toCx F).zs.Zl i t) *ᵥ x)) := by
    intro x
    simp only [π, LinearMap.restrictScalars_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      Matrix.mulVecLin_apply]
  have hπ : ∀ x, D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) (π x) = D.what₂.eMt (Y.tup t) ((i : ℕ) + 1)
      ((D.what₂.Zj (Y.tup t) ((i : ℕ) + 1)).starProjection (D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) x)) := by
    intro x
    obtain ⟨x, rfl⟩ := (e i t).surjective x
    rw [h4', h5', hπe]
  have hset : {x | D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) x ∈ D.what₂.TjSet (Y.tup t) ((i : ℕ) + 1)} =
      π '' {x | D.what₂.jMt (Y.tup t) ((i : ℕ) + 1) x ∈ (D.what₂.MtLat (Y.tup t) ((i : ℕ) + 1)).carrier} := by
    ext x
    constructor
    · rintro ⟨m, hm, hx⟩
      obtain ⟨u, rfl⟩ := carrier_subset _ _ m hm
      exact ⟨u, hm, jMt_injective _ _ ((hπ u).trans hx)⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨_, hu, (hπ u).symm⟩
  unfold Idx.TjL
  rw [hset, ← Submodule.map_span, h6]
  ext x
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, (hπe y).symm⟩
  · rintro ⟨_, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, hy, rfl⟩, hπe y⟩
end GlobalTheory.Mem.LiftForms
