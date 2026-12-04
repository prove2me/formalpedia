-- Prove2me | Definitions.hex_39.hex_e8.Def_Formalism_LocalToGlobal_Columns_TwQLev
-- name    : Formalism_LocalToGlobal_Columns_TwQLev
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:49:56.197481+00:00
-- url     : https://prove2.me/theorems/39e83b82-9021-53d0-9e25-86aa8eadc49e
-- title:
--   Tw QLev
-- statement:
--   Definitions and structural lemmas for Tw QLev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TwQLev.lean

import Definitions.hex_11.hex_47.Def_Formalism_LocalToGlobal_Columns_RecLevelStep
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_e6.hex_f8.Def_Formalism_LocalToGlobal_Columns_TwQDefs
import Definitions.hex_bc.hex_d8.Def_Formalism_LocalToGlobal_Columns_TwQThetaOpen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_6e.hex_55.Thm_Formalism_L2_Col_BasePi_over_unique
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_a0.hex_5e.Thm_Formalism_L2_Col_IsFrameMod_sub
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_19.hex_36.Thm_Formalism_L2_Col_baseLb_dual
import Theorems.hex_dd.hex_2f.Thm_Formalism_L2_Col_baseLb_fin
import Theorems.hex_84.hex_3d.Thm_Formalism_L2_Col_baseLb_int
import Theorems.hex_14.hex_10.Thm_Formalism_L2_Col_baseLb_span
import Theorems.hex_e9.hex_e4.Thm_Formalism_L2_Col_fLoc_L
import Theorems.hex_0d.hex_03.Thm_Formalism_L2_Col_fLoc_natCast_smul_eq_zero_of_dvd
import Theorems.hex_48.hex_19.Thm_Formalism_L2_Col_fLoc_ne
import Theorems.hex_b8.hex_be.Thm_Formalism_L2_Col_fMod_card
import Theorems.hex_a0.hex_e3.Thm_Formalism_L2_Col_kOne_le_unipotentLevel
import Theorems.hex_b5.hex_41.Thm_Formalism_L2_Col_levLoc_eq_levelVL
import Theorems.hex_29.hex_ef.Thm_Formalism_L2_Col_levLoc_eq_stabFun
import Theorems.hex_ae.hex_4f.Thm_Formalism_L2_Col_levLoc_le
import Theorems.hex_8e.hex_17.Thm_Formalism_L2_Col_levLoc_le_levelVL
import Theorems.hex_7d.hex_76.Thm_Formalism_L2_Col_levTyp_eq_one
import Theorems.hex_7c.hex_b5.Thm_Formalism_L2_Col_levU_compact
import Theorems.hex_3d.hex_c7.Thm_Formalism_L2_Col_levU_eq_prod
import Theorems.hex_51.hex_a9.Thm_Formalism_L2_Col_levU_le_UAd
import Theorems.hex_d2.hex_31.Thm_Formalism_L2_Col_mem_kOne_of_congruent_one
import Theorems.hex_78.hex_93.Thm_Formalism_L2_Col_mem_plUnder_iff_norm
import Theorems.hex_71.hex_74.Thm_Formalism_L2_Col_rlt_exists_a
import Theorems.hex_84.hex_02.Thm_Formalism_L2_Col_rlt_isClosed_UAd
import Theorems.hex_ff.hex_2d.Thm_Formalism_L2_Col_rlt_isOpen_intAf
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
namespace Formalism.L2.Col
open Formalism.L2.DIV (Pl kP St redAt redFn underPl)
open Formalism.UG
section QLev
variable {F E K : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] [Field K]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {Θ : LevQFam E K n Q}
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
abbrev qFst (q : QLoc hc n Q Θ) (P : Q) : GL (Fin n) (E ⊗[F] (qv F P.1).adicCompletion F) →* GL (Fin n) ((qv F P.1).adicCompletion F) :=
  bc ((RingHom.fst _ _).comp (q.sp P).toRingHom)
structure QOpen (q : QLoc hc n Q Θ) : Prop where
  princ : ∀ P : Q, ∃ N : ℕ, 0 < N ∧ ∀ x ∈ levelVL hc.sig (1 : Matrix (Fin n) (Fin n) E) (qv F P.1) (stdLat E n),
    (∀ y ∈ Formalism.L2.Herm.locL (qv F P.1) (stdLat E n), ∃ z ∈ Formalism.L2.Herm.locL (qv F P.1) (stdLat E n),
      (x : Matrix (Fin n) (Fin n) (E ⊗[F] (qv F P.1).adicCompletion F)) *ᵥ y - y =
        (N : E ⊗[F] (qv F P.1).adicCompletion F) • z) → qFst q P x ∈ q.U P
  glob : ∃ a : 𝓞 E, a ≠ 0 ∧ ∀ u ∈ UAd hc n, ∀ s : Fin n → Fin n → Formalism.L2.Herm.intAf F E,
    (∀ i j, (u : Matrix (Fin n) (Fin n) 𝒜) i j = (1 : Matrix (Fin n) (Fin n) 𝒜) i j + iA F E (algebraMap (𝓞 E) E a) * s i j) →
    ∀ P : Q, q.at P u ∈ q.U P
variable (q : QLoc hc n Q Θ) (H : Subgroup (GLG E n SG))
theorem mem_levUQ {x : GL (Fin n) 𝒜} :
    x ∈ levUQ hc n ST SG Q H q ↔ x ∈ levU hc n ST SG H ∧ ∀ P : Q, q.at P x ∈ q.U P := by
  unfold levUQ
  rw [Subgroup.mem_inf]
  simp only [Subgroup.mem_iInf, Subgroup.mem_comap]
  rfl
theorem levUQ_le : levUQ hc n ST SG Q H q ≤ levU hc n ST SG H := inf_le_left
def lqRes (P : Q) : levUQ hc n ST SG Q H q →* q.U P where
  toFun x := ⟨q.at P x.1, ((mem_levUQ q H).1 x.2).2 P⟩
  map_one' := by
    ext1
    show q.at P 1 = 1
    simp only [QLoc.at, map_one]
  map_mul' a b := by
    ext1
    show q.at P (a.1 * b.1) = q.at P a.1 * q.at P b.1
    simp only [QLoc.at, map_mul]
def chiQ (σ₀ : K →+* ℂ) : levUQ hc n ST SG Q H q →* ℂˣ :=
  ∏ P : Q, (Units.map σ₀.toMonoidHom).comp ((q.chr P).comp (lqRes q H P))
variable (ST) in

def qUloc (v : HeightOneSpectrum (𝓞 F)) : Subgroup (GL (Fin n) (E ⊗[F] v.adicCompletion F)) :=
  levLoc hc n ST SG H v ⊓ ⨅ (P : Q) (h : qv F P.1 = v), h ▸ (q.U P).comap (qFst q P)
theorem mem_qUloc (v : HeightOneSpectrum (𝓞 F)) (x : GL (Fin n) (E ⊗[F] v.adicCompletion F)) :
    x ∈ qUloc ST q H v ↔ x ∈ levLoc hc n ST SG H v ∧ ∀ (P : Q) (h : qv F P.1 = v), x ∈ h ▸ (q.U P).comap (qFst q P) := by
  unfold qUloc
  rw [Subgroup.mem_inf]
  simp only [Subgroup.mem_iInf]
section Top
attribute [local instance] rlt_top rlt_topRing adeles_t2Space
theorem lq_open (hQ : QOpen q) : IsOpen {x : UAd hc n | (x : GL (Fin n) 𝒜) ∈ levUQ hc n ST SG Q H q} := by
  classical
  obtain ⟨a1, ha10, ha1⟩ := hQ.glob
  obtain ⟨a0, ha00, ha0⟩ := rlt_exists_a (ST ∪ SG)
  set a : 𝓞 E := a1 * a0 with ha_def
  have ha0' : (algebraMap (𝓞 E) E a) ≠ 0 := by
    rw [ha_def, map_mul]
    exact mul_ne_zero (by simpa using ha10) (by simpa using ha00)
  set c : 𝒜 := iA F E (algebraMap (𝓞 E) E a)⁻¹ with hc'
  have hca : iA F E (algebraMap (𝓞 E) E a) * c = 1 := by
    rw [hc', ← map_mul, mul_inv_cancel₀ ha0', map_one]
  let W : Set (GL (Fin n) 𝒜) := {u | ∀ i j, c * ((u : Matrix (Fin n) (Fin n) 𝒜) i j - (1 : Matrix (Fin n) (Fin n) 𝒜) i j) ∈
    Formalism.L2.Herm.intAf F E}
  have hWo : IsOpen W := by
    have : W = ⋂ i, ⋂ j, (fun u : GL (Fin n) 𝒜 => c * ((u : Matrix (Fin n) (Fin n) 𝒜) i j - (1 : Matrix (Fin n) (Fin n) 𝒜) i j)) ⁻¹'
        (Formalism.L2.Herm.intAf F E : Set 𝒜) := by
      ext u; simp [W]
    rw [this]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => rlt_isOpen_intAf.preimage ?_
    exact continuous_const.mul ((Units.continuous_val.matrix_elem i j).sub continuous_const)
  have hW1 : (1 : GL (Fin n) 𝒜) ∈ W := by
    intro i j
    simp
  have hsub : ∀ u ∈ UAd hc n, u ∈ W → u ∈ levUQ hc n ST SG Q H q := by
    intro u hu hW
    have hs : ∀ i j, (u : Matrix (Fin n) (Fin n) 𝒜) i j =
        (1 : Matrix (Fin n) (Fin n) 𝒜) i j + iA F E (algebraMap (𝓞 E) E a) * (⟨_, hW i j⟩ : Formalism.L2.Herm.intAf F E) := by
      intro i j
      show _ = _ + iA F E (algebraMap (𝓞 E) E a) * (c * _)
      rw [← mul_assoc, hca, one_mul]
      ring
    refine (mem_levUQ q H).2 ⟨kOne_le_unipotentLevel hc n ST SG H (mem_kOne_of_congruent_one hc n ST SG a
      (fun P hP => Ideal.mul_mem_left _ _ (ha0 P (Finset.mem_union_left _ hP)))
      (fun P hP => Ideal.mul_mem_left _ _ (ha0 P (Finset.mem_union_right _ hP))) hu (fun i j => ⟨_, hW i j⟩) hs), ?_⟩
    refine ha1 u hu (fun i j => Formalism.L2.DIV.oToS F E a0 * ⟨_, hW i j⟩) (fun i j => ?_)
    refine (hs i j).trans ?_
    have e : (iA F E (algebraMap (𝓞 E) E a) : 𝒜) =
        iA F E (algebraMap (𝓞 E) E a1) * ((Formalism.L2.DIV.oToS F E a0 : Formalism.L2.Herm.intAf F E) : 𝒜) := by
      rw [ha_def, map_mul, map_mul]
      rfl
    show _ = _ + _ * (((Formalism.L2.DIV.oToS F E a0 : Formalism.L2.Herm.intAf F E) : 𝒜) * _)
    rw [e, mul_assoc]
  have hnh : (((levUQ hc n ST SG Q H q).subgroupOf (UAd hc n) : Subgroup (UAd hc n)) : Set (UAd hc n)) ∈ nhds (1 : UAd hc n) := by
    refine Filter.mem_of_superset ((hWo.preimage continuous_subtype_val).mem_nhds hW1) ?_
    intro x hx
    exact hsub x.1 x.2 hx
  exact Subgroup.isOpen_of_mem_nhds _ hnh
theorem lq_compact (hQ : QOpen q) : IsCompact (levUQ hc n ST SG Q H q : Set (GL (Fin n) 𝒜)) := by
  have hcl : IsClosed (((levUQ hc n ST SG Q H q).subgroupOf (UAd hc n) : Subgroup (UAd hc n)) : Set (UAd hc n)) :=
    Subgroup.isClosed_of_isOpen _ (lq_open q H hQ)
  have hUA : levUQ hc n ST SG Q H q ≤ UAd hc n := (levUQ_le q H).trans (levU_le_UAd hc n ST SG H)
  have himg : (levUQ hc n ST SG Q H q : Set (GL (Fin n) 𝒜)) =
      Subtype.val '' (((levUQ hc n ST SG Q H q).subgroupOf (UAd hc n) : Subgroup (UAd hc n)) : Set (UAd hc n)) := by
    ext u
    constructor
    · intro hu
      exact ⟨⟨u, hUA hu⟩, hu, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
  have hclosed : IsClosed (levUQ hc n ST SG Q H q : Set (GL (Fin n) 𝒜)) := by
    rw [himg]
    exact (rlt_isClosed_UAd hc n).isClosedEmbedding_subtypeVal.isClosedMap _ hcl
  exact (levU_compact hc n ST SG H).of_isClosed_subset hclosed (levUQ_le q H)
end Top
section Step
variable {π : 𝓞 E} {T f : ℕ} (Hw : ∀ w : SG, Subgroup (GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)))
def badQ' (SG Q : Finset (Pl E)) : Set (HeightOneSpectrum (𝓞 F)) := plUnder F SG ∪ {v | ∃ P : Q, qv F P.1 = v}
variable (q : QLoc hc n Q Θ)
theorem qUloc_of_not (v : HeightOneSpectrum (𝓞 F)) (hv : ∀ P : Q, qv F P.1 ≠ v) :
    qUloc ST q (Subgroup.pi Set.univ Hw) v = levLoc hc n ST SG (Subgroup.pi Set.univ Hw) v := by
  apply le_antisymm
  · intro x hx
    exact ((mem_qUloc q _ v x).1 hx).1
  · intro x hx
    exact (mem_qUloc q _ v x).2 ⟨hx, fun P h => absurd h (hv P)⟩
theorem levUQ_eq_prod (x : GL (Fin n) 𝒜) :
    x ∈ levUQ hc n ST SG Q (Subgroup.pi Set.univ Hw) q ↔
      x ∈ UPts hc.sig (1 : Matrix (Fin n) (Fin n) E) (FiniteAdeleRing (𝓞 F) F) ∧
        ∀ v, bc (prV (E := E) v) x ∈ qUloc ST q (Subgroup.pi Set.univ Hw) v := by
  rw [mem_levUQ, levU_eq_prod hc n ST SG Hw x]
  constructor
  · rintro ⟨⟨hU, hloc⟩, hQ⟩
    refine ⟨hU, fun v => (mem_qUloc q _ v _).2 ⟨hloc v, fun P h => ?_⟩⟩
    subst h
    exact hQ P
  · rintro ⟨hU, hloc⟩
    refine ⟨⟨hU, fun v => ((mem_qUloc q _ v _).1 (hloc v)).1⟩, fun P => ?_⟩
    exact ((mem_qUloc q _ _ _).1 (hloc (qv F P.1))).2 P rfl
variable (hc n)
def stepOfQ (hB : BasePi ST π) (hTπ : π * cO E π = (T : 𝓞 E)) (hST : ∀ P : Pl E, P ∈ ST ↔ π ∈ P.asIdeal)
    (hcard : ∀ P ∈ ST, Nat.card (𝓞 E ⧸ P.asIdeal) = T) (hSG : ∀ v : HeightOneSpectrum (𝓞 F), (T : 𝓞 F) ∈ v.asIdeal → v ∉ plUnder F SG)
    (hidx : (baseLb E n ST).toAddSubgroup.relIndex
      (Submodule.span (𝓞 E) (Formalism.BasicNotions.dualSet (hc.sig : E →+* E) (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST))).toAddSubgroup = T ^ (2 * f))
    (lam : (Subgroup.pi Set.univ Hw : Subgroup (GLG E n SG)) →* ℂˣ)
    (hQ : QOpen q) (hQT : ∀ P : Q, (T : 𝓞 F) ∉ (qv F P.1).asIdeal) (σ₀ : K →+* ℂ) :
    Formalism.L2.Forms.StepLevel F E hc.sig (1 : Matrix (Fin n) (Fin n) E) T f (badQ' SG Q) where
  Lb := baseLb E n ST
  Lb_fin := baseLb_fin n ST
  Lb_span := baseLb_span n ST
  Lb_int := baseLb_int hc n ST
  Lb_dual := baseLb_dual hc n ST (fun P hP => (hST P).1 hP) hTπ
  Lb_index := hidx
  Uloc := qUloc ST q (Subgroup.pi Set.univ Hw)
  Uloc_le v := le_trans inf_le_left (levLoc_le hc n ST SG _ v)
  Uloc_lev v := le_trans inf_le_left (levLoc_le_levelVL hc n ST SG _ v)
  Uloc_hyp v hv hT := by
    rw [qUloc_of_not Hw q v (fun P h => hv (Or.inr ⟨P, h⟩))]
    exact levLoc_eq_levelVL hc n ST SG _ v
      (fun h => hT ((mem_plUnder_iff_norm hc hST T hTπ v).1 h)) (fun h => hv (Or.inl h))
  fM v _ := fMod hc n ST v
  fT v _ := fLoc hc n ST v
  fT_ne v h := fLoc_ne hc n v hB ((mem_plUnder_iff_norm hc hST T hTπ v).2 h)
  fT_T v _ x := fLoc_natCast_smul_eq_zero_of_dvd hc n v hB T ⟨cO E π, hTπ.symm⟩ x
  fM_card v h := by
    obtain ⟨P, hP, hov⟩ := (mem_plUnder_iff_norm hc hST T hTπ v).2 h
    rw [fMod_card hc n v hB hP hov (hB.over_unique hc hP hov), hcard P hP]
  fT_L v _ x hx := fLoc_L hc n v x hx
  UlocAlt v h := by
    rw [qUloc_of_not Hw q v (fun P hP => hQT P (hP ▸ h))]
    exact levLoc_eq_stabFun hc n SG _ v hB (hSG v h)
  U := levUQ hc n ST SG Q (Subgroup.pi Set.univ Hw) q
  U_eq x := levUQ_eq_prod Hw q x
  U_compact := lq_compact q _ hQ
  U_open := lq_open q _ hQ
  chi := (levTyp lam).comp (Subgroup.inclusion (levUQ_le q _)) * (chiQ q _ σ₀)⁻¹
  chi_triv x h := by
    have h1 : levTyp lam (Subgroup.inclusion (levUQ_le q _) x) = 1 :=
      levTyp_eq_one hc n ST SG _ lam _ fun v hv => h v (Or.inl hv)
    have h2 : chiQ q _ σ₀ x = 1 := by
      unfold chiQ
      rw [MonoidHom.finsetProd_apply]
      refine Finset.prod_eq_one fun P _ => ?_
      have hx : lqRes q (Subgroup.pi Set.univ Hw) P x = 1 := by
        ext1
        show q.at P x.1 = 1
        simp only [QLoc.at]
        rw [h (qv F P.1) (Or.inr ⟨P, rfl⟩), map_one]
      simp only [MonoidHom.comp_apply, hx, map_one]
    show levTyp lam (Subgroup.inclusion (levUQ_le q _) x) * (chiQ q _ σ₀ x)⁻¹ = 1
    rw [h1, h2, inv_one, one_mul]
end Step
end QLev
end Formalism.L2.Col


