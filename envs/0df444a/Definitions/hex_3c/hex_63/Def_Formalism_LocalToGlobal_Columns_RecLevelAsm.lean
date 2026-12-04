-- Prove2me | Definitions.hex_3c.hex_63.Def_Formalism_LocalToGlobal_Columns_RecLevelAsm
-- name    : Formalism_LocalToGlobal_Columns_RecLevelAsm
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:06:16.473484+00:00
-- url     : https://prove2.me/theorems/3c632f56-1a6b-5ad0-94b4-81b84980fba9
-- title:
--   Rec Level Asm
-- statement:
--   Definitions and structural lemmas for Rec Level Asm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/RecLevelAsm.lean

import Definitions.hex_63.hex_5a.Def_Formalism_LocalToGlobal_Columns_RecLevelCls
import Definitions.hex_c4.hex_19.Def_Formalism_LocalToGlobal_Columns_RecLevelTop
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_77.hex_8c.Def_Formalism_LocalToGlobal_Columns_RecLevelHost
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_d8.hex_bf.Thm_Formalism_L2_Col_decoOf_ptOf
import Theorems.hex_a6.hex_99.Thm_Formalism_L2_Col_levU_y_bij
import Theorems.hex_77.hex_e8.Thm_Formalism_L2_Col_levU_y_lat
import Theorems.hex_db.hex_28.Thm_Formalism_L2_Col_rlc_ratHom_stabRat
import Theorems.hex_b2.hex_0a.Thm_Formalism_L2_Col_stabRat_injective
import Theorems.hex_5d.hex_b4.Thm_Formalism_L2_Col_stabRat_lat
import Theorems.hex_5b.hex_cb.Thm_Formalism_L2_Col_stabRat_range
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
open Formalism.L2.DIV (Pl kP St redAt redFn)
section Pack
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
structure RecCls (hc : Formalism.BasicNotions.CMData F E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (Lb : Submodule (𝓞 E) (Fin n → E))
    (U : Subgroup (GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))) {cls : Type} (stab : cls → Type) [∀ c, Group (stab c)]
    (lat : cls → Submodule (𝓞 E) (Fin n → E)) where
  y : cls → Formalism.UG.UPts hc.sig J (FiniteAdeleRing (𝓞 F) F)
  y_bij : Function.Bijective (fun c : cls =>
    (Quotient.mk'' (y c) : Formalism.UG.ClassSet
      ((Formalism.UG.ratPts hc.sig J (FiniteAdeleRing (𝓞 F) F)).subgroupOf (Formalism.UG.UPts hc.sig J (FiniteAdeleRing (𝓞 F) F)))
      (U.subgroupOf (Formalism.UG.UPts hc.sig J (FiniteAdeleRing (𝓞 F) F)))))
  y_lat : ∀ c (x : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F),
    x ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F)
      (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) (lat c) ↔
    ((((y c : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))⁻¹ : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
      Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) *ᵥ x ∈
      Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) Lb
  stabI : ∀ c, stab c →* Formalism.UG.UJ (hc.sig : E →+* E) J
  stabI_inj : ∀ c, Function.Injective (stabI c)
  stabI_range : ∀ c (γ : GL (Fin n) E) (hγ : γ ∈ Formalism.UG.UJ (hc.sig : E →+* E) J),
    (⟨γ, hγ⟩ : Formalism.UG.UJ (hc.sig : E →+* E) J) ∈ (stabI c).range ↔
      Formalism.UG.bc (Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) γ ∈
        U.map (MulAut.conj (y c : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))).toMonoidHom
  stabI_lat : ∀ c (γ : stab c) (x : Fin n → E),
    x ∈ lat c ↔ (((stabI c γ : GL (Fin n) E) : Matrix (Fin n) (Fin n) E) *ᵥ x) ∈ lat c
end Pack
section Dia
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E) (n : ℕ) [NeZero n] (ST SG : Finset (Pl E)) (H : Subgroup (GLG E n SG))
theorem rla_dia_inv (c : DiaG E ST) (d : DecoSet E n ST SG) : (d.dia c⁻¹).dia c = d := by
  apply Subtype.ext
  show (d.1.dia c⁻¹).dia c = d.1
  ext <;> simp [Deco.dia, ← mul_assoc]
theorem rla_dia_inv' (c : DiaG E ST) (d : DecoSet E n ST SG) : (d.dia c).dia c⁻¹ = d := by
  apply Subtype.ext
  show (d.1.dia c).dia c⁻¹ = d.1
  ext <;> simp [Deco.dia, ← mul_assoc]
theorem rla_dia_inj (c : DiaG E ST) {d d' : DecoSet E n ST SG} (h : d.dia c = d'.dia c) : d = d' := by
  rw [← rla_dia_inv' n ST SG c d, h, rla_dia_inv' n ST SG c d']
theorem DecoSet.dia_L (c : DiaG E ST) (d : DecoSet E n ST SG) : (d.dia c).1.L = d.1.L := by
  show (d.1.dia c).L = d.1.L
  unfold Deco.L
  congr 1
  ext x
  simp only [Deco.dia, Set.mem_setOf_eq, Units.mul_right_eq_zero]
theorem decoOfD_ptOfD (hS : DecoPtSurj hc n ST SG) (c : DiaG E ST) (d : DecoSet E n ST SG) :
    decoOfD n ST SG c (ptOfD hc n ST SG c d : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d := by
  show (decoOf ST SG (ptOf hc n ST SG (d.dia c⁻¹) : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F))).dia c = d
  rw [decoOf_ptOf hc n ST SG hS (d.dia c⁻¹)]
  exact rla_dia_inv n ST SG c d
theorem levU_y_bijD (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) (s : DecoCl n ST SG H → DecoSet E n ST SG)
    (hs : ∀ c, decoCls n ST SG H (s c) = c) :
    Function.Bijective (fun c : DecoCl n ST SG H =>
      (Quotient.mk'' (ptOfD hc n ST SG c₀ (s c)) : AdCl hc n ST SG H)) := by
  classical

  let Φ : DecoCl n ST SG H → DecoCl n ST SG H := fun q => Quotient.liftOn' q
    (fun d => decoCls n ST SG H (d.dia c₀⁻¹)) (fun a b hab => by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
      rw [← hg]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)))
  let Ψ : DecoCl n ST SG H → DecoCl n ST SG H := fun q => Quotient.liftOn' q
    (fun d => decoCls n ST SG H (d.dia c₀)) (fun a b hab => by
      obtain ⟨g, hg⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hab)
      rw [← hg]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨g, rfl⟩)))
  have hΦΨ : ∀ q, Φ (Ψ q) = q := by
    intro q
    induction q using Quotient.inductionOn' with
    | h d =>
      show decoCls n ST SG H ((d.dia c₀).dia c₀⁻¹) = _
      rw [rla_dia_inv' n ST SG c₀ d]
      rfl
  have hΨΦ : ∀ q, Ψ (Φ q) = q := by
    intro q
    induction q using Quotient.inductionOn' with
    | h d =>
      show decoCls n ST SG H ((d.dia c₀⁻¹).dia c₀) = _
      rw [rla_dia_inv n ST SG c₀ d]
      rfl
  have hΦ : Function.Bijective Φ := Function.bijective_iff_has_inverse.mpr ⟨Ψ, hΨΦ, hΦΨ⟩
  let s' : DecoCl n ST SG H → DecoSet E n ST SG := fun c => (s (Ψ c)).dia c₀⁻¹
  have hs' : ∀ c, decoCls n ST SG H (s' c) = c := by
    intro c
    calc decoCls n ST SG H (s' c) = Φ (decoCls n ST SG H (s (Ψ c))) := rfl
      _ = Φ (Ψ c) := by rw [hs (Ψ c)]
      _ = c := hΦΨ c
  have hF := levU_y_bij hc n ST SG H hS s' hs'
  have heq : (fun c : DecoCl n ST SG H => (Quotient.mk'' (ptOfD hc n ST SG c₀ (s c)) : AdCl hc n ST SG H)) =
      (fun c => (Quotient.mk'' (ptOf hc n ST SG (s' (Φ c))) : AdCl hc n ST SG H)) := by
    funext c
    show _ = (Quotient.mk'' (ptOf hc n ST SG ((s (Ψ (Φ c))).dia c₀⁻¹)) : AdCl hc n ST SG H)
    rw [hΨΦ c]
    rfl
  rw [heq]
  exact hF.comp hΦ
theorem rla_mem_stab_dia (c : DiaG E ST) (d : DecoSet E n ST SG) (g : UF E n × H) :
    g ∈ MulAction.stabilizer (UF E n × H) (d.dia c) ↔ g ∈ MulAction.stabilizer (UF E n × H) d := by
  simp only [MulAction.mem_stabilizer_iff]
  constructor
  · intro h
    exact rla_dia_inj n ST SG c (d := g • d) (d' := d) h
  · intro h
    show (g • d).dia c = d.dia c
    rw [h]
theorem rla_mem_range_stabRat (d : DecoSet E n ST SG) (γ : URat hc n) :
    γ ∈ (stabRat hc n ST SG H d).range ↔ ∃ h : H, (ratHom hc n γ, h) ∈ MulAction.stabilizer (UF E n × H) d := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a.1.2, ?_⟩
    rw [rlc_ratHom_stabRat hc n ST SG H d a]
    exact a.2
  · rintro ⟨h, hmem⟩
    refine ⟨⟨(ratHom hc n γ, h), hmem⟩, ?_⟩
    apply (ratHom_bijective hc n).1
    rw [rlc_ratHom_stabRat]
theorem stabRat_rangeD (c : DiaG E ST) (d : DecoSet E n ST SG) (y : UAd hc n)
    (hy : decoOfD n ST SG c (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d) (γ : URat hc n) :
    γ ∈ (stabRat hc n ST SG H d).range ↔
      Formalism.UG.bc (Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)) (γ : GL (Fin n) E) ∈
        (levU hc n ST SG H).map (MulAut.conj (y : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F))).toMonoidHom := by
  have hy' : decoOf ST SG (y : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)) = d.dia c⁻¹ := by
    rw [← hy]
    exact (rla_dia_inv' n ST SG c _).symm
  rw [← stabRat_range hc n ST SG H (d.dia c⁻¹) y hy' γ, rla_mem_range_stabRat, rla_mem_range_stabRat]
  simp only [rla_mem_stab_dia]
theorem levU_y_latD (hS : DecoPtSurj hc n ST SG) (c : DiaG E ST) (d : DecoSet E n ST SG)
    (x : Fin n → E ⊗[F] FiniteAdeleRing (𝓞 F) F) :
    x ∈ Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F)
      (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) d.1.L ↔
    ((((ptOfD hc n ST SG c d : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)))⁻¹ : GL (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) :
      Matrix (Fin n) (Fin n) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) *ᵥ x ∈
      Formalism.UG.latS (F := F) (FiniteAdeleRing (𝓞 F) F)
        (Formalism.UG.tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (Formalism.UG.intOE E) (Formalism.UG.intAd F)) (baseLb E n ST) := by
  rw [← DecoSet.dia_L n ST SG c⁻¹ d]
  exact levU_y_lat hc n ST SG hS (d.dia c⁻¹) x
def recCls (hS : DecoPtSurj hc n ST SG) (c₀ : DiaG E ST) (s : DecoCl n ST SG H → DecoSet E n ST SG)
    (hs : ∀ c, decoCls n ST SG H (s c) = c) :
    RecCls hc (1 : Matrix (Fin n) (Fin n) E) (baseLb E n ST) (levU hc n ST SG H)
      (fun c => MulAction.stabilizer (UF E n × H) (s c)) (fun c => (s c).1.L) where
  y c := ptOfD hc n ST SG c₀ (s c)
  y_bij := levU_y_bijD hc n ST SG H hS c₀ s hs
  y_lat c x := levU_y_latD hc n ST SG hS c₀ (s c) x
  stabI c := stabRat hc n ST SG H (s c)
  stabI_inj c := stabRat_injective hc n ST SG H (s c)
  stabI_range c γ hγ := stabRat_rangeD hc n ST SG H c₀ (s c) _ (decoOfD_ptOfD hc n ST SG hS c₀ (s c)) ⟨γ, hγ⟩
  stabI_lat c γ x := stabRat_lat hc n ST SG H (s c) γ x
end Dia
end Formalism.L2.Col


