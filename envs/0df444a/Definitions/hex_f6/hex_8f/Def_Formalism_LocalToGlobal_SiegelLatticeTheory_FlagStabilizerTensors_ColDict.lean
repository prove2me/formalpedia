-- Prove2me | Definitions.hex_f6.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ColDict
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:14:10.495156+00:00
-- url     : https://prove2.me/theorems/f68fa660-3a41-5fac-9471-ae4e8254e47a
-- title:
--   Col Dict
-- statement:
--   Definitions and structural lemmas for Col Dict, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/ColDict.lean

import Mathlib
import Definitions.hex_9c.hex_ca.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_ParametersTermRelations
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open scoped Classical InnerProductSpace TensorProduct
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
namespace Formalism.L2.SG.ColDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Frames
variable {D : D7}
def xFr (D : D7) (j : Fin (D.R.N 0)) : (VS D).V :=
  D.sp.iXY 0 ((D.sp.X 0).frame (Fin.cast (Formalism.L2.Forms.rankN D 0 (Nat.zero_le _)).symm j))
variable (X : HidaSetting D)
def qFr (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (j : Fin (D.R.N 0)) : (VS D).V := wt.symm (xFr D j)
def rvV (v : InfinitePlace X.B.I.F) (x : (VS D).V) : Fin X.B.I.n → ℂ := rv X.B.I v (X.crd x)
def qA (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (j : Fin (D.R.N 0)) : VA X.B.I := incl X.B.I (X.crd (qFr wt j))
def RepF (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F)
    (h : X.B.I.Gf)
    (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
      (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) : Prop :=
  ∀ j, X.B.I.fmat h *ᵥ qA X wt j =
    ∑ i, ιA.symm (y.1.1 i j) •
      qA X wt i
def gramQ (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (v : InfinitePlace X.B.I.F) :
    Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ :=
  Matrix.of fun a b => hJ (X.B.I.ε v) (rvV X v (qFr wt a)) (rvV X v (qFr wt b))
def sTil (wt : (VS D).V ≃ₗ[D.host.E] (VS D).V) (s : X.B.I.Ginf) (τ : D.what₂.Tau) :
    Matrix (Fin (D.R.N 0)) (Fin (D.R.N 0)) ℂ :=
  (gramQ X wt (X.pl.symm τ))⁻¹ * Matrix.of fun a b =>
    hJ (X.B.I.ε (X.pl.symm τ)) (rvV X (X.pl.symm τ) (qFr wt a))
      (uMat (s (X.pl.symm τ)) *ᵥ rvV X (X.pl.symm τ) (qFr wt b))
end Frames
section Transport
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
structure Transport (F : Formalism.L2.Forms.Forms0 D u) where

  wt : (VS D).V ≃ₗ[D.host.E] (VS D).V
  wt_isom : ∀ x y, (VS D).hT (wt x) (wt y) = (VS D).hT x y
  wt_e : ∀ a, wt (X.eX a) = D.sp.hypE a
  wt_f : ∀ a, wt (X.fY a) = D.sp.hypF a
  weight_z : wt (X.zu u) = D.zmOf u

  ιA : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F ≃+* D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F
  ιA_rat : ∀ x : X.B.I.E, ιA (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F) x) =
    Formalism.UG.inclE (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (X.ιE x)
  ιA_int : ∀ a, a ∈ IntAf X.B.I.F X.B.I.E ↔ ιA a ∈ IntAf D.host.F D.host.E

  h0 : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
    (FiniteAdeleRing (𝓞 D.host.F) D.host.F)

  hc : (D.mem u).C.cls 0 → Hfin X u
  hc_rep : ∀ c, RepF X wt ιA (hc c : X.B.I.Gf) (F.cls0.y c * h0⁻¹)

  J : X.Vpi u →ₗ⋆[ℂ] (Formalism.L2.Forms.Fr D 0 (Nat.zero_le _) → ℂ)

  J_eqv : ∀ s ∈ Hinf X u, ∀ (ξ : X.Vpi u) (y y' : Formalism.L2.Forms.Fr D 0 (Nat.zero_le _)),
    Formalism.L2.Forms.IsTr (sTil X wt s) y' y → J (X.piU u s ξ) y = J ξ y'

  J_val : ∀ ξ, J ξ ∈ Formalism.L2.Forms.ValC (Formalism.L2.Forms.gramC (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
    (Formalism.L2.Forms.embT D)) (Formalism.L2.Forms.lamT u 0)

  J_isom : ∀ (c : (D.mem u).C.cls 0) (ξ η : X.Vpi u),
    (D.fm u).ipV 0 c (fun z => J ξ (F.val0.eY z))
      (fun z => J η (F.val0.eY z)) = ⟪η, ξ⟫_ℂ
end Transport
section Dict
variable {D : D7} (X : HidaSetting D) (u : D.what₂.Word)
def shP (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (h : Hfin X u) : X.Vpi u :=
  (InnerProductSpace.toDual ℂ (X.Vpi u)).symm
    (LinearMap.toContinuousLinearMap ((LinearMap.proj ((1 : Hinf X u), h)).comp T))
theorem rieszVector_add (T T' : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (h : Hfin X u) :
    shP X u (T + T') h = shP X u T h + shP X u T' h := by
  simp only [shP, LinearMap.comp_add, map_add]
theorem rieszVector_smul (c : ℂ) (T : X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) (h : Hfin X u) :
    shP X u (c • T) h = (starRingEnd ℂ c) • shP X u T h := by
  simp only [shP, LinearMap.comp_smul, map_smul, map_smulₛₗ]
variable {u} {F : Formalism.L2.Forms.Forms0 D u}
def dictA (Tr : Transport X u F) :
    (X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) →ₗ[ℂ] ((D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) where
  toFun T := fun c z => Tr.J (shP X u T (Tr.hc c)) (F.val0.eY z)
  map_add' T T' := by
    funext c z
    simp [rieszVector_add]
  map_smul' a T := by
    funext c z
    simp [rieszVector_smul]
def colDictL (Tr : Transport X u F) (hK : X.LevelSubgroupCharacter) :
    Cu X u hK →ₗ[ℂ] ((D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) :=
  (dictA X Tr).comp (Cu X u hK).subtype
def rtr (δ : Hfin X u) :
    (X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) →ₗ[ℂ] (X.Vpi u →ₗ[ℂ] (Hinf X u × Hfin X u → ℂ)) where
  toFun T :=
    { toFun := fun ξ y => T ξ (y * (1, δ))
      map_add' := fun ξ ξ' => by funext y; simp
      map_smul' := fun a ξ => by funext y; simp }
  map_add' T T' := by ext ξ y; simp
  map_smul' a T := by ext ξ y; simp
end Dict
section Stmts
variable {D : D7} (X : HidaSetting D) {u : D.what₂.Word} {F : Formalism.L2.Forms.Forms0 D u}
  (Tr : Transport X u F) (hK : X.LevelSubgroupCharacter)
def LevelMatch : Prop :=
  (∀ x : Fin (D.R.N 0) → D.host.E ⊗[D.host.F] FiniteAdeleRing (𝓞 D.host.F) D.host.F,
    (Tr.h0⁻¹).1.1 *ᵥ x ∈
      Formalism.UG.latS (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)
        (Formalism.UG.tensInt (F := D.host.F) (FiniteAdeleRing (𝓞 D.host.F) D.host.F) (Formalism.UG.intOE D.host.E)
          (Formalism.UG.intAd D.host.F)) F.cls0.lev.Lb ↔
    (∑ j, Tr.ιA.symm (x j) • qA X Tr.wt j) ∈ X.B.I.Lf) ∧
  ∀ (h : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
      (FiniteAdeleRing (𝓞 D.host.F) D.host.F)), RepF X Tr.wt Tr.ιA (h : X.B.I.Gf) y →
    (h ∈ Ku X u hK ↔ ((Tr.h0⁻¹ * y * Tr.h0 : Formalism.UG.UPts (Formalism.L2.Forms.sigD D)
        (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) : GL _ _) ∈
      F.cls0.lev.U) ∧
    ∀ (hk : h ∈ Ku X u hK) (hy : ((Tr.h0⁻¹ * y * Tr.h0 : Formalism.UG.UPts (Formalism.L2.Forms.sigD D)
        (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _)) (FiniteAdeleRing (𝓞 D.host.F) D.host.F)) : GL _ _) ∈
        F.cls0.lev.U),
      ((psiK X u hK ⟨h, hk⟩ : ℂˣ) : ℂ) = ((F.cls0.lev.chi ⟨_, hy⟩ : ℂˣ) : ℂ)
def ClsMatch : Prop :=
  ∀ h : Hfin X u, ∃! c : (D.mem u).C.cls 0, ∃ (γ : Gam X u) (κ : Ku X u hK),
    h = iotaF X u γ * Tr.hc c * (κ : Hfin X u)
def ColDictInto : Prop := ∀ T : Cu X u hK, colDictL X Tr hK T ∈ (D.mem u).A.Mu0
def ColDictBij : Prop :=
  Function.Injective (colDictL X Tr hK) ∧ ∀ φ ∈ (D.mem u).A.Mu0, ∃ T, colDictL X Tr hK T = φ
def colDict (hI : ColDictInto X Tr hK) (hB : ColDictBij X Tr hK) : Cu X u hK ≃ₗ[ℂ] (D.mem u).A.Mu0 :=
  LinearEquiv.ofBijective ((colDictL X Tr hK).codRestrict (D.mem u).A.Mu0 hI)
    ⟨fun a b h => hB.1 (congrArg Subtype.val h), fun φ => by
      obtain ⟨T, hT⟩ := hB.2 φ.1 φ.2
      exact ⟨T, Subtype.ext hT⟩⟩
def colDictT {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} {cs : ColSys X u what₂}
    (hinj : Function.Injective (sharp hK cs)) (hI : ColDictInto X Tr hK) (hB : ColDictBij X Tr hK) :
    Formalism.L2.SG.PackageTie2.ColT hinj ≃ₗ[ℂ] (D.mem u).A.Mu0 :=
  colDict X Tr hK hI hB
def toCu {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} {cs : ColSys X u what₂}
    {hinj : Function.Injective (sharp hK cs)} (T : Formalism.L2.SG.PackageTie2.ColT hinj) : Cu X u hK := T
def ColDictIsom {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)} (cs : ColSys X u what₂)
    (hinj : Function.Injective (sharp hK cs)) : Prop :=
  ∀ T T' : Formalism.L2.SG.PackageTie2.ColT hinj, inner ℂ T T' =
    (D.fm u).ipC 0 (colDictL X Tr hK (toCu X hK T)) (colDictL X Tr hK (toCu X hK T'))
def ColDictDia : Prop :=
  ∀ (v : (D.mem u).A.vT) (a : ((D.mem u).A.Fv v)ˣ) (k : ℤ), (k : (D.mem u).A.Fv v) = a →
    ∀ (δ : Hfin X u) (y : Formalism.UG.UPts (Formalism.L2.Forms.sigD D) (Formalism.L2.Forms.gramN D 0 (Nat.zero_le _))
      (FiniteAdeleRing (𝓞 D.host.F) D.host.F)), RepF X Tr.wt Tr.ιA (δ : X.B.I.Gf) (Tr.h0 * y * Tr.h0⁻¹) →
    Formalism.L2.Forms.IsDia F.cls0.lev (F.atT.eV v).1 (F.atT.eV v).2 k y →
    ∀ T ∈ Cu X u hK, dictA X Tr (rtr X δ T) = (D.mem u).A.rhoT v a (dictA X Tr T)
def ColDictWellDef : Prop :=
  ∀ Tr' : Transport X u F, LevelMatch X Tr hK → LevelMatch X Tr' hK →
    ∃ A : ((D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) ≃ₗ[ℂ] ((D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ),
      (D.mem u).A.Mu0.map (A : ((D.mem u).C.cls 0 → (D.mem u).C.Y 0 → ℂ) →ₗ[ℂ] _) = (D.mem u).A.Mu0 ∧
      (∀ φ ∈ (D.mem u).A.Mu0, ∀ ψ ∈ (D.mem u).A.Mu0, (D.fm u).ipC 0 (A φ) (A ψ) = (D.fm u).ipC 0 φ ψ) ∧
      ∀ T : Cu X u hK, colDictL X Tr' hK T = A (colDictL X Tr hK T)
def ColumnDictionary : Prop :=
  LevelMatch X Tr hK → Formalism.L2.SG.ColsDim.StabTriv (iotaF X u) (Ku X u hK) →
    ClsMatch X Tr hK ∧ ColDictInto X Tr hK ∧ ColDictBij X Tr hK ∧ ColDictDia X Tr hK ∧
      ColDictWellDef X Tr hK ∧
      ∀ (what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)) (cs : ColSys X u what₂)
        (hinj : Function.Injective (sharp hK cs)), ColReps hK cs → ColDictIsom X Tr hK cs hinj
end Stmts
def TransportExists (D : D7) (F : ∀ u, Formalism.L2.Forms.Forms0 D u) : Prop :=
  Formalism.L2.SG.ConcreteSettingExists.GapHyp D → ∃ X : HidaSetting D, ∃ hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I,
    X.MeasTie hb ∧ Formalism.L2.SG.WuDecay.WuDecay X ∧ Integrable X.ph (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧
    ∃ hK : X.LevelSubgroupCharacter, ∀ u, ∃ Tr : Transport X u (F u), LevelMatch X Tr hK
section Checks
variable {D : D7} {X : HidaSetting D} {u : D.what₂.Word} {F : Formalism.L2.Forms.Forms0 D u}
end Checks
end Formalism.L2.SG.ColDict


