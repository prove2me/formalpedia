-- Prove2me | Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:19:14.668377+00:00
-- url     : https://prove2.me/theorems/ba5d27ad-6786-5f9c-95f9-39d1de4bb672
-- title:
--   Regroup Pf
-- statement:
--   Definitions and structural lemmas for Regroup Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/RegroupPf.lean

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
namespace Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
section Defs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
def aC (ρ : cs.Cl) : X.B.I.Gf := (cs.h ρ : X.B.I.Gf) * X.xu u
def TermOn (t : GTerm X u u' F0 F0' what₂ rows') (ρ : cs.Cl) (ρ' : cs'.Cl) : Prop :=
  cs.lamOf ρ = t.lam ∧ cs'.lamOf ρ' = t.lam' ∧
    kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) t.pt ∈ X.K2
def Fterm (hK : X.LevelSubgroupCharacter) (T : Cu X u hK) (T' : Cu X u' hK) (t : GTerm X u u' F0 F0' what₂ rows') (ρ : cs.Cl)
    (x : X.B.I.Ginf) : ℂ :=
  conj (Ph X u hK T (x, aC cs ρ)) * Ph X u' hK T' (t.pt⁻¹ * (x, aC cs ρ))
def GamCol (ρ : cs.Cl) (ρ' : cs'.Cl) : Set X.B.I.GA :=
  {γ | γ ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I ∧ kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) γ ∈ X.K2}
def colRel (ρ : cs.Cl) (ρ' : cs'.Cl) : Setoid (GamCol cs cs' ρ ρ') where
  r a b := (a : X.B.I.GA)⁻¹ * b ∈ Srat X u'
  iseqv := ⟨fun a => by simp,
    fun {a b} h => by
      have := Subgroup.inv_mem _ h
      simpa [mul_inv_rev] using this,
    fun {a b c} h1 h2 => by
      have := Subgroup.mul_mem _ h1 h2
      simpa [mul_assoc] using this⟩
abbrev ColCl (ρ : cs.Cl) (ρ' : cs'.Cl) : Type := Quotient (colRel cs cs' ρ ρ')
def ColCl.pt {ρ : cs.Cl} {ρ' : cs'.Cl} (c : ColCl cs cs' ρ ρ') : X.B.I.GA :=
  ((Quotient.out c : GamCol cs cs' ρ ρ') : X.B.I.GA)
def SupportReindex (hK : X.LevelSubgroupCharacter) (Dt' : Set X.B.I.GA) : Prop :=
  ∀ (T' : Cu X u' hK) (ρ : cs.Cl) (y : X.B.I.Ginf),
    (∑' δ : Dt', Ph X u' hK T' ((δ : X.B.I.GA) * (y, aC cs ρ))) =
        ∑ ρ', ∑' c : ColCl cs cs' ρ ρ', Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, aC cs ρ)) ∧
      (∑' δ : Dt', ‖Ph X u' hK T' ((δ : X.B.I.GA) * (y, aC cs ρ))‖ₑ) =
        ∑ ρ', ∑' c : ColCl cs cs' ρ ρ', ‖Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, aC cs ρ))‖ₑ
variable (F0) in

def SlabAbs (hK : X.LevelSubgroupCharacter) (Dt' : Set X.B.I.GA) : Prop :=
  ∀ (Ωs : cs.Cl → Set X.B.I.Ginf), (∀ ρ, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOcol F0 cs ρ) (Ωs ρ)) →
  ∀ (T : Cu X u hK) (T' : Cu X u' hK) (ρ : cs.Cl),
    ∫⁻ y in Ωs ρ, ‖Ph X u hK T (y, aC cs ρ)‖ₑ * ∑' δ : Dt', ‖Ph X u' hK T' ((δ : X.B.I.GA) * (y, aC cs ρ))‖ₑ
      ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤
variable (F0 F0') in

def OrbitUnfold (hK : X.LevelSubgroupCharacter) : Prop :=
  ∀ (Ωs : cs.Cl → Set X.B.I.Ginf), (∀ ρ, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (NOcol F0 cs ρ) (Ωs ρ)) →
  ∀ (T : Cu X u hK) (T' : Cu X u' hK) (ρ : cs.Cl) (ρ' : cs'.Cl),
    ∫⁻ y in Ωs ρ, ‖Ph X u hK T (y, aC cs ρ)‖ₑ *
        ∑' c : ColCl cs cs' ρ ρ', ‖Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, aC cs ρ))‖ₑ
      ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ →
    IntegrableOn (fun y => conj (Ph X u hK T (y, aC cs ρ)) *
        ∑' c : ColCl cs cs' ρ ρ', Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, aC cs ρ)))
      (Ωs ρ) (Formalism.L2.SG.ProjRows.muInf X.B.I) ∧
    ∫ y in Ωs ρ, conj (Ph X u hK T (y, aC cs ρ)) *
        ∑' c : ColCl cs cs' ρ ρ', Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, aC cs ρ))
      ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
      ∑' t : GTerm X u u' F0 F0' what₂ rows',
        if TermOn cs cs' t ρ ρ' then ∫ x in FundOf t, Fterm cs hK T T' t ρ x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I)
        else 0
variable (F0 F0') in

def TermVal (hK : X.LevelSubgroupCharacter) : Prop :=
  ∀ (T : Cu X u hK) (T' : Cu X u' hK) (t : GTerm X u u' F0 F0' what₂ rows') (ρ : cs.Cl) (ρ' : cs'.Cl),
    TermOn cs cs' t ρ ρ' →
    ((scl FdN FdN' (X := X) (u := u) (u' := u') * X.volK2 : ℝ) : ℂ) *
        ∫ x in FundOf t, Fterm cs hK T T' t ρ x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
      inner ℂ (blk cs cs' FdN FdN' t ρ ρ' (sharp hK cs' T' ρ')) (sharp hK cs T ρ)
end Defs
section TermValPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Matrix
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
end TermValPf
section Reindex
variable {G : Type*} [Group G] {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
end Reindex
section SupportPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
def ColUniq : Prop :=
  ∀ (ρ : cs.Cl) (ρ₁ ρ₂ : cs'.Cl) (γ₁ γ₂ : X.B.I.GA), γ₁ ∈ GamCol cs cs' ρ ρ₁ → γ₂ ∈ GamCol cs cs' ρ ρ₂ →
    γ₁⁻¹ * γ₂ ∈ Srat X u' → ρ₁ = ρ₂
def ColCover : Prop :=
  ∀ (ρ : cs.Cl) (δ : X.B.I.GA), δ ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I →
    (∃ n h k, IsDec X u' (δ.2 * aC cs ρ) n h k) → ∃ (ρ' : cs'.Cl) (γ : X.B.I.GA), γ ∈ GamCol cs cs' ρ ρ' ∧ δ * γ ∈ Srat X u'
end SupportPf
section OrbitPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
variable (F0 F0') in

def OrbitAlg : Prop :=
  ∀ (ρ : cs.Cl) (ρ' : cs'.Cl), ∃ (N : Subgroup X.B.I.Ginf) (lift : N → X.B.I.GA),
    (N : Set X.B.I.Ginf) = NOcol F0 cs ρ ∧ Countable N ∧ Countable (ColCl cs cs' ρ ρ') ∧
    (∀ n, (lift n).1 = n) ∧ lift 1 = 1 ∧ (∀ n m, lift (n * m) = lift n * lift m) ∧
    (∀ n, lift n ∈ Srat X u) ∧ (∀ n, (aC cs ρ)⁻¹ * (lift n).2 * aC cs ρ ∈ X.K2) ∧
    (∀ c : ColCl cs cs' ρ ρ', ∃ t : GTerm X u u' F0 F0' what₂ rows', TermOn cs cs' t ρ ρ' ∧
      ∃ n : N, (lift n * t.pt)⁻¹ * ColCl.pt cs cs' c ∈ Srat X u') ∧
    (∀ (t t' : GTerm X u u' F0 F0' what₂ rows') (n : N), TermOn cs cs' t ρ ρ' → TermOn cs cs' t' ρ ρ' →
      (lift n * t.pt)⁻¹ * t'.pt ∈ Srat X u' → t = t') ∧
    (∀ t : GTerm X u u' F0 F0' what₂ rows', TermOn cs cs' t ρ ρ' →
      ROinf t = {y | ∃ n : N, (n : X.B.I.Ginf) = y ∧ (lift n * t.pt)⁻¹ * t.pt ∈ Srat X u'})
end OrbitPf
section Asm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (TR : TypedRed X) (cs : ColSys X u what₂) (cs' : ColSys X u' rows') (FdN FdN' : Set X.B.I.Ginf)
end Asm
section Closed
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
def Hyps {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word) : Prop :=
  X.LevelSubgroupNormalized ∧
    Formalism.L2.SG.WuDecay.FoldOK X u Y.hK ∧ Formalism.L2.SG.WuDecay.FoldOK X u' Y.hK ∧
    InHH X u Y.hK ∧ InHH X u' Y.hK ∧
    FundExists X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') ∧
    OOIntAll X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') ∧
    OOFundIndep X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') ∧
    AmpWellDef (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') ∧
    AbsConvT (X.Fu u) (X.Fu u') Y.TR (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u')
def SupportReindexC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → SupportReindex (Y.cs u) (Y.cs u') Y.hK (Y.Dt u')
def SlabAbsC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → SlabAbs (X.Fu u) (Y.cs u) Y.hK (Y.Dt u') (u' := u')
def OrbitUnfoldC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → OrbitUnfold (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') Y.hK
def TermValC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → TermVal (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u') (Y.FN u) (Y.FN u') Y.hK
def PhWellDefC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u : D.what₂.Word), X.LevelSubgroupNormalized → PhWellDef X u Y.hK
def ColUniqC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → ColUniq (Y.cs u) (Y.cs u')
def ColCoverC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → ColCover (Y.cs u) (Y.cs u')
def OrbitAlgC : Prop :=
  ∀ (D : D7) (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (Y : Full X) (u u' : D.what₂.Word),
    Hyps X Y u u' → OrbitAlg (X.Fu u) (X.Fu u') (Y.cs u) (Y.cs u')
end Closed
end Formalism.L2.SG.Pf.RegroupPf


