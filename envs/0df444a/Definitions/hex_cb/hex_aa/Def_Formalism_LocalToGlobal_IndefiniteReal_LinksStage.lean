-- Prove2me | Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
-- name    : Formalism_LocalToGlobal_IndefiniteReal_LinksStage
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:27:30.6671+00:00
-- url     : https://prove2.me/theorems/cbaa10a5-fd5e-5eb1-b43b-3c42b8bd08f7
-- title:
--   Links Stage
-- statement:
--   Definitions and structural lemmas for Links Stage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksStage.lean

import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_f1.hex_04.Def_Formalism_LocalToGlobal_IndefiniteReal_WeilFull
import Definitions.hex_4d.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_TwoSplitIdem
import Definitions.hex_65.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_StepVecThetaLem
import Definitions.hex_a7.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_BaseSt
import Definitions.hex_38.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_PeterssonHilbertSpace
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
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
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Stages
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace RealDat
variable (R : RealDat D A Ks) (F : Face D A)
structure Pre0 : Prop where
  lev : R.toLevCh.Is A.μ0
  red_R : R.grp_red_R
  red_L : R.grp_red_L
  levels : R.grp_levels F
  record : R.grp_record
  fam : R.IsFam
  inf : R.models_inf
  vpos : models_vpos (D := D)
  cX : R.models_cX
  cV : R.models_cV
  prX : R.models_prX
  order : R.models_order
  std : IsStdChar D R.ψ (-1)
def Pre1 : Prop := R.Pre0 F ∧ R.IsModels
end RealDat
end Stages
section Generic
open Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Am : DefAmb Bs} {fc : DefSub Am → DefFace Bs}
def reScal (X : CxData Am) (κ : InfinitePlace K → ℝ) (lam : type_of% X.lam) : CxData Am := { X with κ := κ, lam := lam }
def NonzeroIndexPlaceOfSide (cr : Crd Am fc) (X : CxData Am) (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ w', (w' = w ∨ w' = conjPl w) ∧ ∃ i : Bs.J,
    idx w' (X.M false i) (matLat (X.liftMat cr false i Bs.μ0) ((lv (fc X.zs) false).Tl i Bs.μ0)) ≠ 0 ∨
    idx (conjPl w') (X.M false i) (matLat (X.liftMat cr false i Bs.μ0) ((lv (fc X.zs) false).Tl i Bs.μ0)) ≠ 0 ∨
    jw ((lv (fc X.zs) false).HT i Bs.μ0) w' ((lv (fc X.zs) false).Tl i Bs.μ0) ≠ 0 ∨
    (fc X.zs).Z.F0 w' i ≠ 0 ∨ (fc X.zs).Z.F0 (conjPl w') i ≠ 0
def PartX (cr : Crd Am fc) (X : CxData Am) (b : Bool) (i : Bs.J) (p : Bs.Ix) (v : InfinitePlace K) : Prop :=
  ∃ x, X.tC cr b i Bs.μ0 (cpt Bs.v0.embedding x) ∈ X.Wp i p ∧
    Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) ((lv (fc X.zs) b).XT i Bs.μ0) v x x ≠ 0
def SimX (cr : Crd Am fc) (X : CxData Am) (b : Bool) (i : Bs.J) (p : Bs.Ix) (v : InfinitePlace K) (l : ℝ) : Prop :=
  ∀ x, X.tC cr b i Bs.μ0 (cpt Bs.v0.embedding x) ∈ X.Wp i p → ∀ y,
    inner ℂ (X.wC b i v (cpt v.embedding ((X.liftMat cr b i Bs.μ0).mulVec x)))
        (X.wC b i v (cpt v.embedding ((X.liftMat cr b i Bs.μ0).mulVec y))) =
      ((l : ℝ) : ℂ) * Formalism.HermitianLatticesTheory.majAt (Pi.basisFun K _) ((lv (fc X.zs) b).XT i Bs.μ0) v x y
end Generic
section Stages2
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (D) in

def CartanOK : Prop :=
  (∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S), V.SigOK → ∀ τ, IsCartanInv (gramAt D V τ) (cart M τ)) ∧
    ∀ V : HSp D, V.SigOK → V.IsPosDef → ∀ τ, IsCartanInv (gramAt D V τ) 1
variable (D) in

def SelfDualOK : Prop :=
  ∀ (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)) (N : ℕ),
    IsBaseFrame V β Λ N → IsSelfDualC V Λ
namespace RealDat
variable (R : RealDat D A Ks) (F : Face D A)
def SplitAt : Prop :=
  ∀ t, (∀ k, k + 1 < D.R.m → IsHeckeChar D (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1 ∧
      IsHeckeChar D (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2 ∧
      ResEta D (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1 (Yc D k).rank ∧
      ResEta D (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2 (Yc D (k + 1)).rank) ∧
    (IsHeckeChar D (Lift.chrStep (R.toLevCh.mu t) R.eta D.R.m).1 ∧ IsHeckeChar D (Lift.chrStep (R.toLevCh.mu t) R.eta D.R.m).2 ∧
      ResEta D (Lift.chrStep (R.toLevCh.mu t) R.eta D.R.m).1 (Yc D (D.R.m - 1)).rank ∧
      ResEta D (Lift.chrStep (R.toLevCh.mu t) R.eta D.R.m).2 D.sp.X'.rank) ∧
    ∀ i : Fin D.R.m, IsHeckeChar D (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).1 ∧
      IsHeckeChar D (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 ∧
      ResEta D (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).1 (Vc D i).rank ∧
      ResEta D (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 (Wc D i).rank
open Classical in

def IdemAt : Prop := ∀ t, Disjoint R.Pg (R.Q t) ∧ ∃ e : AE D, IsIdemSum e (R.Pg ∪ R.Q t)
def FullY : Prop :=
  (∀ t k, k + 1 < D.R.m → IsWeilFull R.ψ (Yc D k) (Yc D (k + 1)) (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).1
      (Lift.chrStep (R.toLevCh.mu t) R.eta (k + 1)).2 (R.ωY t k)) ∧
    ∀ t, IsWeilFull R.ψ (Yc D (D.R.m - 1)) D.sp.X' (Lift.chrStep (R.toLevCh.mu t) R.eta D.R.m).1
      (Lift.chrStep (R.toLevCh.mu t) R.eta D.R.m).2 (R.ωX t)
def FullP : Prop :=
  ∀ i t, IsWeilFull R.ψ (Vc D i) (Wc D i) (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).1
    (Lift.chrTh (R.toLevCh.mu t) R.eta ((i : ℕ) + 1)).2 (R.ωP i t)
def KerY : Prop := R.FullY ∧ R.chain_vY ∧ R.chain_vX ∧ R.chain_ptY ∧ R.chain_ptX
def KerP : Prop := R.FullP ∧ R.thP_vP ∧ R.thP_pt_theta
end RealDat
variable (D A Ks)
def SeedFacts (F : Face D A) : Prop := ∀ R : RealDat D A Ks, R.Pre0 F → R.SplitAt ∧ R.IdemAt
def VecTheta : Prop :=
  (∀ ψ θ S T sS sT ΛS ΛT βS βT LS χ Q ξ f₀ f, IsStepVecOf (D := D) ψ θ S T sS sT ΛS ΛT βS βT LS χ Q ξ f₀ f → IsThetaFunO ψ S T f) ∧
    ∀ ψ θ S T sS sT ΛS ΛT βS βT Pg Q ξ f₀ f, IsThPVecOf (D := D) ψ θ S T sS sT ΛS ΛT βS βT Pg Q ξ f₀ f → IsThetaFunO ψ S T f
def ItExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre1 F → R.KerY →
    (∀ k, k + 1 < D.R.m → ∃ It, ∀ t, IsItW R.θ (R.MY k) (R.MY (k + 1)) (R.ωY t k) (R.ptY t k) It) ∧
      ∃ It, ∀ t, IsItW R.θ (R.MY (D.R.m - 1)) R.MX (R.ωX t) (R.ptX t) It
def IoChainExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre1 F → R.KerY → R.chain_ItY → R.chain_ItX → ∀ t,
    (∀ k, k + 1 < D.R.m → Lift.IoExists (R.νY t (k + 1)) (R.fdY t (k + 1)) (thetaKO (R.ωY t k)) (R.ptY t k) (R.ItY k)
      (R.CC t (k + 1)) (R.CC t k)) ∧
    Lift.IoExists (R.νX t) (R.fdX t) (thetaKO (R.ωX t)) (R.ptX t) R.ItX
      (LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e)) (R.CC t (D.R.m - 1))
def GoodLands (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre1 F →
    (∀ t, ∀ u ∈ R.CC t 0, postOn (R.MY 0) R.e0 (PiTensorProduct.lift.symm u) ∈ R.EEat R.triv) ∧
      ∀ i, ∀ u ∈ R.Wall i (sg0 D A), postOn _ (R.eWf i (sg0 D A)) u ∈ R.Wall i (sg0 D A)
def IoWExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre1 F → R.KerP → ∀ i, ∃ io, ∀ t,
    IsIoW R.θ (R.MW i (sg0 D A)) (R.cV i) (R.ωP i t) (R.ptP i t) (RealDat.Delta i) io
def ThetaPExists (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre1 F → R.KerP → R.thP_ioP → ∀ i t, ∃ th : (R.HV i t).H →ₗ[ℂ] MMap (R.MW i (sg0 D A)),
    (∀ x, th x ∈ R.Wall i (sg0 D A)) ∧
      ∃ thP, Lift.IsThetaP (R.νV i t) (R.fdV i t) (fun g h f => thetaKO (R.ωP i t) h g f) (R.ptP i t) (R.ioP i)
          (LinearMap.range (R.extV i t)) thP ∧
        ∀ x (v : ∀ ρ, lowT (R.MW i (sg0 D A)) ρ),
          th x (fun ρ => v ρ) = thP ((R.extV i t).rangeRestrict x) (PiTensorProduct.tprod ℂ v)
variable {D A Ks}
namespace RealDat
variable (R : RealDat D A Ks) {F : Face D A}
def upd3 (ωY : type_of% R.ωY) (ωX : type_of% R.ωX) (vac : type_of% R.vac) (vacX : type_of% R.vacX) (vY : type_of% R.vY) (vX : type_of% R.vX) (ItY : type_of% R.ItY) (ItX : type_of% R.ItX) (ioY : type_of% R.ioY) (ioX : type_of% R.ioX) (Th : type_of% R.Th)
    : RealDat D A Ks :=
  { R with ωY := ωY, ωX := ωX, vac := vac, vacX := vacX, vY := vY, vX := vX, ItY := ItY, ItX := ItX, ioY := ioY, ioX := ioX, Th := Th }
def upd4 (ωP : type_of% R.ωP) (vacP : type_of% R.vacP) (vP : type_of% R.vP) (ioP : type_of% R.ioP) (thF : type_of% R.thF) (thG : type_of% R.thG)
    : RealDat D A Ks :=
  { R with ωP := ωP, vacP := vacP, vP := vP, ioP := ioP, thF := thF, thG := thG }
def upd5 (nW : Fin D.R.m → ℕ)
    (FW : ∀ i, Arith.FormsL D.what₂.LL Ks (Fin (nW i) → D.what₂.LL) (fun σ => (R.HW i σ).H) G) (mu : type_of% R.mu) (twPl : type_of% R.twPl) (err0 : type_of% R.err0)
    : RealDat D A Ks := { R with nW := nW, FW := FW, mu := mu, twPl := twPl, err0 := err0 }
def upd6 (kap : type_of% R.kap) (lam : type_of% R.lam) : RealDat D A Ks := { R with kap := kap, lam := lam }
end RealDat
end Stages2
section StagesU
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def RealDat.upd1 (R : RealDat D A Ks) (HX : type_of% R.HX) (HV : type_of% R.HV) (HE : type_of% R.HE) (HW : type_of% R.HW)
    (gE : Representation ℂ G HE.H) (gW : ∀ i σ, Representation ℂ G (HW i σ).H)
    (jX : ∀ t, A.fam.amb.FR t →ₛₗ[D.what₂.embLL] (HX t).H) (jV : ∀ i t, A.fam.amb.FL i t →ₛₗ[D.what₂.embLL] (HV i t).H)
    (νY : type_of% R.νY) (fdY : type_of% R.fdY) (ν0 : type_of% R.ν0) (fd0 : type_of% R.fd0) (νX : type_of% R.νX) (fdX : type_of% R.fdX)
    (νV : type_of% R.νV) (fdV : type_of% R.fdV) (νW : type_of% R.νW) (fdW : type_of% R.fdW) (BV : type_of% R.BV) : RealDat D A Ks :=
  { R with
    HX := HX, HV := HV, HE := HE, HW := HW, gE := gE, gW := gW, jX := jX, jV := jV,
    νY := νY, fdY := fdY, ν0 := ν0, fd0 := fd0, νX := νX, fdX := fdX, νV := νV, fdV := fdV, νW := νW, fdW := fdW,
    BV := BV, ioX := fun _ => 0, Th := fun _ => 0, thF := fun _ _ => 0, thG := fun _ _ => 0, nW := fun _ => 0,
    FW := fun _ =>
      { WK := ⊥, Pt := fun _ => Empty, nrm := fun _ _ _ => 0, nrm_nonneg := fun _ _ _ => le_rfl,
        nrm_zero := fun _ _ => rfl, nrm_add := fun _ _ _ _ => by simp, nrm_smul := fun _ _ _ _ => by simp,
        towKs := inferInstance, ρ := 1, chi := 1, j := fun _ => 0 } }
end StagesU
section Hyps
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv
variable (D)
def SpOK : Prop := (Yc D (D.R.m - 1)).IsDefinite ∧ D.sp.X'.IsDefinite
def LevOK : Prop :=
  ∀ (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank),
    IsLevelA V (lev D.sp.cm V.gram β L) ∧
    ∃ U : Subgroup (GA D V), IsOpen (U : Set (GA D V)) ∧ ∀ k ∈ U, k ∈ GfC V → k ∈ levG V β L ∧ levChi V β L k = 1
def HCAll : Prop :=
  ∀ (V : HSp D), V.SigOK → ∀ (S : D.what₂.Tau → SPar) (θ : InfFam D) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ),
    HCFinite θ M J χ
def SchurAll : Prop :=
  ∀ (V : HSp D), V.SigOK → ∀ (S : D.what₂.Tau → SPar) (θ : InfFam D) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ)
    (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), SchurMult θ M J χ μ 𝓕
def PetAll : Prop :=
  ∀ (V : HSp D) (μ : Measure (GA D V)) (𝓕 : Set (GA D V)), μ.IsHaarMeasure → IsFundamentalDomain (GQ V) 𝓕 μ →
    PetPos V μ 𝓕
def SmAll : Prop := ∀ (V : HSp D) (S : D.what₂.Tau → SPar) (M : DSModel V S), SmNonzero M
def DimOK : Prop := ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ) (ρ : D.what₂.Tau), 0 < dimK _ _ (kapAt (Wc D i) σ ρ)
def ActRep : Prop :=
  ∀ (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) (S : D.what₂.Tau → SPar) (θ : InfFam D)
    (M : DSModel V S), LiftsExist V β L → L.P = LevelP.triv L.Pg L.r ℂ →
    (∀ g, ∀ T ∈ Mult θ M (levS V β L) (levChi V β L), postOn M (actL V β L g) T ∈ Mult θ M (levS V β L) (levChi V β L)) ∧
    (∀ T ∈ Mult θ M (levS V β L) (levChi V β L), postOn M (actL V β L 1) T = T) ∧
    (∀ g h, ∀ T ∈ Mult θ M (levS V β L) (levChi V β L),
      postOn M (actL V β L (g * h)) T = postOn M (actL V β L g) (postOn M (actL V β L h) T)) ∧
    ∀ (G : Type) [Group G] [Fintype G] (eG : G ≃* G0 L.Pg L.r) (c : G → ℂ), (∀ a b, c (a * b * a⁻¹) = c b) →
      ∀ g, ∀ T ∈ Mult θ M (levS V β L) (levChi V β L),
        postOn M (gaL V β L eG c) (postOn M (actL V β L g) T) = postOn M (actL V β L g) (postOn M (gaL V β L eG c) T)
end Hyps
section Inp
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (D A Ks) in

def LiftsAt (F : Face D A) : Prop :=
  ∀ R : RealDat D A Ks, R.Pre0 F →
    LiftsExist (Yc D 0) (R.βY 0) (R.dat0 R.triv) ∧ ∀ i, LiftsExist (Wc D i) (R.βW i) (R.datWp i R.triv)
variable (D) in

structure Inputs : Prop where
  weil : WeilExistsFull D
  vac : VacExistsO D
  stepVec : StepVecExists D
  thPVec : ThPVecExists D
  ptStable : PtStable D
  cartan : CartanOK D
  selfDual : SelfDualOK D
  vecTheta : Formalism.IndefR.Fin.VecThetaSD D
  measFD : MeasFDExists D
  measDef : MeasLevDefExists D
  fund : FundDomExists D
  sp : SpOK D
  lev : LevOK D
  hc : HCAll D
  schur : SchurAll D
  pet : PetAll D
  sm : SmAll D
  dim : DimOK D
  act : ActRep D
end Inp
end Formalism.IndefR.Links
end


