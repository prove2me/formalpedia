-- Prove2me | Definitions.hex_e9.hex_48.Def_Formalism_LocalToGlobal_Columns_Target
-- name    : Formalism_LocalToGlobal_Columns_Target
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:07:23.257486+00:00
-- url     : https://prove2.me/theorems/e9481f98-ae92-59ca-a31e-97a6a95fbd8b
-- title:
--   Target
-- statement:
--   Definitions and structural lemmas for Target, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/Target.lean

import Definitions.hex_e5.hex_d2.Def_Formalism_LocalToGlobal_Columns_WordFin
import Definitions.hex_6f.hex_b6.Def_Formalism_LocalToGlobal_Columns_TiedBack
import Definitions.hex_8f.hex_29.Def_Formalism_LocalToGlobal_Columns_ColumnDeterminants_ColsTiedD
import Definitions.hex_3b.hex_d3.Def_Formalism_LocalToGlobal_Columns_ReferenceActionRationalLevels
import Definitions.hex_86.hex_c4.Def_Formalism_LocalToGlobal_Columns_RecLevel
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_44.hex_89.Def_Formalism_LocalToGlobal_GlobalTheory_WindowConstantGeSixteen
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_e3.hex_72.Thm_Formalism_L2_Col_HCCloud_ext
import Theorems.hex_e8.hex_b3.Thm_Formalism_L2_Col_T_eq
import Theorems.hex_ba.hex_b6.Thm_Formalism_L2_Col_Val_lat
import Theorems.hex_e8.hex_ba.Thm_Formalism_L2_Col_Val_norm
import Theorems.hex_00.hex_04.Thm_Formalism_L2_Col_XpV_norm
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_73.hex_24.Thm_Formalism_MainNotions_Gaps_LevGap_diagMap_apply
import Theorems.hex_c9.hex_52.Thm_Formalism_MainNotions_Gaps_LevGap_vecAt_same
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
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
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.diagMap_apply
attribute [local simp] Formalism.MainNotions.Gaps.LevGap.vecAt_same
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
open NumberField IsDedekindDomain Module
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
structure ColJoint (c : ColRec) (C : ColObj c.what₂.LL c.what₂.Word) where
  isoF : ∀ u, Formalism.L2.GlobalTheoryTheory.HLatOps.Iso ((c.fm u).lat 0) (C.Mf u)
  ram : ∀ u, ((c.fm u).ramSub).map (isoF u).e.toLinearMap = LinearMap.range (C.incl u)
  T_eq : ∀ u, (c.mem u).A.T = C.T u
  f_eq : C.f = c.R.f
  k_eq : C.k = c.R.k
  m_eq : C.m = c.R.m
  Dstar_eq : ∀ u, (c.mem u).A.Dstar = C.Dstar

  duStar_eq : ∀ u, ((c.mem u).A.duStar : ℝ) = C.dstar u
def ColObj.onRec (D : D7) {c : ColRec} (h : D.colRec = c) (C : ColObj c.what₂.LL c.what₂.Word) : ColObj D.what₂.LL D.what₂.Word := by
  subst h
  exact C
def ColJoint.onRec (D : D7) {c : ColRec} (h : D.colRec = c) {C : ColObj c.what₂.LL c.what₂.Word} (J : ColJoint c C) :
    ColJoint D.colRec (ColObj.onRec D h C) := by
  subst h
  exact J
structure ColObj.InclOk {K : Type} [Field K] [NumberField K] [StarRing K] {I : Type} (C : ColObj K I) : Prop where
  inj : ∀ u, Function.Injective (C.incl u)
  norm : ∀ u v (x : (C.M u).V),
    Formalism.HermitianLatticesTheory.normAt (C.M u).b (C.M u).X v x = Formalism.HermitianLatticesTheory.normAt (C.Mf u).b (C.Mf u).X v (C.incl u x)
  L : ∀ u, (C.M u).L = (C.Mf u).L.comap ((C.incl u).restrictScalars (𝓞 K))
def NuTie (D : D7) (C : ColObj D.what₂.LL D.what₂.Word) (J : ColJoint D.colRec C) : Prop :=
  ∀ u, (D.div.Nu u).L.map ((((J.isoF u).e.toLinearMap).comp (D.nuIn u)).restrictScalars (𝓞 D.what₂.LL)) =
    (C.Npr u).map ((C.incl u).restrictScalars (𝓞 D.what₂.LL))
def DstarTie (d : ColDat) (A : ColArg (Pr := d.Pr) d.W d.Ch) : Prop := d.num.Dstar = (colObj d.W d.Ch d.hX A).Dstar
set_option maxHeartbeats 1000000 in

def concObj (d : ColDat) (a : ColArgs d) (A : ColArg (Pr := d.Pr) d.W d.Ch) : ColObj (d.colRec a).what₂.LL (d.colRec a).what₂.Word :=
  colObj d.W d.Ch d.hX A
def RecJointOf : Prop :=
  ∀ (D : D7) (C : ColObj D.what₂.LL D.what₂.Word) (J : ColJoint D.colRec C), C.InclOk → NuTie D C J → Nonempty (C.RecJoint D)
def ColJointExists : Prop :=
  ∀ (d : ColDat) (a : ColArgs d) (A : ColArg (Pr := d.Pr) d.W d.Ch), DstarTie d A → 2 * d.X.f * d.R.k < d.Pr.g 0 - 1 →
    d.lev 0 = colLev d.Ch 0 →
    Nonempty (ColJoint (d.colRec a) (concObj d a A))
section Ker
open Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {S : Set ℕ} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E))
theorem twistPrimes_trivialTuple_empty_target : QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K) = ∅ := by
  have h : Qprime (1 : Chr X.F X.E X.K) = ∅ := by
    ext v
    simp [Qprime]
  show QE sel (1 : Chr X.F X.E X.K) = ∅
  unfold QE
  rw [dif_pos (by rw [h]; exact Set.finite_empty)]
  simp [h]
theorem target_not_mem_qe (P : HeightOneSpectrum (𝓞 X.E)) :
    P ∉ QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K) := by
  rw [twistPrimes_trivialTuple_empty_target]
  exact Finset.notMem_empty P
def targetLift {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (p : DecoSet X.E n ST SG) :
    DecoF X.E n ST SG (QE sel ((mu0 X.F X.E X.K S : Tup X.F X.E X.K S) : Chr X.F X.E X.K)) :=
  ⟨(p, fun _ => 1), fun P _ => (target_not_mem_qe sel P.1 P.2).elim⟩
def targetCastN {n n' : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (h : n = n') (p : DecoSet X.E n ST SG) :
    DecoSet X.E n' ST SG := h ▸ p
end Ker
section KerRef
open Formalism.L2.Ker Formalism.MainNotions
variable {d : ColDat} (a : ColArgs d) {S : Set ℕ} (sel : HeightOneSpectrum (𝓞 d.X.F) → HeightOneSpectrum (𝓞 d.X.E))
structure KerAmbTied (D : D7) (X : Fields) (σ₀ : X.K →+* ℂ) where
  cc : Ideal (𝓞 D.host.K)
  cc_rec : cc = D.host.ccK
  cc_ok : TaylorLogMetric.IsCurveIdeal D cc
  δ : ℂ
  δ_ok : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ
  B : Base D cc δ
  B_std : B.StdOK
  χ : TaylorLogMetric.IdE D → ℂ
  χ_ok : TaylorLogMetric.IsChi D χ
  idl : D.Dt ⧸ D.UO → TaylorLogMetric.IdE D
  idl_ok : TaylorLogMetric.RelDetPinned D idl
  χ_rec : χ = TaylorLogMetric.chiRec D idl
  cD : D.what₂.Tau → ℂ
  cD_ok : IsDgen D cD
  seam : Seam D X
  seam_ok : seam.Ok
  seam_σ : seam.σ₀ = σ₀
def KerAmbTied.amb {D : D7} {X : Fields} {σ₀ : X.K →+* ℂ} (K : KerAmbTied D X σ₀) : Amb X := ambOf K.seam K.B K.χ K.cD
end KerRef
section Target
open Formalism.L2.GlobalTheoryTheory.ColOpen Formalism.L2.Ker
set_option maxHeartbeats 400000 in

def ColumnsAgreeAt (d : ColDat) (a : ColArgs d) (A : ColArg (Pr := d.Pr) d.W d.Ch) (D : D7) (h : D.colRec = d.colRec a) : Prop :=
  V1.ColHyp d → Nonempty (Formalism.L2.Forms.ColsTied D) ∧
    (Dat.Ok { R := d.R, X := d.X, sig0 := d.σ₀, Pr := d.Pr, Ch := d.Ch, W := d.W, a := A.num.sc.a } →
    Formalism.HermitianLatticesTheory.IsCMUnram d.X.E → MassRatioStd → d.X.f ≤ d.R.k →
    ∀ {Δ : ℝ} {c : d.X.Tau → ℝ} {code : d.Pr.Word → ℕ → ℕ}, Grid (Pr := d.Pr) d.W Δ A.num.Sc c code →
    Ends (Pr := d.Pr) d.W A.num.sc.a A.num.sc.b' A.num.Sc →
    Nodes (Pr := d.Pr) d.W A.num.sc.x A.num.sc.L A.num.eta A.num.Sc → Nums5 d.X d.Pr d.R A.num → NumsZ d.X d.R A.num (logAvC d.X A.num) →
    (∀ u, InWindow d.W d.Ch A.dsig d.num.GamP u) →
    (∀ u, MaxSlopeSummandWithConstant d.W d.Ch u A.num.C0) → ColArgOk d.W d.Ch A →
    ∃ I : ColIface (d.colRec a).what₂.LL (d.colRec a).what₂.Word, I.toColObj = concObj d a A ∧
      ∀ (J : ColJoint D.colRec (ColObj.onRec D h (concObj d a A))), NuTie D (ColObj.onRec D h (concObj d a A)) J →
        Nonempty ((ColObj.onRec D h I.toColObj).RecJoint D) ∧
        ∀ u, ((D.mem u).A.duStar : ℝ) = (ColObj.onRec D h I.toColObj).dstar u ∧
          (D.mem u).A.Xu = (ColObj.onRec D h I.toColObj).Xu u)
def ColumnsAgreeConcrete : Prop :=
  ∀ (d : ColDat) (a : ColArgs d) (A : ColArg (Pr := d.Pr) d.W d.Ch) (D : D7) (h : D.colRec = d.colRec a), ColumnsAgreeAt d a A D h
end Target
end Formalism.L2.Col


