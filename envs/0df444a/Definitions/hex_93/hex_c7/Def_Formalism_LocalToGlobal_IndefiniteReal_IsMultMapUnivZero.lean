-- Prove2me | Definitions.hex_93.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
-- name    : Formalism_LocalToGlobal_IndefiniteReal_IsMultMapUnivZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T11:44:12.139499+00:00
-- url     : https://prove2.me/theorems/93c727fe-9da0-5f6b-9dc2-d164b69daeb6
-- title:
--   Is Mult Map Univ Zero
-- statement:
--   Definitions and structural lemmas for Is Mult Map Univ Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsMultMapUnivZero.lean

import Definitions.hex_91.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_RecTie
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_97.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_ConjSubConjSub
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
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
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
set_option genSizeOfSpec false
set_option genInjectivity false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open scoped TensorProduct InnerProductSpace
open IsDedekindDomain NumberField MeasureTheory
namespace Formalism.IndefR.RecTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
section Zero
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar} (θ : Datum.InfFam D) (M : Mult.DSModel V S)
end Zero
section FromLinks
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Datum
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : Formalism.L2.DIV.FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def TopMultH (R : RealDat D A Ks) : Prop :=
  ∀ t, LinearMap.range (R.cX.toMap R.prX ∘ₗ (R.HX t).e) =
    Mult.MultT R.θ R.MX (levS _ R.βX (R.datXt t)) (levChi _ R.βX (R.datXt t))
def datXP (R : RealDat D A Ks) (t : T) (P : Formalism.L2.DIV.LevelP R.Pg D.R.r ℂ) : Formalism.L2.DIV.LevDat D.host.E ℂ D.sp.X'.rank :=
  datY _ D.R.r D.R.t D.R.m r_le_X R.Pg (R.Q t) P R.chi (R.xiR t) Frm.B
open Classical in

def SsetF (R : RealDat D A Ks) (t : T) : Finset (HeightOneSpectrum (𝓞 D.host.F)) :=
  (R.Sb ∪ R.Q t).image (Formalism.L2.DIV.underPl D.host.F)
def toChainReal (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R) :
    ChainReal D where
  θ := R.θ
  ψ := R.ψ
  η := R.eta
  Ptw := Ptw D
  Y := Yc D
  SY j := Mult.parB (Ptw D) (min j D.R.m)
  MY := R.MY
  X := D.sp.X'
  MX := R.MX
  J _ μ j := if j < D.R.m then levS _ (R.βY j) (R.datYt (tupT μ) j R.triv) else Set.univ
  χ _ μ j := if j < D.R.m then levChi _ (R.βY j) (R.datYt (tupT μ) j R.triv) else 0
  JX _ μ := levS _ R.βX (R.datXt (tupT μ))
  χX _ μ := levChi _ R.βX (R.datXt (tupT μ))
  meas _ μ j := R.νY (tupT μ) j
  fd μ j := R.fdY (tupT μ) j
  measX _ μ := R.νX (tupT μ)
  fdX μ := R.fdX (tupT μ)
  measE b := ENNReal.ofReal (RealDat.nP F b)⁻¹ • R.ν0
  fdE := R.fd0
  chr μ := R.toLevCh.mu (tupT μ)
  Sinf k := PolF D (Yc D (k + 1)).rank (Yc D k).rank
  pt _ μ k := R.ptY (tupT μ) k
  It := R.ItY
  th μ k := thetaKO (R.ωY (tupT μ) k)
  ioC _ μ k := if h : k + 1 < D.R.m then
      (LinearEquiv.ofEq _ _ (by simp only [if_pos (show k < D.R.m by omega)])).toLinearMap ∘ₗ
        R.ioY (tupT μ) k ∘ₗ (LinearEquiv.ofEq _ _ (by simp only [if_pos h])).toLinearMap
    else 0
  SinfX := PolF D D.sp.X'.rank (Yc D (D.R.m - 1)).rank
  ptX _ μ := R.ptX (tupT μ)
  ItX := R.ItX
  thX μ := thetaKO (R.ωX (tupT μ))
  ioX _ μ := (LinearEquiv.ofEq _ _ (by simp only [if_pos (show D.R.m - 1 < D.R.m by omega)])).toLinearMap ∘ₗ
    R.ioX (tupT μ) ∘ₗ (LinearEquiv.ofEq _ _ (hTop (tupT μ)).symm).toLinearMap
  JE b := levS _ (R.βY 0) (R.dat0 (R.levR F b))
  χE b := levChi _ (R.βY 0) (R.dat0 (R.levR F b))
  eE _ := R.e0
  Sb := SsetF R (tupT D.what₂.mu0)
  volTop := 1
  JP b μ j := if j < D.R.m then levS _ (R.βY j) (R.datYt (tupT μ) j (R.levR F b)) else Set.univ
  χP b μ j := if j < D.R.m then levChi _ (R.βY j) (R.datYt (tupT μ) j (R.levR F b)) else 0
  JXP b μ := levS _ R.βX (datXP R (tupT μ) (R.levR F b))
  χXP b μ := levChi _ R.βX (datXP R (tupT μ) (R.levR F b))
  nrm b := (RealDat.nP F b)⁻¹
def levSubV (V : HSp D) (W : Type) [AddCommGroup W] [Module ℂ W] (J : Set (GA D V)) (χ : GA D V → ℂ) :
    Submodule ℂ (GA D V → W) where
  carrier := {F | ∀ k ∈ J, ∀ g, F (g * k) = χ k • F g}
  add_mem' {F F'} hF hF' k hk g := by simp only [Pi.add_apply, hF k hk g, hF' k hk g, smul_add]
  zero_mem' k _ g := by simp
  smul_mem' c F hF k hk g := by simp only [Pi.smul_apply, hF k hk g, smul_comm c (χ k)]
def datVP (R : RealDat D A Ks) (i : Fin D.R.m) (t : T) (P : Formalism.L2.DIV.LevelP R.Pg D.R.r ℂ) :
    Formalism.L2.DIV.LevDat D.host.E ℂ (Vc D i).rank :=
  datY _ D.R.r D.R.t 1 (r_le_V i) R.Pg (R.Q t) P (fun _ => R.chi ((i : ℕ) + 1)) (R.xiR t) Frm.A
def ipVia {H N : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [AddCommGroup N] [Module ℂ N] (e : H →ₗ[ℂ] N)
    (x y : N) : ℂ := by
  classical
  exact if h : x ∈ LinearMap.range e ∧ y ∈ LinearMap.range e then ⟪h.1.choose, h.2.choose⟫_ℂ else 0
def toLiftReal (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R)
    (hinj : ∀ i t, Function.Injective (R.extV i t)) :
    LiftReal D (toChainReal R F tupT hm hTop) where
  V := Vc D
  W := Wc D
  κ i := kapAt (Wc D i) (sg0 D A)
  SW i := parAt (Wc D i) (sg0 D A)
  MW i := R.MW i (sg0 D A)
  JW i := levS _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A)))
  χW i := levChi _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A)))
  eW i := R.eWf i (sg0 D A)
  JA i := levS _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A)))
  χA i := levChi _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A)))
  measW i := ENNReal.ofReal (RealDat.nP F false)⁻¹ • R.νW i
  fdW i := R.fdW i
  SbW := SsetF R (tupT D.what₂.mu0)
  TauV i := (R.cV i).W
  Amt μ i := LinearMap.range (R.extV i (tupT μ)) ⊓
    levSubV (Vc D i) (R.cV i).W (levS _ (R.βV i) (datVP R i (tupT μ) (R.levR F false)))
      (levChi _ (R.βV i) (datVP R i (tupT μ) (R.levR F false)))
  ipA μ i := fun x y => (((RealDat.nP F false)⁻¹ : ℝ) : ℂ) * ipVia (R.extV i (tupT μ)) x y
  measV μ i := R.νV i (tupT μ)
  fdV μ i := R.fdV i (tupT μ)
  TK i := LowT (R.MW i (sg0 D A))
  embK i := PiTensorProduct.map fun τ => (lowT (R.MW i (sg0 D A)) τ).subtype
  Sinf' i := PolF D (Wc D i).rank (Vc D i).rank
  ioK i := R.ioP i
  ptW μ i := R.ptP i (tupT μ)
  thW μ i := fun g h f => thetaKO (R.ωP i (tupT μ)) h g f
  thC μ i := LinearMap.lcomp ℂ (GA D (Wc D i) → ℂ) (PiTensorProduct.map fun τ => (lowT (R.MW i (sg0 D A)) τ).subtype) ∘ₗ
    (PiTensorProduct.lift : Mult.MMap (R.MW i (sg0 D A)) ≃ₗ[ℂ] _).toLinearMap ∘ₗ R.thF i (tupT μ) ∘ₗ
    (LinearEquiv.ofInjective _ (hinj i (tupT μ))).symm.toLinearMap ∘ₗ Submodule.inclusion inf_le_left
structure RecReal (R : RealDat D A Ks) (F : Face D A) (tupT : D.what₂.Tup → T) (hm : 0 < D.R.m) (hTop : TopMultH R) (hinj : ∀ i t, Function.Injective (R.extV i t))
    (X0 : BaseLevelRowSide D) (Ish : RowIds (RowSide.sharp D) (toChainReal R F tupT hm hTop) true)
    (I0 : RowIds X0.s (toChainReal R F tupT hm hTop) false)
    (IL : LiftIds (toLiftReal R F tupT hm hTop hinj)) (K : ColReal D) {Xd : DivX D} (E : EigIdx D Xd)
    (labPi : E.Pi → A.fam.base.Ix) {n : ℕ} (PY : principalLevelFrame.RowPsi (Yc D 0) n) (PW : ∀ i, principalLevelFrame.RowPsi (Wc D i) n)
    (eFT : D.what₂.FT ≃ principalLevelFrame.FTR R.θ PY (R.MY 0) (fun b => levS _ (R.βY 0) (R.dat0 (R.levR F b)))
      (fun b => levChi _ (R.βY 0) (R.dat0 (R.levR F b))) (fun _ => R.e0))
    (piOf : E.Pi → HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ) (ι : ∀ i, ↥(GfC (Yc D 0)) →* ↥(GfC (Wc D i))) (nch : NChoice D)
    (Tp : Formalism.L2.Host.TupTied D R.C nch) : Prop where

  base : R.BaseW F

  tied : RecTied D X0 (toChainReal R F tupT hm hTop) Ish I0 (toLiftReal R F tupT hm hTop hinj) IL K

  prtE : ∀ π, Ish.prt π = (principalLevelFrame.isotE R.θ PY (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F true)))
    (levChi _ (R.βY 0) (R.dat0 (R.levR F true))) R.e0 (principalLevelFrame.rowRepR R.θ (eFT π))).map
      (PiTensorProduct.lift : Mult.MMap (R.MY 0) ≃ₗ[ℂ] _).toLinearMap

  prtE0 : ∀ π, I0.prt π = (principalLevelFrame.isotE R.θ PY (R.MY 0) (levS _ (R.βY 0) (R.dat0 (R.levR F false)))
    (levChi _ (R.βY 0) (R.dat0 (R.levR F false))) R.e0 (principalLevelFrame.rowRepR R.θ (eFT π))).map
      (PiTensorProduct.lift : Mult.MMap (R.MY 0) ≃ₗ[ℂ] _).toLinearMap

  prtWE : ∀ i π, IL.prtW i π = (principalLevelFrame.isotL R.θ (PW i) (R.MW i (sg0 D A))
    (levS _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A)))) (levChi _ (R.βW i) (R.datWp i (R.levL F false (sg0 D A))))
    (R.eWf i (sg0 D A)) (principalLevelFrame.rowRepR R.θ (eFT π))).map (PiTensorProduct.lift : Mult.MMap (R.MW i (sg0 D A)) ≃ₗ[ℂ] _).toLinearMap

  xi : ∀ μ, Used0 D μ → K.xi μ = R.toLevCh.xi (tupT μ)

  tupXi : ∀ μ, Used0 D μ → R.toLevCh.xiH (tupT μ) = Tp.xi μ

  tupAt : ∀ w, tupT (D.what₂.muAt w) = R.mu (D.plEq w)

  isomFin : ∀ i, principalLevelFrame.IsIsomFin (ι i)

  frameMatch : ∀ i, principalLevelFrame.FrameMatch PY (PW i) (ι i)
end FromLinks
end Formalism.IndefR.RecTie
end


