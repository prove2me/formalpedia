-- Prove2me | Definitions.hex_b8.hex_3c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KappaLambdaEmbedding
-- name    : Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KappaLambdaEmbedding
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T00:09:54.795545+00:00
-- url     : https://prove2.me/theorems/b83c9290-0908-506d-ae3c-3a8fd21b856a
-- title:
--   Kappa Lambda Embedding
-- statement:
--   Definitions and structural lemmas for Kappa Lambda Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/KappaLambdaEmbedding.lean

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.IndefiniteRowSideFullHecke.KappaLambdaEmbedding
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (D) in

abbrev Eig : Type := HeightOneSpectrum (𝓞 D.host.E) → List ℤ → ℂ
open Classical in

def badF : Finset (HeightOneSpectrum (𝓞 D.host.F)) := R.Pg.image fun PP => PP.under (𝓞 D.host.F)
def rowsAt (P : LevelP R.Pg D.R.r ℂ) : Submodule ℂ R.HE.H := (R.EEat P).comap R.HE.e
def rowPart (c : Eig D) : Submodule ℂ R.HE.H :=
  (partDual R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) (badF R) c ⊓
    R.EEat R.triv).comap R.HE.e
def rowLabels : Set (Eig D) :=
  {c | (fun P d => c P (dualLab d)) ∈
    IxFull R.θ (R.MY 0) (levS _ (R.βY 0) (R.dat0 R.triv)) (levChi _ (R.βY 0) (R.dat0 R.triv)) (badF R) R.e0}
def liftPart (i : Fin D.R.m) (c : Eig D) : Submodule ℂ (R.HW i (sg0 D A)).H :=
  (partFull R.θ (R.MW i (sg0 D A)) (levS _ (R.βW i) (R.datWp i R.triv)) (levChi _ (R.βW i) (R.datWp i R.triv)) (badF R) c ⊓
    R.Wat i (sg0 D A) (R.levL F false (sg0 D A))).comap (R.HW i (sg0 D A)).e
def lamFull (i : Fin D.R.m) (t : T) (c : Eig D) : ℝ :=
  (LinearMap.trace ℂ (R.HW i (sg0 D A)).H
    (R.thG i t ∘ₗ LinearMap.adjoint (R.thG i t) ∘ₗ
      ((liftPart R F i c).starProjection : (R.HW i (sg0 D A)).H →ₗ[ℂ] (R.HW i (sg0 D A)).H))).re /
    (Module.finrank ℂ (liftPart R F i c) : ℝ)
def ScalarIdentity (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ t, ∀ c ∈ rowLabels R, (∀ i, 0 < lamFull R F i t c) ∧
    ∀ x ∈ rowPart R c, R.Th t (LinearMap.adjoint (R.Th t) x) = ((κ * ∏ i, lamFull R F i t c : ℝ) : ℂ) • x
def datXP (t : T) (P : LevelP R.Pg D.R.r ℂ) : LevDat D.host.E ℂ D.sp.X'.rank :=
  datY _ D.R.r D.R.t D.R.m r_le_X R.Pg (R.Q t) P R.chi (R.xiR t) Frm.B
def scal (t : T) : (R.HX t).H →ₗ[ℂ] (SmT R.MX →ₗ[ℂ] (GA D D.sp.X' → ℂ)) := R.cX.toMap R.prX ∘ₗ (R.HX t).e
def formsAt (t : T) (P : LevelP R.Pg D.R.r ℂ) : Submodule ℂ (R.HX t).H where
  carrier := {x | ∀ v, HasType D.sp.X' R.βX (datXP R t P) (scal R t x v)}
  add_mem' := by
    intro x y hx hy v κ hκ h
    simp only [map_add, LinearMap.add_apply, Pi.add_apply, hx v κ hκ h, hy v κ hκ h, mul_add]
  zero_mem' := by
    intro v κ _ h
    simp
  smul_mem' := by
    intro a x hx v κ hκ h
    simp only [map_smul, LinearMap.smul_apply, Pi.smul_apply, hx v κ hκ h, smul_eq_mul]
    ring
def eX (t : T) : (GA D D.sp.X' → ℂ) →ₗ[ℂ] (GA D D.sp.X' → ℂ) :=
  gaL D.sp.X' R.βX (R.datXt t) R.eG (RealDat.eC (A := A) D.what₂.embLL)
def goodAt (t : T) (P : LevelP R.Pg D.R.r ℂ) : Submodule ℂ (R.HX t).H :=
  formsAt R t P ⊓ ⨅ v : SmT R.MX,
    LinearMap.ker ((eX R t - LinearMap.id) ∘ₗ LinearMap.applyₗ v ∘ₗ scal R t)
def kerAt (t : T) (P : LevelP R.Pg D.R.r ℂ) : Submodule ℂ (R.HX t).H := goodAt R t P ⊓ LinearMap.ker (R.Th t)
def quotAt (t : T) (P : LevelP R.Pg D.R.r ℂ) : Submodule ℂ (R.HX t).H := goodAt R t P ⊓ (kerAt R t P)ᗮ
def iotaAt (t : T) (P : LevelP R.Pg D.R.r ℂ) : quotAt R t P →ₗ[ℂ] rowsAt R P :=
  ((rowsAt R P).orthogonalProjection : R.HE.H →ₗ[ℂ] rowsAt R P) ∘ₗ R.Th t ∘ₗ (quotAt R t P).subtype
def lamProdAt (P : LevelP R.Pg D.R.r ℂ) : ℝ :=
  ∏ᶠ c ∈ rowLabels R, (∏ i, lamFull R F i A.μ0 c) ^ Module.finrank ℂ ↥(rowPart R c ⊓ rowsAt R P)
def IsDetConst (P : LevelP R.Pg D.R.r ℂ) (κ : ℝ) : Prop :=
  0 < κ ∧ 0 < lamProdAt R F P ∧
    LinearMap.det (iotaAt R A.μ0 P ∘ₗ LinearMap.adjoint (iotaAt R A.μ0 P)) =
      ((κ ^ Module.finrank ℂ (rowsAt R P) * lamProdAt R F P : ℝ) : ℂ)
def RowTie (b : Bool) {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE] [FiniteDimensional ℂ EE] (S : RowSide D EE)
    {n : ℕ} (bs : OrthonormalBasis (Fin n) ℂ EE) (ty : Fin n → D.what₂.FT) (cOf : D.what₂.FT → Eig D) : Prop :=
  ∃ (uA : S.Amb D.what₂.mu0 →ₗ[ℂ] (R.HX A.μ0).H) (uE : EE →ₗ[ℂ] R.HE.H),
    (∀ x, ‖uA x‖ ^ 2 = RealDat.nP F b * ‖x‖ ^ 2) ∧ LinearMap.range uA = formsAt R A.μ0 (R.levR F b) ∧
    (S.V0 D.what₂.mu0).map uA = goodAt R A.μ0 (R.levR F b) ∧
    (∀ y, ‖uE y‖ ^ 2 = RealDat.nP F b * ‖y‖ ^ 2) ∧ LinearMap.range uE = rowsAt R (R.levR F b) ∧
    (∀ x ∈ S.V0 D.what₂.mu0, uE (S.iota D.what₂.mu0 x) = R.Th A.μ0 (uA x)) ∧
    ∀ σ, cOf (ty σ) ∈ rowLabels R ∧ uE (bs σ) ∈ rowPart R (cOf (ty σ)) ∧
      ∀ i : Fin D.R.m, D.what₂.lamP D.what₂.mu0 ((i : ℕ) + 1) (ty σ) = lamFull R F i A.μ0 (cOf (ty σ))
def OneKappa (X : DivX D) : Prop :=
  ∀ e : D.what₂.LL →+* ℂ, InfinitePlace.mk e ≠ InfinitePlace.mk D.what₂.embLL → X.kapR e = X.kapR D.what₂.embLL
def DetConstAllLevels : Prop :=
  IsDetConst R F R.triv R.kap ∧ IsDetConst R F (R.levR F false) R.kap ∧ IsDetConst R F (R.levR F true) R.kap
def RecordConst : Prop :=
  ∀ cOf : D.what₂.FT → Eig D,
    (∀ X₀ : BaseLevelRowSide D, RowTie R F false X₀.s D.what₂.onb0 D.what₂.ft0 cOf → 0 < D.what₂.D0 → X₀.kap0 = R.kap) ∧
    (RowTie R F true (RowSide.sharp D) D.what₂.onb D.what₂.ft cOf → 0 < D.what₂.Drows →
      kapSharp D = R.kap ∧ ∀ X : DivX D, DV.KapRBase X →
        (∀ e : D.what₂.LL →+* ℂ, InfinitePlace.mk e = A.v0 → X.kapR e = (R.toCx F).κ (InfinitePlace.mk e)) ∧
        (OneKappa X → ∀ e : D.what₂.LL →+* ℂ, X.kapR e = (R.toCx F).κ (InfinitePlace.mk e)))
def KappaIdentityAt : Prop :=
  R.toLevCh.Is A.μ0 → R.IsGrp F → R.IsFam → R.IsModels → R.IsChain → R.IsThP → R.IsScal F →
    ScalarIdentity R F R.kap → DetConstAllLevels R F ∧ RecordConst R F
def KappaIdentity : Prop :=
  ∀ (D : D7) (L : SizeData₂ D) (_ : ParameterChoice' D L) (G : Type) [Group G] [Fintype G] (Pl0 T : Type)
    (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat D A Ks) (F : Face D A), KappaIdentityAt R F
example (t : T) : datXP R t R.triv = R.datXt t := rfl
end GlobalTheory.IndefiniteRowSideFullHecke.KappaLambdaEmbedding
end


