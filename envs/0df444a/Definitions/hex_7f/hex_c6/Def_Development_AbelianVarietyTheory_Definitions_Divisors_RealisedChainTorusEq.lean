-- Prove2me | Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:24:05.755685+00:00
-- url     : https://prove2.me/theorems/7fc651ee-9506-55f1-9821-cae250387aa8
-- title:
--   Realised Chain Torus Eq
-- statement:
--   Definitions and structural lemmas for Realised Chain Torus Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/RealisedChainTorusEq.lean

import Mathlib
import Definitions.hex_3b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotOntoOfCharAlone
import Definitions.hex_58.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePartBase
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_d2.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LeafDataOfOnTieOfIntegral
import Definitions.hex_dd.hex_30.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONPage
import Theorems.hex_67.hex_78.Thm_Formalism_FrobeniusOrbits_Inertia_sup
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links
open Formalism.IndefR.Cx Formalism.IndefR.FWT Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.FormTies
open scoped TensorProduct
namespace GlobalTheory.BigOn
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
def ownAt (D : D7) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) : ℕ := if plc v = D.host.pde then D.host.pde' else D.host.pde
structure TwoRuns (J : CoreJ D) (G : Type) : Type 1 where
  first : RunData J
  second : RunData J
  lev : ∀ i : Fin D.R.m, G → (LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l ≃ₗ[𝓞 D.host.E] LaMod (J.Q.Dw ((i : ℕ) + 1)) J.Q.l)
def TwoRuns.used {J : CoreJ D} (r : TwoRuns J G) (v : HeightOneSpectrum (𝓞 D.what₂.LL)) : RunData J :=
  if plc v = D.host.pde then r.second else r.first
section Rec
variable {L : SizeData₂ D} {Pm : ParameterChoice' D L}
variable {J : CoreJ D} [inst : Algebra J.Q.c.F D.what₂.LL] {R : RealDat D A J.Q.c.F}
  {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)} {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
local instance runAlg' (r : RunData J) : Algebra r.full.J.Q.c.F D.what₂.LL := inst
structure RunsOk (fw : FWTie J R κ v₀) (r : TwoRuns J G) : Prop where
  laws : ∀ v, LawsFull (r.used v).full
  cover : ∀ v (i : Fin D.R.m), OneCover (r.used v).full.toTop ((i : ℕ) + 1)
  xiRat : ∀ v (i : Fin D.R.m), ∀ γ₀ ∈ GQ ((r.used v).full.V ((i : ℕ) + 1) (r.used v).full.σ₀),
    (r.used v).full.xi (Matrix.GeneralLinearGroup.det (finHom ((r.used v).full.V ((i : ℕ) + 1) (r.used v).full.σ₀) γ₀)) = 1
  run : ∀ v ∈ R.twPl, ∀ i : Fin D.R.m, RunPin (T := (r.used v).full) R i (κ i).n v (ownAt D v)
  level : ∀ v (i : Fin D.R.m), LevelPin (T := (r.used v).full) R i (r.lev i)
  action : ∀ v (i : Fin D.R.m), ActionPin (T := (r.used v).full) (R := R) (laws v).p fw i (r.lev i)
  half : J.Q.l.Mb = ∏ PP ∈ R.Pg, PP.asIdeal
@[reducible] def hostAlg (D : D7) : Algebra (𝓞 D.host.E) D.what₂.LL :=
  (D.embE.comp (algebraMap (𝓞 D.host.E) D.host.E)).toAlgebra
structure IsRec (Tp : ParamsT D L Pm) (hK : DV.KapDef D) (EX : ErrX D) (F : Face D A) (fw : FWTie J R κ v₀) (r : TwoRuns J G)
    {c : OnConst} (O : OnObj ((R.toCx F).data F.cr false) (Mir R) c) : Prop where
  ok : RunsOk fw r
  kap : ∀ i : Fin D.R.m, κ i = kaR Tp hK ((i : ℕ) + 1)
  tied : ∃ (hc : LawsCore J.toCore) (hinj : Function.Injective D.what₂.OtoLL),
    OnObjLevelCompatibility F fw hc r.used (fun v => (ok.laws v).p) hinj EX (ownAt D) (fun _ i => lR Tp hK ((i : ℕ) + 1))
      (fun _ i => fR Tp hK ((i : ℕ) + 1)) Tp.TO r.lev (fun _ => 1) (mirIncl R) O
  depth : ∃ st : StarRing (𝓞 D.host.E), letI := st; letI := hostAlg D
    GlobalTheory.RunDepth.RunTie J.toCore EX Tp hK O fun j : Fin D.R.m => (j : ℕ) + 1
  DF_eq : O.DF = ((Finset.univ.sup fun j : Fin D.R.m => WeightAlgebra.DF (lR Tp hK ((j : ℕ) + 1)) : ℕ) : ℝ)
  rr_eq : O.rr = (D.R.r : ℝ)
  Nc_eq : O.Nc = L.Nc
  realisedChain_torus_eq : O.T2 = D.host.T2.card
  pde_eq : O.pde = D.host.pde
end Rec
section Leaves
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P : Type}
  [Group P] [Finite P] {c : OnConst}
def HasIndexBound (O : OnObj S P c) : Prop :=
  ∃ Th1 a r1 r2 de2, LatticeIndexBoundAtPairs ({ O with Th1 := Th1, a := a, r1 := r1, r2 := r2, de2 := de2 } : OnObj S P c)
def HasTwistBound (O : OnObj S P c) : Prop := ∃ ε, LeafTW1 ({ O with ε0 := ε } : OnObj S P c)
def HasExpBound (N : IndefNum Bs) (O : OnObj S P c) : Prop :=
  (∀ w ∈ S.Tw, ∀ j, 0 ≤ N.J0 (S.μ w) w j) ∧
    ∃ Jp, LeafJSum ({ O with Jp := Jp } : OnObj S P c) ∧ LeafJExp N ({ O with Jp := Jp } : OnObj S P c)
end Leaves
section Low
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
def BaseLinks (R : RealDat D A Ks) (F : Face D A) : Prop :=
  (R.toCx F).H5 F.cr false ∧ (R.toCx F).RATth F.cr false ∧ (lv (F.fc (R.toCx F).zs) false).Proviso
def lowB (D : D7) (i : Fin D.R.m) (b : ℝ) : ℝ :=
  GlobalTheory.LiftLower.hookPlus D i - 8 * (D.R.f : ℝ) * (D.R.nV : ℝ) ^ 2 * GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.Lp D b
def LowTop (R : RealDat D A Ks) (b : ℝ) : Prop :=
  ∀ (i : Fin D.R.m) (l : ℝ) (x : (R.HW i (sg0 D A)).H), x ≠ 0 → 0 < l →
    R.thG i A.μ0 (LinearMap.adjoint (R.thG i A.μ0) x) = (l : ℂ) • x → lowB D i b ≤ Real.log l
def LowForm (R : RealDat D A Ks) (F : Face D A) (b : ℝ) : Prop :=
  ∀ (i : Fin D.R.m) (v : InfinitePlace D.what₂.LL), v ≠ A.v0 →
    ∀ x : Fin ((lv (F.fc (R.toCx F).zs) false).dZ i A.μ0) → D.what₂.LL,
      Real.exp (lowB D i b) * (Formalism.HermitianLatticesTheory.majAt (Pi.basisFun D.what₂.LL _) ((lv (F.fc (R.toCx F).zs) false).XT i A.μ0) v x x).re ≤
        ‖(R.toCx F).wC false i v (cpt v.embedding (((R.toCx F).liftMat F.cr false i A.μ0).mulVec x))‖ ^ 2
def reScal (R : RealDat D A Ks) (lam : type_of% R.lam) (kap : ℝ) : RealDat D A Ks := { R with lam := lam, kap := kap }
end Low
end GlobalTheory.BigOn
end


