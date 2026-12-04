-- Prove2me | Definitions.hex_e8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DimEqOfFiniteSurjective
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_DimEqOfFiniteSurjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:30:09.81755+00:00
-- url     : https://prove2.me/theorems/e8ae4084-d11b-52ca-9faf-31be547ff41a
-- title:
--   Dim Eq Of Finite Surjective
-- statement:
--   Definitions and structural lemmas for Dim Eq Of Finite Surjective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/DimEqOfFiniteSurjective.lean

import Mathlib
import Definitions.hex_4f.hex_eb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RosatiLatticeNorms_LamObj
import Definitions.hex_a2.hex_91.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_CMObjBundlePull
import Definitions.hex_0c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ProdSurjectiveGeometricPoints
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_07.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LbIsoCubeLBMulRightOf
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_41.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalizationModelLieAlgebra
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueDifferentialMonHomLieBasisStatement
import Definitions.hex_f7.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLieRepresentationEigenLatticesStatement
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsMulEquivPointsOfIsGrpPullback
import Definitions.hex_82.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingActIffOAct
import Definitions.hex_71.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RosatiAdjIffLamEq
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_6e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RingHomExtRingOfIntegers
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmHostRootNegDiscriminantNeNegSelf
import Definitions.hex_ac.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CommutatorPairingsEqOfCubeLBPairingIso
import Definitions.hex_9e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsInverseIsogenySumOfCmHoms
import Definitions.hex_97.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_BarEqOfLamEqMultiplier
import Definitions.hex_05.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsDvrModelLieBasisAtPrime
import Definitions.hex_5c.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCommonDenominatorOfValuationLeOne
import Definitions.hex_7d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LeftEqOfIsLieCombSingle
import Definitions.hex_9c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyDataDescendCountableSubrings
import Definitions.hex_10.hex_10.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsRigTransport
import Definitions.hex_a7.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsIsComplEigenSubOfValuationRing
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_24.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_HomExtDvrAndLaws
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_ea.hex_20.Thm_GlobalTheory_KeyVia_Via_comb
import Theorems.hex_5b.hex_ba.Thm_GlobalTheory_LamF_host_mem_compl_psiSet
import Theorems.hex_21.hex_93.Thm_GlobalTheory_LieComb_lieComb_algebra
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi Formalism.L2.LamCM Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding IsTan
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke.CMObjBundlePull
namespace GlobalTheory.CMClaims
section Vec
variable {R R' : Type} [CommRing R] [CommRing R'] {f : R →+* R'} {G : Over (Sp R)} {G' : Over (Sp R')} [GrpObj G]
  [GrpObj G'] {φ : G'.left ⟶ G.left}
def push (h : IsGrpPullback G' G (spMap f) φ) (w : epsR R' ⟶ G') : epsAt (spMap f) ⟶ G :=
  Over.homMk (w.left ≫ φ) (by
    change (w.left ≫ φ) ≫ G.hom = (epsR R').hom ≫ spMap f
    rw [Category.assoc, h.1.w, ← Category.assoc, Over.w w])
variable (h : IsGrpPullback G' G (spMap f) φ)
variable [IsCommMonObj G'] {n : ℕ} {v : Fin n → (epsR R' ⟶ G')} (hv : IsLieBasis v)
def comb (c : Fin n → R') : epsR R' ⟶ G' := ((LieComb.lieComb_algebra R' G' n v hv.1).1 c).exists.choose
def vecOf (c : Fin n → R') : epsAt (spMap f) ⟶ G := push h (comb hv c)
end Vec
section Pair
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [StarRing (𝓞 E)] {H : Host E}
end Pair
section Isog
variable {K : Type} [Field K] [NumberField K]
end Isog
section Sum
variable {K : Type} [Field K] [NumberField K]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {l : Level H} {c : Coeff l} {p q : ℕ}
end Sum
section Types
variable {K : Type} [Field K] [NumberField K] {A : Out.PolAV (Sp (𝓞 K))} {x : KeyIn K} {φ : x.P.A.left ⟶ A.A.left}
def vec (hf : abelian₂.IsFibreOf A x (abelian₂.gmap K) φ) (i : Fin x.P.g) : epsAt (genPt K) ⟶ A.A := push hf.1 (x.v i)
variable {E : Type} [Field E] [NumberField E]
def resLab (lab : (E →+* ℂ) → (E →+* K)) (t : E →+* ℂ) : 𝓞 E →+* K := (lab t).comp (algebraMap (𝓞 E) E)
end Types
section Lines
variable {K : Type} [Field K] [NumberField K] {A : Out.PolAV (Sp (𝓞 K))} {x : KeyIn K} {φ : x.P.A.left ⟶ A.A.left}
end Lines
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
def conjType (H : Host E) : {τ : E →+* ℂ // τ (H.rt : E) ≠ H.rt0} ≃ psiBar H :=
  Equiv.subtypeEquivRight (LamF.host_mem_compl_psiSet H)
variable [StarRing (𝓞 E)] {l : Level H} {c : Coeff l} {p q : ℕ}
def Readable (o : abelian₂.LamObj c p q) : Prop :=
  abelian₂.IsFibreOf o.AΨ o.xΨ (abelian₂.gmap o.K₁) o.φΨg ∧ abelian₂.IsFibreOf o.A' o.x' (abelian₂.gmap o.K₁) o.φ'g ∧
    (∀ i, IsMonHom (o.φΨ i)) ∧ (∀ i, IsMonHom (o.φ' i)) ∧
    (∀ i (a : 𝓞 E), o.oaΨ.act a ≫ o.φΨ i = o.φΨ i ≫ o.oa.act a) ∧
    ∀ i (a : 𝓞 E), o.oa'.act a ≫ o.φ' i = o.φ' i ≫ o.oa.act a
theorem Readable.fibP {o : abelian₂.LamObj c p q} (h : Readable o) : abelian₂.IsFibreOf o.AΨ o.xΨ (abelian₂.gmap o.K₁) o.φΨg := h.1
theorem Readable.fibC {o : abelian₂.LamObj c p q} (h : Readable o) : abelian₂.IsFibreOf o.A' o.x' (abelian₂.gmap o.K₁) o.φ'g := h.2.1
theorem Readable.homP {o : abelian₂.LamObj c p q} (h : Readable o) (i : Fin p) : IsMonHom (o.φΨ i) := h.2.2.1 i
theorem Readable.homC {o : abelian₂.LamObj c p q} (h : Readable o) (i : Fin q) : IsMonHom (o.φ' i) := h.2.2.2.1 i
theorem Readable.linP {o : abelian₂.LamObj c p q} (h : Readable o) (i : Fin p) (a : 𝓞 E) :
    o.oaΨ.act a ≫ o.φΨ i = o.φΨ i ≫ o.oa.act a := h.2.2.2.2.1 i a
theorem Readable.linC {o : abelian₂.LamObj c p q} (h : Readable o) (i : Fin q) (a : 𝓞 E) :
    o.oa'.act a ≫ o.φ' i = o.φ' i ≫ o.oa.act a := h.2.2.2.2.2 i a
def TargetLines (o : abelian₂.LamObj c p q) : Prop :=
  abelian₂.IsFibreOf o.B o.xB (abelian₂.gmap o.K₁) o.φB ∧ o.Tl.Good ∧ o.LamL.Good ∧ (∀ v, KeyLocAt o.xB o.Tl o.LamL v) ∧
    (∀ σ, KeyArchAt o.xB o.Tl o.LamL σ) ∧ ∀ v, ∃ M, abelian₂.IsModelAt o.B o.xB o.φB v M ∧ IsLocGen v M.det o.LamL.I
def toCM (o : abelian₂.LamObj c p q) (h : Readable o) : CMObj c p q where
  K := o.K₁
  B := o.B
  AP := o.AΨ
  AC := o.A'
  ιB := o.oa.toRingAct
  ιP := o.oaΨ.toRingAct
  ιC := o.oa'.toRingAct
  φP := o.φΨ
  φP_hom := h.homP
  φP_lin := h.linP
  φC := o.φ'
  φC_hom := h.homC
  φC_lin := h.linC
  hP := o.hΨ
  hC := o.h'
  ηP t := vec h.fibP (o.τΨ.symm t)
  ηC t := vec h.fibC ((o.τ'.trans (conjType H)).symm t)
  ℓP t := o.ℓΨ (o.τΨ.symm t)
  ℓC t := o.ℓ' ((o.τ'.trans (conjType H)).symm t)
variable (hs : ∀ a : 𝓞 E, star a = H.bar a) (o : abelian₂.LamObj c p q) (h : Readable o)
end Main
end GlobalTheory.CMClaims


