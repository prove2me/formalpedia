-- Prove2me | Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAbelianGaloisHost
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAbelianGaloisHost
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:36:22.056684+00:00
-- url     : https://prove2.me/theorems/913cbf34-6a63-5206-8009-0368eb250497
-- title:
--   Is Abelian Galois Host
-- statement:
--   Definitions and structural lemmas for Is Abelian Galois Host, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsAbelianGaloisHost.lean

import Mathlib
import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_3e.hex_dc.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FramedFlatCoordinates
import Definitions.hex_db.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDegreeStatementOfDegreeTheorem
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TraitDataOfDataAtTraits
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_62.hex_6e.Thm_GlobalTheory_FlatDegreeCompare_IsUnder_ordTwist
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
namespace GlobalTheory.FlatRow
section Host
variable (D : D7) (H : Geo.Tor.Host D.host.E)
end Host
section Point
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Geo.Tor.Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {Xc : (Xo.XF c).Opens} {τ : E →+* ℂ}
def LiesOver {R : Type} [CommRing R] {j : c.F →+* R} (a : FramedFlatCoordinates.Framed Y Xc τ R j) (y : Sp R ⟶ Xo.XF c) : Prop :=
  a.x = y ≫ Y.jQ ∧ ∀ z, y z ∈ Xc
def IsFibre {R : Type} [CommRing R] {j : c.F →+* R} (a : FramedFlatCoordinates.Framed Y Xc τ R j) (t : SAB H (Sp R))
    (v : Fin Dw.p → (epsR R ⟶ t.G)) (w : Fin Dw.q → (epsR R ⟶ t.G)) : Prop :=
  ∃ n : SABMap t Y.t (a.x ≫ pullback.fst _ _),
    (∀ i, (v i).left ≫ n.φ = (a.v i).left) ∧ ∀ i, (w i).left ≫ n.φ = (a.w i).left
def NormAtAlgebraic (sig : FramedFlatCoordinates.Rule Y Xc τ) (R : (c.F →+* ℂ) → ℝ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (j : c.F →+* L) (a : FramedFlatCoordinates.Framed Y Xc τ L j) (y : Sp L ⟶ Xo.XF c)
    (t : SAB H (Sp L)) (v : Fin Dw.p → (epsR L ⟶ t.G)) (w : Fin Dw.q → (epsR L ⟶ t.G)) (σ : L →+* ℂ) (N N' : ℝ),
    LiesOver a y → IsFibre a t v w → EigenvectorLieDegree.IsArchSq t.G t.PP.L v σ N → EigenvectorLieDegree.IsArchSq t.G t.PP.L w σ N' →
    ‖σ (sig L j a)‖ ^ 2 * (N / N') = R (σ.comp j) ^ 2
def ValAtAlgebraic (sig : FramedFlatCoordinates.Rule Y Xc τ) (ρ : HeightOneSpectrum (𝓞 c.F) → ℝ) : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (j : c.F →+* L) (a : FramedFlatCoordinates.Framed Y Xc τ L j) (y : Sp L ⟶ Xo.XF c)
    (t : SAB H (Sp L)) (v : Fin Dw.p → (epsR L ⟶ t.G)) (w : Fin Dw.q → (epsR L ⟶ t.G))
    (𝔭 : HeightOneSpectrum (𝓞 c.F)) (𝔓 : HeightOneSpectrum (𝓞 L)) (e : ℕ) (r r' : ℝ),
    LiesOver a y → IsFibre a t v w → (∀ z, 𝔓.valuation L (j z) = 𝔭.valuation c.F z ^ e) →
    EigenvectorLieDegree.IsLocOrd t.G v 𝔓 r → EigenvectorLieDegree.IsLocOrd t.G w 𝔓 r' →
    (vAdd 𝔓 (sig L j a) : ℝ) + (r - r' - Dw.q * (EigenvectorLieDegree.ordTwist H (EigenvectorLieDegree.embIn c j τ) 𝔓 : ℝ)) = e * ρ 𝔭
end Point
section Record
variable {D : D7} (large₂ : SizeData₂ D) {X : DivX D} (Lc : placeRankTwoOne.Loc D X)
end Record
end GlobalTheory.FlatRow


