-- Prove2me | Definitions.hex_2c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapGermFromSpec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapGermFromSpec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T16:51:27.693528+00:00
-- url     : https://prove2.me/theorems/2cfdf430-885c-5a88-a406-93e7bfadcff3
-- title:
--   Sp Map Germ From Spec
-- statement:
--   Definitions and structural lemmas for Sp Map Germ From Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpMapGermFromSpec.lean

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_95.hex_07.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoQuotToImOmegaLieOfSplit
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_9d.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_isGen_pullAlong
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.KeyVals
variable {S : Scheme.{0}}
abbrev FF (S : Scheme.{0}) [IsIntegral S] : Type := S.presheaf.stalk (genericPoint S)
instance fieldFF (S : Scheme.{0}) [IsIntegral S] : Field (FF S) := inferInstanceAs (Field S.functionField)
def genPt (S : Scheme.{0}) [IsIntegral S] : Sp (FF S) ⟶ S := S.fromSpecStalk (genericPoint S)
abbrev bG {R : Type} [CommRing R] (G : Over S) (ξ : Sp R ⟶ S) : Over (Sp R) := (Over.pullback ξ).obj G
instance isCommMonObj_bG {R : Type} [CommRing R] (G : Over S) [GrpObj G] [IsCommMonObj G] (ξ : Sp R ⟶ S) :
    IsCommMonObj (bG G ξ) := Functor.isCommMonObj_obj
def eb {R : Type} [CommRing R] (ξ : Sp R ⟶ S) : (𝟙_ (Over (Sp R))).left ⟶ (𝟙_ (Over S)).left := ξ
theorem eSec_bG {R : Type} [CommRing R] (G : Over S) [GrpObj G] (ξ : Sp R ⟶ S) :
    eSec (bG G ξ) ≫ pullback.fst G.hom ξ = eb ξ ≫ eSec G :=
  LieVB.unitSec_comp (isGrpPullback_pullback G ξ)
def bL {R : Type} [CommRing R] {G : Over S} [GrpObj G] [IsCommMonObj G] (L : RigLB G) (ξ : Sp R ⟶ S) :
    RigLB (bG G ξ) where
  L := L.L.pull (pullback.fst G.hom ξ)
  rig := rigPullOf (G' := bG G ξ) (G := G) (pullback.fst G.hom ξ) (eb ξ) (eSec_bG G ξ) L.L L.rig
  isLB := LB.isLB_pull L.isLB _
  rigGen := LBxP.isGen_pullAlong L.L (pullback.fst G.hom ξ) (eb ξ) (fun _ : PUnit => eSec G) (fun _ => 1)
    (fun _ => eSec (bG G ξ)) (fun _ => eSec_bG G ξ) L.rig L.rigGen
def IsLocSec {R : Type} [CommRing R] {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G} {δ : LB S}
    (σ : (CechPic.tens L.L (δ.pull G.hom)).Sec) (i : δ.ι) (ξ : Sp R ⟶ S) (s : (bL L ξ).L.Sec) : Prop :=
  ∀ (j : (bL L ξ).L.ι) (h : (bL L ξ).L.U j ≤
      pullback.fst G.hom ξ ⁻¹ᵁ (CechPic.tens L.L (δ.pull G.hom)).U (j PUnit.unit, fun _ => i)),
    s.f j = ((pullback.fst G.hom ξ).appLE _ _ h).hom (σ.f (j PUnit.unit, fun _ => i))
def pfr {R : Type} [CommRing R] {G : Over S} [GrpObj G] {g : ℕ} (c : VB.Chart (LieVB.omega G) g) (ξ : Sp R ⟶ S)
    (hc : ⊤ ≤ ξ ⁻¹ᵁ c.U) (k : Fin g) : Γ(LieVB.omega (bG G ξ), ⊤) :=
  (LieVB.omegaBase (isGrpPullback_pullback G ξ)).app ⊤ (QCoh.pullbackSections ξ (LieVB.omega G) hc (c.e k))
def IsDual {R : Type} [CommRing R] {G : Over S} [GrpObj G] {g : ℕ} (c : VB.Chart (LieVB.omega G) g)
    (ξ : Sp R ⟶ S) (y : Fin g → (epsR R ⟶ bG G ξ)) : Prop :=
  ∃ hc : ⊤ ≤ ξ ⁻¹ᵁ c.U, ∀ j, ∃ v : Pdiv.LieG (bG G ξ), v.1 = y j ∧ ∀ k,
    VB.dualApp (LieVB.tangent v) le_top (pfr c ξ hc k) = if j = k then 1 else 0
def IsKeyVal (κ : Rule) [IsIntegral S] [CharZero (FF S)] {G : Over S} [GrpObj G] [IsCommMonObj G] (g : ℕ) (L : RigLB G)
    {δ : LB S} (σ : (CechPic.tens L.L (δ.pull G.hom)).Sec) (c : VB.Chart (LieVB.omega G) g) (i : δ.ι) (v : FF S) : Prop :=
  ∃ (s : (bL L (genPt S)).L.Sec) (y : Fin g → (epsR (FF S) ⟶ bG G (genPt S))) (x : KeyIn (FF S)) (hg : x.P.g = g),
    IsLocSec σ i (genPt S) s ∧ IsDual c (genPt S) y ∧
    KeyOn (RingHom.id (FF S)) x (bG G (genPt S)) (bL L (genPt S)) s (fun j => y (j.cast hg)) ∧ v = κ (FF S) x
end GlobalTheory.KeyVals
end


