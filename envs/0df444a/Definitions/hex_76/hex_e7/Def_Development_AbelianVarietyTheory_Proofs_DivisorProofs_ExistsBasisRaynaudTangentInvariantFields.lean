-- Prove2me | Definitions.hex_76.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRaynaudTangentInvariantFields
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisRaynaudTangentInvariantFields
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:17:41.897986+00:00
-- url     : https://prove2.me/theorems/76e75312-ca2a-54b8-b35e-f5055b321a31
-- title:
--   Exists Basis Raynaud Tangent Invariant Fields
-- statement:
--   Definitions and structural lemmas for Exists Basis Raynaud Tangent Invariant Fields, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBasisRaynaudTangentInvariantFields.lean

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_e2.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SurjectiveSpMapFst
import Definitions.hex_ed.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualNumberSectionsUniqueDecomposition
import Definitions.hex_e6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothRayQuotient
import Definitions.hex_62.hex_23.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_LieBridgeG
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a5.hex_b6.Thm_GlobalTheory_ConstThickening_surjective_spMap_fst
import Theorems.hex_4f.hex_46.Thm_GlobalTheory_CoordAdd_toUnit_left
import Theorems.hex_96.hex_50.Thm_GlobalTheory_EpsThick_surjective_spMap_fst
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_c7.hex_68.Thm_GlobalTheory_InvFieldRing_surjective_spMap_fst
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_93.hex_3d.Thm_GlobalTheory_ZH_LabelKernel_toUnit_left
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_toUnit_left
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_e1.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_T0_Data_fib
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.RayBasis
open GlobalTheory.InvFieldRing
section Field
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G]
def transl (u : epsR R ⟶ G) : epsR R ⊗ G ⟶ G := snd _ G * (fst _ G ≫ u)
def red (R : Type) [CommRing R] : 𝟙_ (Over (Sp R)) ⟶ epsR R :=
  Over.homMk (spMap (TrivSqZeroExt.fstHom R R R).toRingHom) (spMap_fst_comp R)
def fib (G : Over (Sp R)) : G ⟶ epsR R ⊗ G := lift (toUnit G ≫ red R) (𝟙 G)
theorem fib_snd : (fib G).left ≫ (snd (epsR R) G).left = 𝟙 _ := by
  rw [← Over.comp_left, fib, lift_snd]; rfl
theorem fib_fst : (fib G).left ≫ (fst (epsR R) G).left = G.hom ≫ spMap (TrivSqZeroExt.fstHom R R R).toRingHom := by
  rw [← Over.comp_left, fib, lift_fst, Over.comp_left, Over.toUnit_left]; rfl
theorem fib_transl {u : epsR R ⟶ G} (hu : IsTangent u) : (fib G).left ≫ (transl u).left = 𝟙 _ := by
  have hs : red R ≫ u = η[G] := Over.OverMorphism.ext hu
  have hT : fib G ≫ transl u = 𝟙 G := by
    rw [transl, fib, MonObj.comp_mul, lift_fst_assoc, lift_snd, Category.assoc, hs, ← Hom.one_def, _root_.mul_one]
  rw [← Over.comp_left, hT]; rfl
theorem isPullback_thickR : IsPullback (snd (epsR R) G).left (fst (epsR R) G).left G.hom
    (spMap (algebraMap R (DualNumber R))) :=
  (IsPullback.of_hasPullback (epsR R).hom G.hom).flip
theorem surjective_fib : Surjective (fib G).left := by
  have hp : IsPullback (fib G).left G.hom (fst (epsR R) G).left (spMap (TrivSqZeroExt.fstHom R R R).toRingHom) := by
    refine IsPullback.of_right ?_ fib_fst isPullback_thickR
    rw [fib_snd, spMap_fst_comp]
    exact IsPullback.id_horiz G.hom
  exact MorphismProperty.of_isPullback (P := @Surjective) hp.flip (surjective_spMap_fst R)
theorem preimage_translR {u : epsR R ⟶ G} (hu : IsTangent u) (O : G.left.Opens) :
    (transl u).left ⁻¹ᵁ O = (snd (epsR R) G).left ⁻¹ᵁ O := by
  ext x
  obtain ⟨y, rfl⟩ := (surjective_fib (G := G)).surj x
  change ((fib G).left ≫ (transl u).left).base y ∈ O ↔ ((fib G).left ≫ (snd (epsR R) G).left).base y ∈ O
  rw [fib_transl hu, fib_snd]
variable [IsCommMonObj G]
def pt (v : TanM (𝟙 (Sp R)) G) : epsR R ⟶ G :=
  Over.homMk (tv v).left ((Over.w (tv v)).trans (Category.comp_id _))
end Field
end GlobalTheory.RayBasis


