-- Prove2me | Definitions.hex_65.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtMulTriangular
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:27:40.244178+00:00
-- url     : https://prove2.me/theorems/654b36d6-fd11-51dd-af31-d589e860d86b
-- title:
--   Minor At Mul Triangular
-- statement:
--   Definitions and structural lemmas for Minor At Mul Triangular, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinorAtMulTriangular.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_cc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsAtOfNorms
import Definitions.hex_f8.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AmpleOnAbelianBase
import Definitions.hex_46.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_DegFrame
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_36.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HalfFlag
import Definitions.hex_a0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorAtZero
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_19.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionExtendsRegular
import Definitions.hex_00.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAlgebraicPointSpecializing
import Definitions.hex_53.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtPointsOverPrimeBound
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_be.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleFiniteIndex
import Definitions.hex_3a.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ModelFunctionFieldCompatibility
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_75.hex_38.Thm_GlobalTheory_CoverNorm_Isom_j_gen_specializes
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_StandardFourierShortSpan_StdFourier_unit
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_a0.hex_a2.Thm_GlobalTheory_Mean4O_CoverHt_isPreimmersion_j
import Theorems.hex_19.hex_ec.Thm_GlobalTheory_Mean4O_RootLine_isPreimmersion_j
import Theorems.hex_56.hex_96.Thm_GlobalTheory_Mean4O_RootLine_j_gen_specializes
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_TrueGeo_SmallSec_fnMap_surjective
import Theorems.hex_f3.hex_f7.Thm_GlobalTheory_TrueGeo_SmallSec_isPreimmersion_j
import Theorems.hex_13.hex_64.Thm_GlobalTheory_TrueGeo_SmallSec_j_gen_specializes
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_TwistGen_exists_nhds
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open MvPolynomial Formalism.BasicNotions.DV
open GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag
open GlobalTheory.Cartier GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.WholeFlag
open IsDedekindDomain GlobalTheory.WholeFlag.Glue
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.WholeFlag.GlueProof
end GlobalTheory.WholeFlag.GlueProof
namespace GlobalTheory.WholeFlag.GlueProof
open GlobalTheory.TrueGeo.SmallSec
section Lift
variable {Z : Scheme.{0}} [IsIntegral Z]
end Lift
end GlobalTheory.WholeFlag.GlueProof
namespace GlobalTheory.WholeFlag.GlueProof
open GlobalTheory.TrueGeo.SmallSec
section More
variable {Z : Scheme.{0}} [IsIntegral Z]
end More
section Transport
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y)
def toG : V.X.functionField ≃+* V.G.functionField :=
  haveI := GlobalTheory.Mean4O.RootLine.isPreimmersion_j V
  RingEquiv.ofBijective (fnMap V.j (GlobalTheory.Mean4O.RootLine.j_gen_specializes V))
    ⟨(fnMap V.j _).injective, fnMap_surjective V.j _⟩
end Transport
section Chart
variable {F : Type} [Field F] [NumberField F] {Y : Var F} (V : Cover Y) {g : ℕ}
def nmin (H : Matrix (Fin (g + g)) (Fin g) V.G.functionField) (rl : Fin g → V.G.functionFieldˣ) (m k : ℕ) (hk : k ≤ g)
    (σ : Fin k → Fin (g + g)) : V.G.functionField :=
  minorAt H k hk σ ^ m / ∏ i : Fin k, (rl (Fin.castLE hk i) : V.G.functionField)
end Chart
end GlobalTheory.WholeFlag.GlueProof
namespace GlobalTheory.WholeFlag.GlueProof
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
def Hyp {C : CxSt F} {g : ℕ} (A : Fin g → Adl C Y) (p : ℕ) (V : Cover Y) (W : Y.X.Opens) {ι : Type}
    (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) (d : Y.X → Fin g → Y.Fnˣ) (T : Y.X → Matrix (Fin g) (Fin g) Y.Fn)
    (L : Fin g → LB V.X) (m : ℕ) (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ) : Prop :=
  p.Prime ∧ 0 < g ∧ IsUnit J.det ∧ genericPoint Y.X ∈ W ∧ 0 < m ∧
    (∀ x : V.X, ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ a, x ∈ U a) ∧
    (∀ i (x : V.X), ¬ IsUnit (p : V.X.presheaf.stalk x) → ∃ c, x ∈ (L i).U c) ∧
    (∀ y, (T y).BlockTriangular id ∧ ∀ i, T y i i = (d y i : Y.Fn)) ∧
    (∀ i y, UnitAt y (genAt (A i).D y * d y i)) ∧
    (∀ i c, ∀ x ∈ ((L i).pull V.j).U c, UnitAt x (V.φ (genAt (A i).D (V.π x) ^ m) * r i c)) ∧
    (∀ i (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y) (z : Sp (AlgebraicClosure F) ⟶ V.G)
      (yt : Sp e.O ⟶ V.X) (c : ((L i).pull V.j).ι), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j →
      ⊤ ≤ yt ⁻¹ᵁ (L i).U (c PUnit.unit) →
      (m : ℝ) * (A i).lg v e y =
        Real.log (e.w (valAt z (V.φ (genAt (A i).D (below y.1) ^ m) * (r i c : V.G.functionField))))) ∧
    (∀ a (z : V.G), V.j z ∈ U a → ∀ k l, RegAt z ((H a * ((T (V.π z)).map V.φ)⁻¹) k l)) ∧
    ∀ (v : HeightOneSpectrum (𝓞 F)), resP v = p → ∀ (e : Ext v) (y : AlgPt Y), below y.1 ∈ W →
      ∀ (z : Sp (AlgebraicClosure F) ⟶ V.G) (yt : Sp e.O ⟶ V.X), z ≫ V.π = y.1 → spMap e.O.subtype ≫ yt = z ≫ V.j →
      ∃ ν : ℕ → ℝ, (∀ k, k ≤ g → 0 < ν k) ∧
        (∀ i : Fin g, (A i).lg v e y = Real.log (e.w (valAt y.1 (genAt (A i).D (below y.1) * d (below y.1) i))) +
          Real.log (ν ((i : ℕ) + 1)) - Real.log (ν (i : ℕ))) ∧
        ∀ a, ⊤ ≤ yt ⁻¹ᵁ U a →
          (∀ (k : ℕ) (hk : k ≤ g) (σ : Fin k → Fin (g + g)), e.w (minorAt (valMat V (H a) (T (below y.1)) z) k hk σ) ≤ ν k) ∧
          (∀ (k : ℕ) (hk : k ≤ g), ∃ σ : Fin k → Fin (g + g), e.w (minorAt (valMat V (H a) (T (below y.1)) z) k hk σ) = ν k) ∧
          (∀ u u' : Fin g → AlgebraicClosure F, (∀ r, e.w ((Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u) r) ≤ 1) →
            (∀ r, e.w ((Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u') r) ≤ 1) →
            e.w (dotProduct (Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u)
              (Matrix.mulVec (J.map (Int.castRingHom (AlgebraicClosure F))) (Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u'))) < 1) ∧
          ∀ b, ⊤ ≤ yt ⁻¹ᵁ U b → ∀ u : Fin g → AlgebraicClosure F,
            (∀ r, e.w ((Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u) r) ≤ 1) →
            ∀ r, e.w ((Matrix.mulVec (valMat V (H b) (T (below y.1)) z) u) r - (Matrix.mulVec (valMat V (H a) (T (below y.1)) z) u) r) < 1
abbrev Idx {V : Cover Y} (ι : Type) {g : ℕ} (L : Fin g → LB V.X) : Type :=
  ι × (∀ k : ℕ, Fin k → Fin (g + g)) × (∀ i, (L i).ι)
def frames {V : Cover Y} {g : ℕ} {L : Fin g → LB V.X} (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ)
    (jj : ∀ i, (L i).ι) : Fin g → V.G.functionFieldˣ :=
  fun i => r i (fun _ => jj i)
def chartSet (V : Cover Y) {ι : Type} {g : ℕ} (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (L : Fin g → LB V.X) (m : ℕ) (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ) (q : Idx ι L) : Set V.X :=
  {x | x ∈ U q.1 ∧ (∀ i, x ∈ (L i).U (q.2.2 i)) ∧
    ∀ (k : ℕ) (hk : k ≤ g), UnitAt x ((toG V).symm (nmin V (H q.1) (frames r q.2.2) m k hk (q.2.1 k)))}
theorem isOpen_chartSet (V : Cover Y) {ι : Type} {g : ℕ} (U : ι → V.X.Opens)
    (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField) (L : Fin g → LB V.X) (m : ℕ)
    (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ) (q : Idx ι L) : IsOpen (chartSet V U H L m r q) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨h1, h2, h3⟩ := hx
  choose N hN hN' using fun k : Fin (g + 1) => (h3 k (Nat.lt_succ_iff.1 k.2)).exists_nhds
  refine ⟨(U q.1 : Set V.X) ∩ (⋂ i, ((L i).U (q.2.2 i) : Set V.X)) ∩ ⋂ k, (N k : Set V.X), ?_, ?_, ?_⟩
  · rintro y ⟨⟨hy1, hy2⟩, hy3⟩
    refine ⟨hy1, fun i => Set.mem_iInter.1 hy2 i, fun k hk => ?_⟩
    exact hN' ⟨k, Nat.lt_succ_of_le hk⟩ y (Set.mem_iInter.1 hy3 _)
  · exact ((U q.1).isOpen.inter (isOpen_iInter_of_finite fun i => ((L i).U _).isOpen)).inter
      (isOpen_iInter_of_finite fun k => (N k).isOpen)
  · exact ⟨⟨h1, Set.mem_iInter.2 h2⟩, Set.mem_iInter.2 fun k => hN k⟩
def chartOpen (V : Cover Y) {ι : Type} {g : ℕ} (U : ι → V.X.Opens) (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (L : Fin g → LB V.X) (m : ℕ) (r : ∀ i, ((L i).pull V.j).ι → V.G.functionFieldˣ) (q : Idx ι L) : V.X.Opens :=
  ⟨chartSet V U H L m r q, isOpen_chartSet V U H L m r q⟩
def chartU (V : Cover Y) {ι : Type} {g : ℕ} (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    {L : Fin g → LB V.X} (q : Idx ι L) : Matrix (Fin (g + g)) (Fin g) V.X.functionField :=
  (cramerCol (H q.1) q.2.1).map (toG V).symm
def chartM (V : Cover Y) {ι : Type} {g : ℕ} (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    (J : Matrix (Fin (g + g)) (Fin (g + g)) ℤ) {L : Fin g → LB V.X} (q : Idx ι L) :
    Matrix (Fin (g + g)) (Fin (g + g)) V.X.functionField :=
  fullFrame (chartU V H q) (J.map (Int.castRingHom _)) (leftInv (chartU V H q) (q.2.1 g))
def chartC (V : Cover Y) {ι : Type} {g : ℕ} (H : ι → Matrix (Fin (g + g)) (Fin g) V.G.functionField)
    {L : Fin g → LB V.X} (q : Idx ι L) (k : Fin g) : V.G.functionFieldˣ :=
  if h : minorAt (H q.1) ((k : ℕ) + 1) k.2 (q.2.1 ((k : ℕ) + 1)) / minorAt (H q.1) k k.2.le (q.2.1 k) ≠ 0 then
    Units.mk0 _ h else 1
end GlobalTheory.WholeFlag.GlueProof


