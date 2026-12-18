-- Prove2me | Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:51:07.153896+00:00
-- url     : https://prove2.me/theorems/17e02d99-ef61-562b-b0ea-6d2ebfb549d7
-- title:
--   Flag Bundle Metric Setup
-- statement:
--   Definitions and structural lemmas for Flag Bundle Metric Setup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleMetricSetup.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_52.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ChernDegreePoint_f11e9be2d82b1ae3
import Definitions.hex_2a.hex_21.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSmoothHermitianMetricProjectiveVariety
import Definitions.hex_0c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithIntersectionFormExists
import Definitions.hex_16.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectionSurjective
import Definitions.hex_33.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleProjectiveOverBase
import Definitions.hex_40.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KrullDimSmoothSurjectiveTotal
import Definitions.hex_eb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsAfterBaseChange
import Definitions.hex_3f.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodMetricChernIntegralEval
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Definitions.hex_0a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleSmoothRelativeDimensionStatement
import Definitions.hex_e1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyGenericFibreStatement
import Definitions.hex_90.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedFrameMatrixStatement
import Definitions.hex_8a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransitionStatement
import Definitions.hex_7f.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParahoricActionPreservesAdaptedFrameStatement
import Definitions.hex_75.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameBaseChangeFieldPointStatement
import Definitions.hex_0f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundleStatement
import Definitions.hex_9c.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyEmbedsComplexStatement
import Definitions.hex_1c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleGeometricallyConnectedStatement
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_41.hex_ed.Thm_GlobalTheory_FlagBundle_Fr_det_ne
import Theorems.hex_aa.hex_1f.Thm_GlobalTheory_FlagBundle_Mat_inv_mul
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_64.hex_59.Thm_GlobalTheory_KS_InvHom_inv_mul
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_2d.hex_d5.Thm_GlobalTheory_T_adapted_frame_parahoric_transition
import Theorems.hex_86.hex_fe.Thm_GlobalTheory_T_exists_local_adapted_frame_matrix
import Theorems.hex_73.hex_8d.Thm_GlobalTheory_T_parahoric_action_preserves_adapted_frame
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_c1.hex_76.Thm_ReciprocityTheory_L2DbarEstimates_Y_ExponentialProfileBounds_det_ne
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
open MvPolynomial GlobalTheory.CovTop GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
namespace GlobalTheory.FlagOverField
section Point
open MeasureTheory GlobalTheory.CxPts GlobalTheory.ChartGlue GlobalTheory.GoodMetric
open ReciprocityTheory.L2DbarEstimates (V)
end Point
open GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.Cartier GlobalTheory.ZH GlobalTheory.GoodMetric
open GlobalTheory.Twist (resM resM_self)
variable {F : Type} [Field F]
variable {Y : Var F} {ι : Type} [Fintype ι] {r : ι → ℕ} {E : ι → (Sp F).Modules} {e : ∀ a, Fin (r a) → Γ(E a, ⊤)}
  {fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)}
def adFr (hE : ∀ a, IsVB (E a) (r a)) (he : ∀ a, IsFrame (e a)) : Fr (ratOf Y) r r where
  S y := {A | AdFrame e fl y A}
  loc y := by
    obtain ⟨U, A, hy, hA⟩ := GlobalTheory.T.exists_local_adapted_frame_matrix F Y ι r E e fl hE he y
    have hd := (GlobalTheory.T.adapted_frame_parahoric_transition F Y ι r E e fl hE he y A (hA y hy)).1.det_ne
    refine ⟨U, A, hy, hd, fun z hz A' => ⟨(GlobalTheory.T.adapted_frame_parahoric_transition F Y ι r E e fl hE he z A (hA z hz)).2 A', fun h => ?_⟩⟩
    have := GlobalTheory.T.parahoric_action_preserves_adapted_frame F Y ι r E e fl hE he z A _ (hA z hz) h
    rwa [mul_assoc, Mat.inv_mul hd, mul_one] at this
end GlobalTheory.FlagOverField
namespace GlobalTheory.FibreProj
open GlobalTheory.VB GlobalTheory.ProjVar GlobalTheory.GoodMetric GlobalTheory.FlagBaseChange GlobalTheory.CechPic GlobalTheory.Cartier
end GlobalTheory.FibreProj


