-- Prove2me | solution 1 for GlobalTheory.FlagOverField.exists_interPoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-17T23:28:26.039849+00:00
-- url     : https://prove2.me/submissions/9948a164-657f-4823-b1dc-8b6377c8cda4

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
import Definitions.hex_17.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleMetricSetup
import Theorems.hex_9d.hex_3c.Thm_GlobalTheory_FlagOverField_chernIntegral_point
import Theorems.hex_c5.hex_d9.Thm_GlobalTheory_FlagOverField_exists_isHom_toPt
import Theorems.hex_60.hex_a9.Thm_GlobalTheory_FlagOverField_refines_adFr
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_41.hex_45.Thm_GlobalTheory_FlagQ_exists_isHom_toPt
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ab.hex_1d.Thm_GlobalTheory_GoodMetric_PointChern_chernIntegral_point
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_ab.hex_e8.Thm_GlobalTheory_Published_GoodChernWeil_flag
import Theorems.hex_ca.hex_0e.Thm_GlobalTheory_T_exists_root_divisors_of_frame_bundle
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
open GlobalTheory GlobalTheory.FlagOverField
open GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.Cartier GlobalTheory.ZH GlobalTheory.GoodMetric
open GlobalTheory.Twist (resM resM_self)
variable {F : Type} [Field F]
variable {Y : Var F} {ι : Type} [Fintype ι] {r : ι → ℕ} {E : ι → (Sp F).Modules} {e : ∀ a, Fin (r a) → Γ(E a, ⊤)}
  {fl : ∀ a, Vert.Flag ((Scheme.Modules.pullback Y.str).obj (E a)) (r a)}
namespace GlobalTheory.FlagOverField
theorem _root_.solution (hG : GoodChernWeil) (σ : F →+* ℂ) (hE : ∀ a, IsVB (E a) (r a))
    (hF : IsFlagBundle Y.str E r fl) : ∃ gr : Root r → Y.Dv,
      (∀ x, toPic (gr x) = GlobalTheory.CechPic.cls ((fl x.1).root x.2) ((fl x.1).isLB_root x.2)) ∧
      ∀ (Q : MvPolynomial (Root r) ℝ) (c : ℝ), antisymm Q = c • rootDiscr r → Y.interPoly gr Q = c := by
  have hfr (a : ι) : ∃ e : Fin (r a) → Γ(E a, ⊤), IsFrame e := by
    obtain ⟨U, e, hx, he⟩ := hE a (IsLocalRing.closedPoint F)
    obtain rfl : U = ⊤ := eq_top_iff.2 fun y _ =>
      Subsingleton.elim (α := PrimeSpectrum F) (IsLocalRing.closedPoint F) y ▸ hx
    exact ⟨e, he⟩
  choose e he using hfr
  obtain ⟨φ, hφ⟩ := exists_isHom_toPt Y
  obtain ⟨gr, h₁, h₂⟩ := GlobalTheory.T.exists_root_divisors_of_frame_bundle F Y ι r E e fl hE he (adFr hE he) fun _ _ => Iff.rfl
  refine ⟨gr, h₁, fun Q c hQ => ?_⟩
  obtain ⟨H, hH, hg, hT⟩ := chernIntegral_point σ (proj F 0) (triv F r) rfl
  have := hG.flag (refines_adFr hE he hF φ hφ) h₂ hH hg (Q := Q) (R := C c)
    (by rw [hQ, algHom_C, algebraMap_eq, C_mul'])
  rw [hT _ _ this, eval_C]
end GlobalTheory.FlagOverField
