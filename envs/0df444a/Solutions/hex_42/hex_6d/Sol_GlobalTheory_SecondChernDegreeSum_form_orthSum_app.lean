-- Prove2me | solution 1 for GlobalTheory.SecondChernDegreeSum.form_orthSum_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:50:59.038872+00:00
-- url     : https://prove2.me/submissions/a0145512-fd0f-4b43-90e4-e009e8c72474

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_61.hex_80.Thm_GlobalTheory_VMetric_isOrthSum_orthSum
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.SecondChernDegreeSum
open Limits VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
variable {E₁ E₂ : X.Modules} {r s : ℕ} (g₁ : VMetric p E₁ r) (g₂ : VMetric p E₂ s)
namespace GlobalTheory.SecondChernDegreeSum
theorem _root_.solution {A B : X.Modules} (α : A ⟶ E₁ ⊞ E₂) (β : B ⟶ E₁ ⊞ E₂) (σ : k →+* ℂ)
    (U : X.Opens) (a : Γ(A, U)) (b : Γ(B, U)) (y : CxPts p σ) (hy : y ∈ ptsIn p σ U) :
    ((g₁.orthSum g₂).met σ).form (α.app U a) (β.app U b) y =
      (g₁.met σ).form ((α ≫ biprod.fst).app U a) ((β ≫ biprod.fst).app U b) y +
      (g₂.met σ).form ((α ≫ biprod.snd).app U a) ((β ≫ biprod.snd).app U b) y :=
  isOrthSum_orthSum g₁ g₂ σ U _ _ y hy
end GlobalTheory.SecondChernDegreeSum
