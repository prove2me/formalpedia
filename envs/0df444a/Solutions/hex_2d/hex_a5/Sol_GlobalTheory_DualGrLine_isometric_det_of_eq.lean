-- Prove2me | solution 1 for GlobalTheory.DualGrLine.isometric_det_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T19:26:55.436488+00:00
-- url     : https://prove2.me/submissions/38510b80-eb37-4776-8746-eca6f3913e52

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_5f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnnSeqShortExact
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_21.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometric
import Definitions.hex_49.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualFlagGradedIsometric
import Theorems.hex_7a.hex_d4.Thm_GlobalTheory_HermLB_Isometric_refl
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_7d.hex_23.Thm_GlobalTheory_Vert_VertDiv_IsIsom_refl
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Matrix GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
open GlobalTheory GlobalTheory.DualGrLine
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
variable {F E : X.Modules} (ι : F ⟶ E) [Epi (dualMap ι)]
variable {ι}
namespace GlobalTheory.DualGrLine
theorem _root_.solution {G : X.Modules} {n : ℕ} {g g' : VMetric p G n} (hg : g.IsCInf)
    (hg' : g'.IsCInf) (e : g = g') : (VMetric.det hg).Isometric (VMetric.det hg') := by
  subst e
  exact HermLB.Isometric.refl _
end GlobalTheory.DualGrLine
