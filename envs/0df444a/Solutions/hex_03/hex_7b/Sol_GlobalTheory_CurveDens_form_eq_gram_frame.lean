-- Prove2me | solution 1 for GlobalTheory.CurveDens.form_eq_gram_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:21:13.30153+00:00
-- url     : https://prove2.me/submissions/67e4b0ac-6f22-4696-a24a-01c6d175a8c2

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_47.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarFormSubLogMetricLeStatement
import Definitions.hex_88.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarQuotientFormBound
import Theorems.hex_cf.hex_d2.Thm_GlobalTheory_Adelic_projSys_form_eq
import Theorems.hex_11.hex_d4.Thm_GlobalTheory_Met_IsConj_form_eq
import Theorems.hex_21.hex_d3.Thm_GlobalTheory_Met_form_eq
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurveDens
open GlobalTheory.VBExt (AdaptedChart)
open GlobalTheory.Twist (resM app_resM)
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {S : ShortComplex X.Modules}
namespace GlobalTheory.CurveDens
theorem _root_.solution {r s : ℕ} (h : Met p σ S.X₂ (r + s)) (hS : S.ShortExact)
    (a : AdaptedChart S r s) {V : X.Opens} (u w : Γ(S.X₂, V)) {x : CxPts p σ}
    (hx : x ∈ ptsIn p σ a.U) (hV : x ∈ ptsIn p σ V) :
    h.form u w x = HermFrame.form (h.gram a.frame x)
      (fun i => (a.mid hS).crd p σ u x (finSumFinEquiv i))
      (fun i => (a.mid hS).crd p σ w x (finSumFinEquiv i)) := by
  rw [h.form_eq (a.mid hS) hx u w hV, Met.gram_frame h hS a hx, form_eq_sum, form_eq_sum,
    ← finSumFinEquiv.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finSumFinEquiv.sum_comp]
  rfl
end GlobalTheory.CurveDens
