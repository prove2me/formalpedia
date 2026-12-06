-- Prove2me | solution 1 for GlobalTheory.CurveDens.cosRatio_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:24:49.409532+00:00
-- url     : https://prove2.me/submissions/457c4dde-ea39-4326-a85c-86a815305414

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_af.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousCosSqAngleFunction
import Theorems.hex_d7.hex_03.Thm_GlobalTheory_CurveDens_form_smul_smul
import Theorems.hex_f5.hex_9b.Thm_GlobalTheory_CurveDens_frameImg_pos
import Theorems.hex_f6.hex_63.Thm_GlobalTheory_CurveDens_resM_app_eq_smul
import Theorems.hex_70.hex_56.Thm_GlobalTheory_Met_form_resM
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open GlobalTheory.Twist (resM resM_resM)
open GlobalTheory GlobalTheory.CurveDens
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
  {V L L' : X.Modules} {r : ℕ} (h : Met p σ V r)
namespace GlobalTheory.CurveDens
theorem _root_.solution {l : L ⟶ V} {l' : L' ⟶ V} (hl : IsSubbundle l) (hl' : IsSubbundle l')
    (hL : IsVB L 1) (hL' : IsVB L' 1) (c : Chart L 1) (c' : Chart L' 1) {U : X.Opens}
    (s : Γ(L, U)) (s' : Γ(L', U)) {y : CxPts p σ} (hy : y ∈ ptsIn p σ U)
    (hc : y ∈ ptsIn p σ c.U) (hc' : y ∈ ptsIn p σ c'.U) :
    ‖h.form (l'.app U s') (l.app U s) y‖ ^ 2 = cosRatio h l l' c c' y *
      (h.form (l.app U s) (l.app U s) y).re * (h.form (l'.app U s') (l'.app U s') y).re := by
  have hyW : y ∈ ptsIn p σ (c.U ⊓ c'.U) := mem_ptsIn_inf.2 ⟨hc, hc'⟩
  have hyT : y ∈ ptsIn p σ (U ⊓ (c.U ⊓ c'.U)) := mem_ptsIn_inf.2 ⟨hy, hyW⟩
  obtain ⟨f, hf⟩ := resM_app_eq_smul l c (inf_le_left : c.U ⊓ c'.U ≤ c.U)
    (inf_le_right : U ⊓ (c.U ⊓ c'.U) ≤ _) inf_le_left s
  obtain ⟨g, hg⟩ := resM_app_eq_smul l' c' (inf_le_right : c.U ⊓ c'.U ≤ c'.U)
    (inf_le_right : U ⊓ (c.U ⊓ c'.U) ≤ _) inf_le_left s'
  have pos := frameImg_pos h hl hL c (inf_le_left : c.U ⊓ c'.U ≤ c.U) hyW hc
  have pos' := frameImg_pos h hl' hL' c' (inf_le_right : c.U ⊓ c'.U ≤ c'.U) hyW hc'
  rw [cosRatio]
  set u := frameImg l c (inf_le_left : c.U ⊓ c'.U ≤ c.U)
  set u' := frameImg l' c' (inf_le_right : c.U ⊓ c'.U ≤ c'.U)
  have e₁ : h.form (l'.app U s') (l.app U s) y =
      ev p σ _ g y * starRingEnd ℂ (ev p σ _ f y) * h.form u' u y := by
    rw [← h.form_resM _ _ (inf_le_left : U ⊓ (c.U ⊓ c'.U) ≤ U) hyT, hf, hg, form_smul_smul,
      h.form_resM _ _ _ hyT]
  have e₂ : h.form (l.app U s) (l.app U s) y =
      ev p σ _ f y * starRingEnd ℂ (ev p σ _ f y) * h.form u u y := by
    rw [← h.form_resM _ _ (inf_le_left : U ⊓ (c.U ⊓ c'.U) ≤ U) hyT, hf, form_smul_smul,
      h.form_resM _ _ _ hyT]
  have e₃ : h.form (l'.app U s') (l'.app U s') y =
      ev p σ _ g y * starRingEnd ℂ (ev p σ _ g y) * h.form u' u' y := by
    rw [← h.form_resM _ _ (inf_le_left : U ⊓ (c.U ⊓ c'.U) ≤ U) hyT, hg, form_smul_smul,
      h.form_resM _ _ _ hyT]
  rw [e₁, e₂, e₃, Complex.mul_conj, Complex.mul_conj, Complex.re_ofReal_mul,
    Complex.re_ofReal_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]
  field_simp
end GlobalTheory.CurveDens
