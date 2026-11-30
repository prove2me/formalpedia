-- Prove2me | solution 1 for GlobalTheory.PeriodTorus.commute_of_im
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T03:31:22.950778+00:00
-- url     : https://prove2.me/submissions/0b533e1b-767e-42da-950c-1a133f5ab4b7

import Mathlib
import Definitions.hex_1b.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_TorusSections_IsTorusOf
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_55.hex_d3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_IsOrth
import Definitions.hex_ba.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_TorusAtExistsOfParts
import Definitions.hex_68.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ConjEqNegOfSqEqNegNat
import Definitions.hex_2d.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsTorusOfPeriodHermitian
import Theorems.hex_fb.hex_16.Thm_GlobalTheory_PeriodTorus_hermForm_add_left
import Theorems.hex_34.hex_ed.Thm_GlobalTheory_PeriodTorus_hermForm_add_right
import Theorems.hex_9f.hex_52.Thm_GlobalTheory_PeriodTorus_hermForm_smul_left
import Theorems.hex_96.hex_41.Thm_GlobalTheory_PeriodTorus_hermForm_smul_right
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.PeriodTorus
open Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {g : ℕ}
namespace GlobalTheory.PeriodTorus
theorem _root_.solution (Hm : Matrix (Fin g) (Fin g) ℂ) (d : Fin g → ℂ) (s : Set (Fin g → ℂ))
    (hs : Submodule.span ℝ s = ⊤)
    (h : ∀ x ∈ s, ∀ y ∈ s, (hermForm Hm (fun k => d k * x k) y).im =
      (hermForm Hm x (fun k => conj (d k) * y k)).im) :
    Commute Hm (diagonal d) := by
  have hsm (r : ℝ) (x : Fin g → ℂ) : r • x = (r : ℂ) • x := by ext; simp
  have e1 (d x y : Fin g → ℂ) : (fun k => d k * (x + y) k) = (fun k => d k * x k) + fun k => d k * y k := by
    ext; simp [mul_add]
  have e2 (d : Fin g → ℂ) (c : ℂ) (x : Fin g → ℂ) : (fun k => d k * (c • x) k) = c • fun k => d k * x k := by
    ext; simp [mul_left_comm]
  have h1 : ∀ x ∈ s, ∀ y, (hermForm Hm (fun k => d k * x k) y).im =
      (hermForm Hm x (fun k => conj (d k) * y k)).im := by
    intro x hx y
    have hy : y ∈ Submodule.span ℝ s := hs ▸ Submodule.mem_top
    induction hy using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp [hermForm, dotProduct, mulVec]
    | add y z _ _ hy hz =>
      rw [e1 (fun k => conj (d k)), hermForm_add_right, hermForm_add_right, Complex.add_im, Complex.add_im, hy, hz]
    | smul r y _ hy =>
      rw [hsm, e2 (fun k => conj (d k)), hermForm_smul_right, hermForm_smul_right, Complex.conj_ofReal,
        Complex.im_ofReal_mul, Complex.im_ofReal_mul, hy]
  have h2 : ∀ x y, (hermForm Hm (fun k => d k * x k) y).im =
      (hermForm Hm x (fun k => conj (d k) * y k)).im := by
    intro x y
    have hx : x ∈ Submodule.span ℝ s := hs ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem x hx => exact h1 x hx y
    | zero => simp [hermForm]
    | add x z _ _ hx hz =>
      rw [e1, hermForm_add_left, hermForm_add_left, Complex.add_im, Complex.add_im, hx, hz]
    | smul r x _ hx =>
      rw [hsm, e2, hermForm_smul_left, hermForm_smul_left, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hx]
  have h3 : ∀ x y, hermForm Hm (fun k => d k * x k) y = hermForm Hm x (fun k => conj (d k) * y k) := by
    intro x y
    refine Complex.ext ?_ (h2 x y)
    have := h2 (Complex.I • x) y
    rw [e2, hermForm_smul_left, hermForm_smul_left] at this
    simpa using this
  ext a b
  have := h3 (Pi.single a 1) (Pi.single b 1)
  simp only [hermForm, dotProduct, mulVec, Pi.star_apply, Pi.single_apply] at this
  simp only [mul_diagonal, diagonal_mul]
  simpa [apply_ite, mul_comm, eq_comm] using this
end GlobalTheory.PeriodTorus
