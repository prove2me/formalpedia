-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.z_of_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T11:59:47.215852+00:00
-- url     : https://prove2.me/submissions/950d791e-b58a-49dd-8967-0bdc25d0fee8

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_c3.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Hf_conj
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
namespace ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
private theorem Hf_im_eq_zero_of_mem_IR_of_isSplit (hI : IsSplit P I) {x y : Vsp X.dim} (hx : x ∈ IR I) (hy : y ∈ IR I) :
    (Hf x y).im = 0 := by
  have hadd : ∀ a b c : Vsp X.dim, (Hf (a + b) c).im = (Hf a c).im + (Hf b c).im := by
    intro a b c
    simp [Hf, add_mul, Finset.sum_add_distrib]
  have hsmul : ∀ (r : ℝ) (a c : Vsp X.dim), (Hf (r • a) c).im = r * (Hf a c).im := by
    intro r a c
    simp [Hf, Finset.mul_sum, mul_assoc]
  have hzero : ∀ c : Vsp X.dim, (Hf 0 c).im = 0 := by
    intro c
    simp [Hf]
  have step1 : ∀ w ∈ I, ∀ v ∈ IR I, (Hf v w).im = 0 := by
    intro w hw v hv
    change v ∈ Submodule.span ℝ (I : Set (Vsp X.dim)) at hv
    induction hv using Submodule.span_induction with
    | mem a ha => exact hI.iso a ha w hw
    | zero => exact hzero w
    | add a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
    | smul r a _ ha => rw [hsmul, ha, mul_zero]
  have step2 : (Hf y x).im = 0 := by
    change y ∈ Submodule.span ℝ (I : Set (Vsp X.dim)) at hy
    induction hy using Submodule.span_induction with
    | mem a ha => rw [Hf_conj, Complex.conj_im, step1 a ha x hx, neg_zero]
    | zero => exact hzero x
    | add a b _ _ ha hb => rw [hadd, ha, hb, add_zero]
    | smul r a _ ha => rw [hsmul, ha, mul_zero]
  rw [Hf_conj, Complex.conj_im, step2, neg_zero]
end ZM
end
end ReciprocityTheory.ChartRestriction.G.I2
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField MeasureTheory Col
noncomputable section
variable {E : Type} [Field E] [NumberField E]
open ReciprocityTheory.ChartRestriction.G.I2.ZM
variable [IsCMField E] {X : PT E} {DF : ℕ} {P : Par X DF} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.ZM
theorem _root_.solution (hI : IsSplit P I) (k : Fin (dK (IR I))) {b : Vsp X.dim} (hb : b ∈ IR I) :
    z (IR I) k b = ((inner ℝ (e (IR I) k) b : ℝ) : ℂ) := by
  have hek : e (IR I) k ∈ IR I := (ob (IR I) k).2
  apply Complex.ext
  · rw [Complex.ofReal_re]
    simp [z, Hf, real_inner_eq_re_inner, PiLp.inner_apply, Complex.mul_re, mul_comm]
  · rw [Complex.ofReal_im]
    exact Hf_im_eq_zero_of_mem_IR_of_isSplit hI hb hek
end ReciprocityTheory.ChartRestriction.G.I2.ZM
