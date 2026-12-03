-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.FD.Data.unipotent_transform_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:28:07.245225+00:00
-- url     : https://prove2.me/submissions/ed31da55-726f-41a6-92f6-5cb14f2d8aa5

import Definitions.hex_5e.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_MajPos
import Definitions.hex_9b.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_UnipotentOnHyperbolicComplement
import Theorems.hex_6f.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_FD_hC_sub_right
import Theorems.hex_25.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hyperbolic_coeff_b_apply
import Theorems.hex_34.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_mulVec_formula
import Theorems.hex_fe.hex_67.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_hsym
import Theorems.hex_98.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_spec
import Theorems.hex_65.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_orthogonal_e
import Theorems.hex_78.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_FD_Data_unipotent_shift_self_pairing
import Theorems.hex_1d.hex_06.Thm_ReciprocityTheory_ChartRestriction_G_FD_hC_add_left
import Theorems.hex_b1.hex_56.Thm_ReciprocityTheory_ChartRestriction_G_FD_hC_smul_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable section
section herm
variable {r : ℕ} (τ : E →+* ℂ) (G : Matrix (Fin r) (Fin r) E)
private lemma hermC_sub_left_section (u u' v : Fin r → ℂ) :
    hermC τ G (u - u') v = hermC τ G u v - hermC τ G u' v := by
  simp only [hermC, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
private lemma hermC_add_right_section (u v v' : Fin r → ℂ) :
    hermC τ G u (v + v') = hermC τ G u v + hermC τ G u v' := by
  simp only [hermC, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
private lemma hermC_smul_right_section (c : ℂ) (u v : Fin r → ℂ) :
    hermC τ G u (c • v) = conj c * hermC τ G u v := by
  simp only [hermC, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring
end herm
namespace Data
variable {r : ℕ} (X : Data E r)
section perTau
variable (x : Frame X.Ψ r) (τ : X.Ψ) (e : Fin r → ℂ) (δ : (Fin r → ℂ) →ₗ[ℂ] ℂ)
variable {x τ e}
variable (hx : x ∈ X.dom) (he : hermC τ.1 X.Gm e e = 0) (hq : X.d2q x τ e ≠ 0)
include hx he hq
end perTau
end Data
end
end ReciprocityTheory.ChartRestriction.G.FD
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open NumberField Complex
open scoped ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
noncomputable section
open ReciprocityTheory.ChartRestriction.G.FD.Data
variable {r : ℕ} (X : Data E r)
variable (x : Frame X.Ψ r) (τ : X.Ψ) (e : Fin r → ℂ) (δ : (Fin r → ℂ) →ₗ[ℂ] ℂ)
variable {x τ e}
variable (hx : x ∈ X.dom) (he : hermC τ.1 X.Gm e e = 0) (hq : X.d2q x τ e ≠ 0)
include hx he hq
namespace ReciprocityTheory.ChartRestriction.G.FD.Data
theorem _root_.solution (hqr : conj (X.d2q x τ e) = X.d2q x τ e) (u w : Fin r → ℂ) :
    hermC τ.1 X.Gm (Matrix.mulVec (X.d2n x τ e δ) u) (Matrix.mulVec (X.d2n x τ e δ) w) =
      hermC τ.1 X.Gm u w := by
  have hb : ∀ v, hermC τ.1 X.Gm v e = X.d2q x τ e * X.d2b x τ e v := by
    intro v
    rw [hyperbolic_coeff_b_apply, ← mul_assoc, mul_inv_cancel₀ hq, one_mul]
  have hz : ∀ v, hermC τ.1 X.Gm v (X.d2z x τ e δ) = X.d2q x τ e * δ (X.d2pi x τ e v) :=
    X.unipotent_shift_spec δ hx he hq
  have hze : hermC τ.1 X.Gm (X.d2z x τ e δ) e = 0 := X.unipotent_shift_orthogonal_e δ hx he hq
  have hez : hermC τ.1 X.Gm e (X.d2z x τ e δ) = 0 := by
    rw [X.hsym, hze, map_zero]
  have hew : ∀ v, hermC τ.1 X.Gm e v = X.d2q x τ e * conj (X.d2b x τ e v) := by
    intro v
    rw [X.hsym, hb, map_mul, hqr]
  have hzw : ∀ v, hermC τ.1 X.Gm (X.d2z x τ e δ) v =
      X.d2q x τ e * conj (δ (X.d2pi x τ e v)) := by
    intro v
    rw [X.hsym, hz, map_mul, hqr]
  have hzz := X.unipotent_shift_self_pairing δ hx he hq
  have hδ : conj (δ (X.d2z x τ e δ)) = δ (X.d2z x τ e δ) := by
    have h1 := X.hsym (τ := τ) (X.d2z x τ e δ) (X.d2z x τ e δ)
    rw [hzz, map_mul, hqr] at h1
    exact (mul_left_cancel₀ hq h1).symm
  rw [unipotent_mulVec_formula, unipotent_mulVec_formula]
  simp only [hC_add_left, hermC_sub_left_section, hC_smul_left, hermC_add_right_section, hC_sub_right,
    hermC_smul_right_section]
  simp only [he, hze, hez, hzz]
  simp only [hb, hz, hew, hzw]
  simp only [map_sub, map_mul, map_div₀, hδ, map_ofNat]
  ring
end ReciprocityTheory.ChartRestriction.G.FD.Data
