-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.ZM.sum_im_coord_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:05:24.865145+00:00
-- url     : https://prove2.me/submissions/bad16616-4cd5-4e58-98a5-c0eb961b01ae

import Definitions.hex_c7.hex_d0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddRealSpan
import Definitions.hex_66.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ZeroModeAddLattice
import Theorems.hex_31.hex_52.Thm_ReciprocityTheory_ChartRestriction_G_I2_ZM_z_of_K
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
private theorem Hf_real_combination_left_im {κ : Type} [Fintype κ] (γ : Vsp X.dim) (r : κ → ℝ) (w : κ → Vsp X.dim) :
    (Hf (∑ k, r k • w k) γ).im = ∑ k, r k * (Hf (w k) γ).im := by
  simp [Hf, Complex.im_sum, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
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
theorem _root_.solution (hI : IsSplit P I) (γ : Vsp X.dim) {b : Vsp X.dim} (hb : b ∈ IR I) :
    ∑ k, ((z (IR I) k γ).im : ℂ) * z (IR I) k b = ((Hf γ b).im : ℂ) := by
  have hexp : b = ∑ k, (inner ℝ (e (IR I) k) b) • e (IR I) k := by
    have h := congrArg Subtype.val ((ob (IR I)).sum_repr' ⟨b, hb⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner] at h
    exact h.symm
  have hR : ∑ k, (z (IR I) k γ).im * inner ℝ (e (IR I) k) b = (Hf γ b).im := by
    have h1 : (Hf γ b).im = -(Hf b γ).im := by
      rw [Hf_conj γ b, Complex.conj_im, neg_neg]
    rw [h1]
    conv_rhs => rw [hexp]
    rw [Hf_real_combination_left_im, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    have h2 : (Hf (e (IR I) k) γ).im = -(z (IR I) k γ).im := by
      simp only [z]
      rw [Hf_conj (e (IR I) k) γ, Complex.conj_im, neg_neg]
    rw [h2]
    ring
  simp_rw [z_of_K hI _ hb]
  exact_mod_cast hR
end ReciprocityTheory.ChartRestriction.G.I2.ZM
