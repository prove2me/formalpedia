-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms.cmHost_bar_halfIntegerGenerator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:58:39.047247+00:00
-- url     : https://prove2.me/submissions/f151a965-c9db-49bb-bb1e-1623c30db26a

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_65.hex_98.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CMCurveHermitianForms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
theorem _root_.solution (H : Host E) : H.bar H.w0 = 1 - H.w0 := by
  have hr : H.bar H.rt = -H.rt := by
    have h2 : (H.bar H.rt) ^ 2 = H.rt ^ 2 := by rw [← map_pow, H.rt_sq]; simp
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exfalso
      obtain ⟨φ⟩ : Nonempty (E →+* ℂ) := inferInstance
      have h3 := IsCMField.complexEmbedding_complexConj E φ (H.rt : E)
      rw [← H.bar_eq, h] at h3
      have him : (φ (H.rt : E)).im = 0 := Complex.conj_eq_iff_im.1 h3.symm
      have h4 : (φ (H.rt : E)) ^ 2 = -(H.d : ℂ) := by
        have := congrArg (fun a : 𝓞 E => φ (a : E)) H.rt_sq
        simpa using this
      have h5 := congrArg Complex.re h4
      have hd : (0 : ℝ) < H.d := by exact_mod_cast H.d_prime.pos
      simp [sq, him] at h5
      nlinarith [mul_self_nonneg (φ (H.rt : E)).re]
    · exact h
  have h2 : (2 : 𝓞 E) * H.bar H.w0 = 1 - H.rt := by
    have := congrArg H.bar H.two_weight_eq_one_add_root
    simpa [hr, sub_eq_add_neg, map_ofNat] using this
  have : (2 : 𝓞 E) * (H.bar H.w0 - (1 - H.w0)) = 0 := by linear_combination h2 + H.two_weight_eq_one_add_root
  exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left two_ne_zero)
end GlobalTheory.IndefiniteRowSideFullHecke.CMCurveHermitianForms
