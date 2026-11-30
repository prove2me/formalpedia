-- Prove2me | solution 1 for Formalism.L2.Th1.F.Hk1.row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:00:31.47825+00:00
-- url     : https://prove2.me/submissions/a1e5274a-52c4-451a-8c02-b5c1b2343124

import Definitions.hex_10.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HkRowIntegral
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Theorems.hex_5a.hex_df.Thm_Formalism_L2_Th1_F_Hk1_vert_row

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open MeasureTheory Filter Topology
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.F
open Formalism.L2.Th1.F.Hk1
namespace Formalism.L2.Th1.F.Hk1
theorem _root_.solution (τ : ℂ) (s : ℝ) (n : ℤ) (hτ : τ.im ≠ 0) (hs : 0 ≤ s) (hn : n ≠ 0) :
    Integrable (fun x : ℝ => hk s ((x : ℂ) + (n : ℂ) * τ)) ∧
    hkInt τ s n = (((|(n : ℝ)| * |τ.im|) ^ (-(1 + 2 * s))
      * (hkJ (1 + s) - 2 * hkJ (2 + s)) : ℝ) : ℂ) := by
  have hc : (n : ℝ) * τ.im ≠ 0 := mul_ne_zero (by exact_mod_cast hn) hτ
  obtain ⟨iH, vH⟩ := vert_row s ((n : ℝ) * τ.im) hs hc
  have e : (fun x : ℝ => hk s ((x : ℂ) + (n : ℂ) * τ)) = fun x : ℝ =>
      (fun y : ℝ => hk s ((y : ℂ) + (((n : ℝ) * τ.im : ℝ) : ℂ) * Complex.I))
        (x + (n : ℝ) * τ.re) := by
    funext x
    simp only
    congr 1
    apply Complex.ext <;> simp
  constructor
  · rw [e]; exact iH.comp_add_right _
  · unfold hkInt
    rw [e, integral_add_right_eq_self
      (fun y : ℝ => hk s ((y : ℂ) + (((n : ℝ) * τ.im : ℝ) : ℂ) * Complex.I)), vH, abs_mul]
end Formalism.L2.Th1.F.Hk1
