-- Prove2me | solution 1 for Formalism.L2.Th1.F.hecke_kernel_line_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:07:18.530858+00:00
-- url     : https://prove2.me/submissions/50224820-56f1-4d4e-8fd4-0e326ea33d1f

import Definitions.hex_10.hex_b3.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HkRowIntegral
import Definitions.hex_4a.hex_37.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_AnalyticIdentityTheorems_HeckeKernelIntegralValue
import Theorems.hex_12.hex_87.Thm_Formalism_L2_Th1_F_Hk1_row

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
namespace Formalism.L2.Th1.F
theorem _root_.solution : HkRowIntegral := by
  intro τ s n hτ hs hn
  have hI := (Hk1.row τ s n hτ hs hn).1
  refine ⟨hI, ?_⟩
  have h := hI.hasSum_intervalIntegral_comp_add_int
  unfold hkInt
  have e : (fun m : ℤ => ∫ x in (0 : ℝ)..1, hk s ((m : ℂ) + (x : ℂ) + (n : ℂ) * τ))
      = fun m : ℤ => ∫ x in (0 : ℝ)..1, hk s (((x + m : ℝ) : ℂ) + (n : ℂ) * τ) := by
    funext m
    congr 1
    funext x
    congr 1
    push_cast
    ring
  rw [e]
  exact h
end Formalism.L2.Th1.F
