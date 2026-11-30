-- Prove2me | solution 2 for Formalism.IndefR.Fin.Four.chi_nsmul_right
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T04:58:51.807727+00:00
-- url     : https://prove2.me/submissions/d06dfd38-0f0d-4fbc-aa02-f169efaeeaff

import Definitions.hex_af.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SmulSubMulLe
import Definitions.hex_1b.hex_c3.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourModel
import Theorems.hex_c1.hex_0e.Thm_Formalism_IndefR_Fin_Four_chi_zero_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.Four
variable {W V : Type*} [AddCommGroup W] [AddCommGroup V] [Module ℂ V]
variable {χ : W → W → ℂ} (hχl : ∀ t t' y, χ (t + t') y = χ t y * χ t' y)
  (hχr : ∀ t y y', χ t (y + y') = χ t y * χ t y') (hχ0 : ∀ t y, χ t y ≠ 0)
include hχr hχ0
namespace Formalism.IndefR.Fin.Four
theorem _root_.solution (k : ℕ) (t y : W) : χ t (k • y) = χ t y ^ k := by
  induction k with
  | zero => rw [zero_smul, chi_zero_right hχr hχ0, pow_zero]
  | succ n ih => rw [succ_nsmul, hχr, ih, pow_succ]
end Formalism.IndefR.Fin.Four
