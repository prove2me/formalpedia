-- Prove2me | solution 1 for GlobalTheory.T.integral_del_chartSupported_mul_form_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T20:47:27.703434+00:00
-- url     : https://prove2.me/submissions/9ee5b0bf-42d8-4d66-b994-e564a06f147e

import Mathlib
import Definitions.hex_8e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZero
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_38.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelChartSupportedMulFormEqZeroStatement
import Theorems.hex_d9.hex_ef.Thm_GlobalTheory_CxForm_LocStokes_integral_del_fn_mul_eq_zero
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Matrix MeasureTheory
open GlobalTheory.HermFrame
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} (A : GlobalTheory.CxForm.HolAtlas M n) (γ : A.Fld) (χ : M → ℝ) (i : A.ι), A.IsForm γ → A.SmoothOn univ (fun y => (χ y : ℂ)) → tsupport χ ⊆ (A.e i).source → A.integral (A.del (A.fn χ * γ)) = 0 := by
  first | exact @GlobalTheory.CxForm.LocStokes.integral_del_fn_mul_eq_zero | exact GlobalTheory.CxForm.LocStokes.integral_del_fn_mul_eq_zero | (intros; apply GlobalTheory.CxForm.LocStokes.integral_del_fn_mul_eq_zero <;> assumption)
end _root_.GlobalTheory.T
