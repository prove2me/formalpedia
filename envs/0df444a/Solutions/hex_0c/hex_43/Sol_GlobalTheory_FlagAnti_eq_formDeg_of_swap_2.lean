-- Prove2me | solution 2 for GlobalTheory.FlagAnti.eq_formDeg_of_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:26:49.04167+00:00
-- url     : https://prove2.me/submissions/01aa94f4-8a2f-4009-8139-02386146fd88

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
import Theorems.hex_f3.hex_51.Thm_GlobalTheory_FlagAnti_eq_zero_of_anti
import Theorems.hex_21.hex_04.Thm_GlobalTheory_FlagAnti_isHomogeneous_toForm
import Theorems.hex_d3.hex_73.Thm_GlobalTheory_FlagAnti_isHomogeneous_bcForm
import Theorems.hex_f1.hex_28.Thm_GlobalTheory_FlagAnti_isHomogeneous_pSum_two
import Theorems.hex_04.hex_c9.Thm_GlobalTheory_FlagAnti_formDeg_eq_zero
import Theorems.hex_91.hex_8b.Thm_GlobalTheory_Cartier_CartierDiv_Eff_eq_zero
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_c7.hex_54.Thm_GlobalTheory_FlagZ_IsHh_eq_zero
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagAnti
theorem _root_.solution (hh : Pol ι N →ₗ[ℝ] ℝ) (hHh : GlobalTheory.FlagZ.IsHh ι N hh) (τ : ι)
    (hswap : ∀ (σ : ι) (a b : Fin N), (b : ℕ) = a + 1 → ∀ Q : Pol ι N, Q.IsHomogeneous (dimFl ι N - 1) →
      hh (pSum τ 2 * rename (swapAt σ a b) Q) - formDeg (bcForm τ * toForm (rename (swapAt σ a b) Q)) =
        -(hh (pSum τ 2 * Q) - formDeg (bcForm τ * toForm Q)))
    (Q : Pol ι N) : hh (pSum τ 2 * Q) = formDeg (bcForm τ * toForm Q) := by
  suffices h : defect hh τ Q = 0 from sub_eq_zero.1 h
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hk := homogeneousComponent_isHomogeneous k Q
  by_cases e : k + 1 = dimFl ι N
  · obtain rfl : k = dimFl ι N - 1 := by omega
    exact eq_zero_of_anti (defect hh τ) (fun σ a b hab P hP => hswap σ a b hab P hP) (by omega) hk
  · show hh _ - formDeg _ = 0
    rw [hHh.eq_zero (d := 2 + k) (by omega) ((isHomogeneous_pSum_two τ).mul hk),
      formDeg_eq_zero ((isHomogeneous_bcForm τ).mul (isHomogeneous_toForm hk)) (by omega), sub_zero]
end GlobalTheory.FlagAnti
