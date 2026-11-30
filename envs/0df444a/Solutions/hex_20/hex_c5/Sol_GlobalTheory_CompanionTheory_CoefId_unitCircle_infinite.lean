-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.unitCircle_infinite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:48:18.497954+00:00
-- url     : https://prove2.me/submissions/867bce89-96c9-45d3-a743-b9b0a042909b

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId
namespace GlobalTheory.CompanionTheory.CoefId
theorem _root_.solution : {z : ℂ | ‖z‖ = 1}.Infinite := by
  have hinj : Function.Injective (fun k : ℕ => ((1 + (k : ℂ) * Complex.I) / (1 - (k : ℂ) * Complex.I))) := by
    intro s t hst
    have h1 : ∀ k : ℕ, (1 - (k : ℂ) * Complex.I) ≠ 0 := by
      intro k h0
      have := congrArg Complex.re h0
      simp at this
    have h2 := (div_eq_div_iff (h1 s) (h1 t)).mp hst
    have h3 := congrArg Complex.im h2
    simp at h3
    have h4 : (s : ℝ) = t := by linarith
    exact_mod_cast h4
  refine Set.infinite_of_injective_forall_mem hinj fun k => ?_
  have h5 : ‖(1 + (k : ℂ) * Complex.I)‖ = ‖(1 - (k : ℂ) * Complex.I)‖ := by
    rw [← Complex.norm_conj (1 + (k : ℂ) * Complex.I)]
    simp [sub_eq_add_neg]
  have h6 : ‖(1 - (k : ℂ) * Complex.I)‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    have := congrArg Complex.re h0
    simp at this
  simp only [Set.mem_ofPred_eq, norm_div, h5]
  exact div_self h6
end GlobalTheory.CompanionTheory.CoefId
