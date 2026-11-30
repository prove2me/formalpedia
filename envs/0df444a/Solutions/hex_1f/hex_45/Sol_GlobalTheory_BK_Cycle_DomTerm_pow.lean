-- Prove2me | solution 1 for GlobalTheory.BK.Cycle.DomTerm.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:52.244721+00:00
-- url     : https://prove2.me/submissions/5352c23c-e225-45f8-8133-9571bbc1f14d

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_6b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormConstantCoeffEqOneOfEisensteinFrobeniusCycle
import Theorems.hex_b8.hex_1b.Thm_GlobalTheory_BK_Cycle_DomTerm_mul
import Theorems.hex_38.hex_93.Thm_GlobalTheory_BK_Cycle_domTerm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.Cycle
open PowerSeries GlobalTheory.BK
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.BK.Cycle
namespace DomTerm
theorem _root_.solution {ρ : ℝ} (hρ : 0 < ρ) {f : K⟦X⟧} {i : ℕ} {c : ℝ} (h : DomTerm ρ f i c) (n : ℕ) :
    DomTerm ρ (f ^ n) (i * n) (c ^ n) := by
  induction n with
  | zero =>
    rw [pow_zero, mul_zero, pow_zero]
    exact domTerm_one ρ
  | succ n ih =>
    rw [pow_succ, pow_succ, mul_add_one]
    exact ih.mul hρ h
end DomTerm
end GlobalTheory.BK.Cycle
