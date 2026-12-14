-- Prove2me | solution 1 for GaussRepeaterNoGo.repeater_block_record_simulation
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T10:08:50.353947+00:00
-- url     : https://prove2.me/submissions/ee21e420-ad4b-4537-a42a-effa4bd933d3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_5a.hex_e1.Thm_GaussRepeaterNoGo_block_record_filter_reduction
import Theorems.hex_12.hex_30.Thm_GaussRepeaterNoGo_repeater_logical_choi_factorization
import Definitions.hex_ae.hex_5d.Def_GaussRepeaterNoGo_RepeaterChain
import Definitions.hex_8d.hex_51.Def_GaussRepeaterNoGo_Capacity

open MeasureTheory Matrix
open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsTraceClass IsTraceClassChannel)
open QAlgorithms.Papers.Independent.Support50.P14 (OscillatorKernel)

namespace GaussRepeaterNoGo

theorem _root_.solution (N s : ℕ) (γ : Fin (s + 2) → ℝ) (hγ : ∀ k, 0 ≤ γ k ∧ γ k ≤ 1)
    (K : ℕ) (R : (Fin K → ℝ) → OscillatorKernel (Fin N) → OscillatorKernel (Fin N))
    (hR : IsGaussianRepeaterChain N s γ K R)
    (A : OscillatorKernel (Fin N) → OscillatorKernel (Fin N)) (hA : IsPureLoss N (∏ k, γ k) A) :
    ∀ n d δ, 0 < d → 0 < δ → δ < 1 → IsCode R n d δ →
      ∃ (p f : (Fin n → Fin K → ℝ) → ℝ)
        (a : (Fin n → Fin K → ℝ) → Fin d → Hilbert ℕ) (h : (Fin n → Fin K → ℝ) → Fin d → ℝ),
        Integrable p ∧ Integrable f ∧ (∫ x, p x) = 1 ∧ 1 - δ ≤ ∫ x, f x ∧
        (∀ᵐ x, 0 ≤ p x ∧ (p x = 0 → f x ≤ 0)) ∧
        (∀ᵐ x, (∀ i, ‖a x i‖ ≤ 1) ∧ (∀ i, 0 ≤ h x i) ∧ (∑ i, (h x i)^2 = (d : ℝ)) ∧
          f x ≤ p x * (‖∑ i, h x i • a x i‖ / d)^2) ∧
        (∀ x, 0 < p x → ∀ ε > 0, (1 - ε) * (d : ℝ)^2 ≤ ‖∑ i, a x i‖^2 → IsCode (fun _ : Fin 0 → ℝ => A) n d ε) := by
  exact block_record_filter_reduction R A (repeater_logical_choi_factorization N s γ hγ K R hR A hA)

end GaussRepeaterNoGo
