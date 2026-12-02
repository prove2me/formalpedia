-- Prove2me | solution 1 for QuantumChannel.inner_apply_eq_zero_of_ker_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:56:38.742248+00:00
-- url     : https://prove2.me/submissions/f558e7a4-ca2f-4405-81a7-67c53b503ed0

import Definitions.hex_b0.hex_b1.Def_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_0f.hex_95.Def_Quantum_QuantumMechanics_OperatorInstances
import Definitions.hex_32.hex_96.Def_Quantum_QuantumMechanics_OperatorBridge

set_option autoImplicit true
open QuantumChannel
open QuantumState
open scoped ComplexOrder NNReal Topology
universe u
namespace QuantumChannel
theorem _root_.solution
    {ℋ : Type u} [Qudit ℋ]
    {A B : ℋ →L[ℂ] ℋ}
    (hB : B.IsSymmetric)
    {ι : Type*}
    (v : ι → ℋ) (μ : ι → ℝ)
    (hAv : ∀ k, A (v k) = (μ k : ℂ) • v k)
    (hker :
      LinearMap.ker (A : L ℋ) ≤ LinearMap.ker (B : L ℋ))
    {i j : ι}
    (hzero : μ i = 0 ∨ μ j = 0) :
    inner ℂ (v j) (B (v i)) = 0 := by
  have hBv : ∀ k, μ k = 0 → B (v k) = 0 := by
    intro k hk
    apply hker
    rw [LinearMap.mem_ker]
    change A (v k) = 0
    rw [hAv k, hk]
    simp
  rcases hzero with hi | hj
  · rw [hBv i hi]
    simp
  · rw [show inner ℂ (v j) (B (v i)) = inner ℂ (B (v j)) (v i) from
        (hB (v j) (v i)).symm, hBv j hj]
    simp
end QuantumChannel
