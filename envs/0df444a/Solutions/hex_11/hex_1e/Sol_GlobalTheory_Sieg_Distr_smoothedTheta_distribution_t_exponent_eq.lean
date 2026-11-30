-- Prove2me | solution 1 for GlobalTheory.Sieg.Distr.smoothedTheta_distribution_t_exponent_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:05:23.674323+00:00
-- url     : https://prove2.me/submissions/14576818-5dc9-444a-9862-eafeff5a2c4f

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSmoothedThetaQProductDistribution
import Theorems.hex_b7.hex_f8.Thm_GlobalTheory_Sieg_Distr_sum_mod
import Theorems.hex_17.hex_ff.Thm_GlobalTheory_Sieg_Distr_sum_one
import Theorems.hex_e3.hex_eb.Thm_GlobalTheory_Sieg_Distr_divmod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
noncomputable section
open GlobalTheory GlobalTheory.Sieg GlobalTheory.Sieg.Distr
open Filter Topology Finset
namespace GlobalTheory.Sieg.Distr
theorem _root_.solution {c m : ℕ} (hm : 0 < m) (h : Nat.Coprime c m) {b : ℤ} (hb : 2 * b = c - c ^ 2) :
    m * b + c * ((∑ j ∈ range m, c * j / m : ℕ) : ℤ) = b := by
  have h1 : m * ∑ j ∈ range m, ((c * j / m : ℕ) : ℤ) = (c - 1) * ∑ j ∈ range m, (j : ℤ) := by
    rw [sub_mul, one_mul, mul_sum, mul_sum]
    conv_rhs => rw [← sum_mod hm h (fun j => (j : ℤ)), ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by linear_combination -divmod c m j
  have hm' : (2 * m : ℤ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hm'
  rw [Nat.cast_sum]
  linear_combination (2 * c) * h1 + (c * (c - 1)) * sum_one m + (m * (m - 1)) * hb
end GlobalTheory.Sieg.Distr
