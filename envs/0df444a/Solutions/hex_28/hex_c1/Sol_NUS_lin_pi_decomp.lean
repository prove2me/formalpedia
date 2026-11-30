-- Prove2me | solution 1 for NUS.lin_pi_decomp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:27:47.792398+00:00
-- url     : https://prove2.me/submissions/d6a3292b-d01d-4a3d-b43a-65296715f26f

import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Definitions.hex_d3.hex_9a.Def_NUSLean_FinalDeterminant

set_option autoImplicit false
open NUS
open Finset Matrix
namespace NUS
theorem _root_.solution {n : ℕ} (ℓ : (Fin n → ℤ) →ₗ[ℤ] ℤ) (w : Fin n → ℤ) :
    ℓ w = ∑ i, w i * ℓ (Pi.single i 1) := by
  have hw : w = ∑ i, w i • (Pi.single i 1 : Fin n → ℤ) := by
    conv_lhs => rw [← Finset.univ_sum_single w]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  conv_lhs => rw [hw]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ℓ.map_smul, smul_eq_mul]
end NUS
