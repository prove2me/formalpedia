-- Prove2me | solution 1 for GlobalTheory.HostZeroFree.coprime_four_mul_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T01:48:54.602988+00:00
-- url     : https://prove2.me/submissions/7b63023a-80a3-447c-9552-05c26864945e

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RiemannZetaNeZeroOfMemIoo
import Definitions.hex_5a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DirichletLZeroSymmetry
import Definitions.hex_d3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoprimeFourMulTwoPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.HostZeroFree
namespace GlobalTheory.HostZeroFree
theorem _root_.solution {e q d a : ℕ} (ha : a.Coprime (8 * q * d)) :
    Odd a ∧ a.Coprime (4 * 2 ^ e * q * d) := by
  rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right] at ha
  obtain ⟨⟨h8, hq⟩, hd⟩ := ha
  have h2 : a.Coprime 2 := h8.coprime_dvd_right (by norm_num)
  refine ⟨Nat.coprime_two_right.mp h2, Nat.Coprime.mul_right (Nat.Coprime.mul_right
    (Nat.Coprime.mul_right (h8.coprime_dvd_right (by norm_num)) (h2.pow_right e)) hq) hd⟩
end GlobalTheory.HostZeroFree
