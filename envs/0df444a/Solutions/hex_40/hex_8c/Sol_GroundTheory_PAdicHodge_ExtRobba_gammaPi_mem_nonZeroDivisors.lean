-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ExtRobba.gammaPi_mem_nonZeroDivisors
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T23:05:41.139801+00:00
-- url     : https://prove2.me/submissions/9ebf825f-de79-4925-a186-338ddf1f13c3

import Mathlib
import Definitions.hex_1c.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaCohen
import Definitions.hex_75.hex_c4.Def_GroundTheory_PAdicHodge_ExtRobbaGamma
import Theorems.hex_8c.hex_31.Thm_GroundTheory_PAdicHodge_ExtRobba_exists_gammaPi_pow_ramIdx
import Theorems.hex_99.hex_ad.Thm_GroundTheory_PAdicHodge_ExtRobba_eq_zero_of_natCast_mul_eq_zero
import Theorems.hex_18.hex_a8.Thm_GroundTheory_PAdicHodge_cohenBasis_apply
import Theorems.hex_76.hex_4e.Thm_GroundTheory_PAdicHodge_ramIdx_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.cohenBasis_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ExtRobba
open IsLocalRing WittVector Ideal TensorProduct
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [IsDiscreteValuationRing (normInteger K)] [CharZero K]
variable (p : ℕ) [hp : Fact p.Prime] [CharP (ResidueField (normInteger K)) p]
  [PerfectRing (ResidueField (normInteger K)) p]
variable {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [CharP L p] [PerfectRing L p]
variable (ι : ResidueField (normInteger K) →+* L)
variable {ϖ : normInteger K} (hϖ : Irreducible ϖ)
include hϖ
include hϖ
namespace GroundTheory.PAdicHodge.ExtRobba
theorem _root_.solution : gammaPi p ι ϖ ∈ nonZeroDivisors (Gamma p ι) := by
  rw [mem_nonZeroDivisors_iff_right]
  intro x hx
  obtain ⟨v, hv⟩ := exists_gammaPi_pow_ramIdx p ι hϖ
  have he := ramIdx_pos p hϖ
  have h1 : gammaPi p ι ϖ ^ ramIdx p hϖ * x = 0 := by
    rw [← Nat.sub_add_cancel he, pow_succ, mul_assoc, mul_comm (gammaPi p ι ϖ) x, hx, mul_zero]
  rw [hv, mul_assoc] at h1
  have h2 := eq_zero_of_natCast_mul_eq_zero p ι hϖ h1
  have := congrArg (fun z => (↑v⁻¹ : Gamma p ι) * z) h2
  simpa [← mul_assoc] using this
end GroundTheory.PAdicHodge.ExtRobba
