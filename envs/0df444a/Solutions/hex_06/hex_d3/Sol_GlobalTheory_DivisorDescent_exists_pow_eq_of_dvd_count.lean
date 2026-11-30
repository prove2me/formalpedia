-- Prove2me | solution 1 for GlobalTheory.DivisorDescent.exists_pow_eq_of_dvd_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:42:01.908885+00:00
-- url     : https://prove2.me/submissions/e42508dc-e0c7-47f8-806f-632fd22c83d8

import Mathlib
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_3d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_WithZeroEqOfLeExpIff
import Definitions.hex_c3.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DivisorDescentModUnramifiedGaloisSubmodule
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk



set_option autoImplicit false
open IsDedekindDomain
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.DivisorDescent
open IsDedekindDomain
open scoped nonZeroDivisors Pointwise
namespace GlobalTheory.DivisorDescent
namespace _root_.GlobalTheory.DivisorDescent
theorem _root_.solution {R L : Type} [CommRing R] [IsDedekindDomain R]
    [Field L] [Algebra R L] [IsFractionRing R L] (N : ℕ) (I : FractionalIdeal R⁰ L) (hI : I ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, (N : ℤ) ∣ FractionalIdeal.count L v I) :
    ∃ J : FractionalIdeal R⁰ L, J ^ N = I := by
  classical
  have hfin : (Function.mulSupport fun v : HeightOneSpectrum R =>
      (v.asIdeal : FractionalIdeal R⁰ L) ^ (FractionalIdeal.count L v I / N)).Finite := by
    refine (Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (K := L) I)).subset ?_
    intro v hv
    rw [Function.mem_mulSupport] at hv
    intro h0
    apply hv
    simp [h0]
  refine ⟨∏ᶠ v : HeightOneSpectrum R,
    (v.asIdeal : FractionalIdeal R⁰ L) ^ (FractionalIdeal.count L v I / N), ?_⟩
  rw [finprod_pow hfin]
  conv_rhs => rw [← FractionalIdeal.finprod_heightOneSpectrum_factorization' L hI]
  refine finprod_congr fun v => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm, Int.mul_ediv_cancel' (h v)]
end _root_.GlobalTheory.DivisorDescent
end GlobalTheory.DivisorDescent
