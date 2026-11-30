-- Prove2me | solution 1 for GlobalTheory.iterate_derivativeFun_mul_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:37:49.227823+00:00
-- url     : https://prove2.me/submissions/98f83e62-4ad1-469e-95f3-0681df67ac2b

import Mathlib
import Definitions.hex_20.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IterateDerivativeFunMulSubstLeibniz
import Theorems.hex_92.hex_43.Thm_GlobalTheory_iterate_derivation_mul_antidiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (k : Type) [Field k] (a φ ψ : PowerSeries k) (l : ℕ), PowerSeries.constantCoeff a = 0 →
      (((PowerSeries.derivativeFun)^[l] (φ * ψ)).subst a : PowerSeries k) =
        ∑ p ∈ Finset.range (l + 1), l.choose p •
          ((((PowerSeries.derivativeFun)^[p] φ).subst a : PowerSeries k) *
            ((PowerSeries.derivativeFun)^[l - p] ψ).subst a) := by
  intro k _ a φ ψ l ha
  have hs : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha
  have hit : ∀ (n : ℕ) (f : PowerSeries k),
      (PowerSeries.derivativeFun)^[n] f = (⇑(PowerSeries.derivative k))^[n] f := by
    intro n f
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
      rfl
  simp only [hit]
  rw [iterate_derivation_mul_antidiagonal,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => l.choose i • ((⇑(PowerSeries.derivative k))^[i] φ *
        (⇑(PowerSeries.derivative k))^[j] ψ)) l,
    ← PowerSeries.coe_substAlgHom hs, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_nsmul, map_mul]
end GlobalTheory
