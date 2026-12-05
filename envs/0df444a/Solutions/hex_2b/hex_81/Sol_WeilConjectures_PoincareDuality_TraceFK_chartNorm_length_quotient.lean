-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartNorm_length_quotient
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T14:51:57.897296+00:00
-- url     : https://prove2.me/submissions/12e4f9a5-1b37-467b-9b2a-c271e4ffd667

import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartNorm_length_quotient`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Ideal IsLocalRing
open scoped BigOperators

namespace WeilConjectures.PoincareDuality.TraceFK

/-- Length of a quotient by a principal ideal equals the length of the quotient by its norm -/
theorem _root_.solution {R S ι : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [Algebra R S]
    [Fintype ι] (b : Module.Basis ι R S) {x : S} (hx : x ≠ 0) :
    Module.length R (S ⧸ Ideal.span ({x} : Set S)) =
      Module.length R (R ⧸ Ideal.span ({Algebra.norm R x} : Set R)) := by
  classical
  let I := Ideal.span ({x} : Set S)
  have hI : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.2 hx
  let c := I.smithCoeffs b hI
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hpow (i : ι) : ∃ n : ℕ, Ideal.span ({c i} : Set R) = maximalIdeal R ^ n := by
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (Ideal.span_singleton_eq_bot.not.2 (I.smithCoeffs_ne_zero b hI i)) hπ
    exact ⟨n, hn.trans (by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow])⟩
  choose n hn using hpow
  have hnorm : Ideal.span ({Algebra.norm R x} : Set R) = maximalIdeal R ^ ∑ i, n i := by
    rw [Ideal.span_singleton_eq_span_singleton.mpr (associated_norm_prod_smith b hx),
      ← Ideal.prod_span_singleton]
    change (∏ i, Ideal.span ({c i} : Set R)) = _
    simp only [hn, Finset.prod_pow_eq_pow_sum]
  calc
    Module.length R (S ⧸ I) = ∑ i, Module.length R (R ⧸ Ideal.span ({c i} : Set R)) := by
      rw [(I.quotientEquivPiSpan b hI).length_eq, Module.length_pi_of_fintype]
    _ = ∑ i, (n i : ℕ∞) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hn, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
    _ = Module.length R (R ⧸ Ideal.span ({Algebra.norm R x} : Set R)) := by
      rw [hnorm, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
      exact (map_sum (Nat.castAddMonoidHom ℕ∞) n Finset.univ).symm

end WeilConjectures.PoincareDuality.TraceFK
end

end
