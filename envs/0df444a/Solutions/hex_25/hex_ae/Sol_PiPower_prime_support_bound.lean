-- Prove2me | solution 1 for PiPower.prime_support_bound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:04:00.3981+00:00
-- url     : https://prove2.me/submissions/b169010d-75fd-475c-9ecb-eb9105d65f5d

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_be.hex_bb.Thm_PiPower_smooth_bound

open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (S : Finset ℕ) (hS : ∀ r ∈ S, Nat.Prime r)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, q.primeFactors ⊆ S → ∀ p : ℤ,
      (q : ℝ) ^ (-(1 + ε)) < |Real.pi - (p : ℝ) / q| := by
  filter_upwards [smooth_bound S (fun r hr => (hS r hr).two_le) ε hε,
    eventually_gt_atTop (0 : ℕ)] with q hq hpos
  intro hsub
  apply hq
  refine ⟨q.factorization, (Nat.prod_primeFactors_pow_factorization hpos.ne').trans ?_⟩
  apply Finset.prod_subset hsub
  intro r _ hn
  have hz : q.factorization r = 0 := by
    by_contra hf
    exact hn (by simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mpr hf))
  simp [hz]
