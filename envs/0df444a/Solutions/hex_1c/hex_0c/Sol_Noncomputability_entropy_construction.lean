-- Prove2me | solution 1 for Noncomputability.entropy_construction
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-12-14T08:30:33.889642+00:00
-- url     : https://prove2.me/submissions/b6aa439e-0fa2-4cb0-9225-3e9818995c8b

import Definitions.hex_c7.hex_9d.Def_NCEntropy43
import Definitions.hex_e2.hex_6b.Def_NCModel

/- Noncomputability.EntropyConstruction -/
section
/-! # Entropy construction for every described family of tests -/

namespace Noncomputability
open Nat.Partrec Filter Sampling.Pivot

theorem pure_accounting_of_lower {N : Channel} {T : PermutationTest} {x U K : ℝ}
    (hK : 0 ≤ K) (lo : ∀ n, U + tau x * (1 - T.blockScore n) - K ≤ N.h n)
    (D : ℝ) : PureAccounting N T x U K D := by
  intro n v hv
  -- All losses have already been bounded uniformly in n and absorbed into K.
  refine ⟨⟨0,0,0,0,0,0,0,0,le_rfl,le_rfl,le_rfl,le_rfl⟩,?_,?_⟩
  · constructor <;> simp [hK]
  · simpa using (N.le_h_iff n _).mp (lo n) v hv

theorem entropy_construction : EntropyConstruction := by
  intro T desc
  obtain ⟨d,code,_,_,eff,bell,blocks,_⟩ := effective_entropy_simulation desc
  refine ⟨d.N,d.threshold T,(fun i => (d.x i : ℝ)),code,eff.unitApprox,?_,d.growth,
    d.upper T bell,?_⟩
  · intro i
    change (1 : ℝ) ≤ (d.x i : ℝ)
    exact_mod_cast d.scale i
  · intro c
    let K := max 0 (lowerError (d.k c) (d.Δ c) + d.slack c (T c))
    have hk : 0 ≤ K := le_max_left _ _
    have err : lowerError (d.k c) (d.Δ c) + d.slack c (T c) ≤ K := le_max_right _ _
    have types : 0 < d.k c := d.types c
    refine ⟨K, 5 * 2^60 * (d.k c : ℝ)^2, hk, by positivity, ?_⟩
    filter_upwards [d.lower T blocks c] with j lower
    refine pure_accounting_of_lower hk (fun n => ?_) _
    apply le_trans _ (lower n)
    change d.B (c,j) + d.slack c (T c) + _ - K ≤ _
    linarith only [err]

end Noncomputability
end

open Noncomputability

theorem solution : EntropyConstruction :=
  @Noncomputability.entropy_construction
