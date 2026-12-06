-- Prove2me | Definitions.hex_96.hex_c0.Def_RNotes_PartII_Chapter06_Entry_6_4_6_BetaKernelLimit
-- name    : RNotes_PartII_Chapter06_Entry_6_4_6_BetaKernelLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:23:06.892555+00:00
-- url     : https://prove2.me/theorems/96c04345-ca21-5b7f-8e5a-ebf466f0359c
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_4_6_BetaKernelLimit
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_4_6_BetaKernelLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 6 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_4_6_BetaKernelLimit of the rnote repository at 10f18208.

import Definitions.hex_6d.hex_0c.Def_RNotes_PartII_Chapter06_Entry_6_4_6_Bridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The beta boundary kernel on absolutely summable weights

The finite Bailey boundary in Entry 6.4.6 contains a ratio of four finite
q-products. Convergence of these products, and nonvanishing of the limiting
denominator products, gives one bound for all cutoff and coefficient indices.
The existing fixed-index kernel limit then extends to every absolutely
summable weight sequence by dominated convergence. This does not address
the separate nonsummable constant part of the Abel comparison.
-/

namespace RNotes.PartII.Chapter06.Entry_6_4_6_BetaKernelLimit
open RNotes Filter
open scoped Topology BigOperators

/-- Short reference to the established Chapter 5 beta boundary weight. -/
private noncomputable abbrev Entry543 := RNotes.PartII.Chapter05.Entry_5_4_3.betaBoundaryKernel

/-- Extend the finite beta kernel by zero beyond its cutoff. This realizes
its finite weighted sum as a single infinite series with a fixed index set. -/
noncomputable def betaCutoffKernel (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then Entry543 q N k else 0

/-- The cutoff eventually contains every fixed index; the beta boundary
kernel at that index converges to one by convergence of its four q-products. -/
theorem tendsto_betaCutoffKernel (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => betaCutoffKernel q N k) atTop (nhds 1) := by
  have he : ∀ᶠ N : ℕ in atTop, betaCutoffKernel q N k = Entry543 q N k := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [betaCutoffKernel, hN]
  exact (RNotes.PartII.Chapter05.Entry_5_4_3.tendsto_betaBoundaryKernel q hq k).congr'
    (he.mono fun _ h => h.symm)

/-- All zero-extended beta kernels share one finite bound. The two finite
product sequences and their reciprocals are bounded by convergence; the
limiting `(-1;q)` product is nonzero because it is twice `(-q;q)`. The bound
therefore includes `q=0` and is independent of both indices. -/
theorem exists_betaCutoffKernel_norm_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖betaCutoffKernel q N k‖ ≤ C := by
  have hqInf : qPochhammerInfinity q q ≠ 0 := eulerPochhammerInfinity_ne_zero q hq
  have hminusInf : qPochhammerInfinity (-1) q ≠ 0 := by
    rw [qPochhammerInfinity_eq_finite_mul_shift (-1) q hq 1]
    simp only [pow_one, neg_one_mul]
    apply mul_ne_zero
    · norm_num [Upstream.finiteQPoch, RNotesQseries.qPoch]
    · exact qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq
  have hqN := tendsto_finiteQPoch_atTop q q hq
  have hmN := tendsto_finiteQPoch_atTop (-1) q hq
  have hqInv := hqN.inv₀ hqInf
  have hmInv := hmN.inv₀ hminusInf
  obtain ⟨Bq,hBq⟩ := (Metric.isBounded_range_of_tendsto _ hqN).exists_norm_le
  obtain ⟨Bm,hBm⟩ := (Metric.isBounded_range_of_tendsto _ hmN).exists_norm_le
  obtain ⟨Iq,hIq⟩ := (Metric.isBounded_range_of_tendsto _ hqInv).exists_norm_le
  obtain ⟨Im,hIm⟩ := (Metric.isBounded_range_of_tendsto _ hmInv).exists_norm_le
  have hBq0 : 0 ≤ Bq := (norm_nonneg _).trans (hBq _ ⟨0,rfl⟩)
  have hBm0 : 0 ≤ Bm := (norm_nonneg _).trans (hBm _ ⟨0,rfl⟩)
  have hIq0 : 0 ≤ Iq := (norm_nonneg _).trans (hIq _ ⟨0,rfl⟩)
  have hIm0 : 0 ≤ Im := (norm_nonneg _).trans (hIm _ ⟨0,rfl⟩)
  have hC0 : 0 ≤ Bq*Iq*Bm*Im := by positivity
  refine ⟨Bq*Iq*Bm*Im,hC0,fun N k => ?_⟩
  unfold betaCutoffKernel
  split_ifs
  · simp only [Entry543, RNotes.PartII.Chapter05.Entry_5_4_3.betaBoundaryKernel,
      div_eq_mul_inv, norm_mul]
    have b1 := hBq _ ⟨N,rfl⟩
    have b2 := hIq _ ⟨N-k,rfl⟩
    have b3 := hBm _ ⟨N-k,rfl⟩
    have b4 := hIm _ ⟨N,rfl⟩
    gcongr
  · simpa using hC0

/-- A finite weighted beta sum equals the series of zero-extended weights.
No summability assumption is needed for this finite-support equality. -/
theorem weightedSum_eq_cutoff_tsum (q : ℂ) (e : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N+1), Entry543 q N k * e k) =
      ∑' k : ℕ, betaCutoffKernel q N k * e k := by
  rw [tsum_eq_sum (s := Finset.range (N+1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hle : k ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [betaCutoffKernel, hle]
  · intro k hk
    have hle : ¬ k ≤ N := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [betaCutoffKernel, hle]

/-- The beta boundary is the ordinary sum on every absolutely summable
weight sequence. A fixed summable majorant `C*‖e(k)‖` justifies exchanging
the cutoff limit and infinite sum; fixed-index convergence alone would not. -/
theorem summable_weight_limit (q : ℂ) (hq : ‖q‖ < 1)
    (e : ℕ → ℂ) (he : Summable e) :
    Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N+1),
      RNotes.PartII.Chapter05.Entry_5_4_3.betaBoundaryKernel q N k * e k)
      atTop (nhds (∑' k : ℕ, e k)) := by
  obtain ⟨C,hC0,hC⟩ := exists_betaCutoffKernel_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C*‖e k‖) := he.norm.mul_left C
  have hpoint (k : ℕ) : Tendsto (fun N : ℕ => betaCutoffKernel q N k * e k)
      atTop (nhds (e k)) := by
    simpa using (tendsto_betaCutoffKernel q hq k).mul_const (e k)
  have hlimit : Tendsto (fun N : ℕ => ∑' k : ℕ, betaCutoffKernel q N k * e k)
      atTop (nhds (∑' k : ℕ, e k)) := by
    apply tendsto_tsum_of_dominated_convergence hbound hpoint
    exact Eventually.of_forall fun N k => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)
  exact hlimit.congr' (Eventually.of_forall fun N =>
    (weightedSum_eq_cutoff_tsum q e N).symm)

end RNotes.PartII.Chapter06.Entry_6_4_6_BetaKernelLimit


