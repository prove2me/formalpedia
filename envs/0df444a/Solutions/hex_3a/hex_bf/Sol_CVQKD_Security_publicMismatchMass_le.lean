-- Prove2me | solution 1 for CVQKD.Security.publicMismatchMass_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:15.136089+00:00
-- url     : https://prove2.me/submissions/0214a0c2-8b16-485d-9dc7-f3bbf5edb9c7

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section

section
/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- The probabilistic mismatch interface, not merely a pointwise implication. -/
private theorem mismatchMass_pairHash_le (h : Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) : mismatchMass (pairHash h ρ) ≤ mismatchMass ρ := by
  rw [mismatchMass_pairHash, mismatchMass]
  apply Finset.sum_le_sum
  intro z _
  apply Finset.sum_le_sum
  intro a _
  by_cases haz : a = z
  · subst a
    simp
  · by_cases hh : h a = h z
    · simpa only [hh, haz, if_true, if_false] using (hρ (a,z)).trace_nonneg
    · simp [hh, haz]
end CVQKD.Security
end

/-! Common public hashing of the actual pair of raw strings. Every finite
public record may remain inside the arbitrary retained Hilbert block E. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq Z] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E)
    (hρ : ∀ zz, Positive (ρ zz)) : publicMismatchMass p h ρ ≤ mismatchMass ρ := by
  calc
    _ ≤ ∑ f, p f * mismatchMass ρ :=
      Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left
        (mismatchMass_pairHash_le (h f) ρ hρ) (hp.1 f))
    _ = _ := by rw [← Finset.sum_mul, hp.2, one_mul]
