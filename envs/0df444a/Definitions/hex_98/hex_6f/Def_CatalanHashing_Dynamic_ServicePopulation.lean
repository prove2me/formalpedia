-- Prove2me | Definitions.hex_98.hex_6f.Def_CatalanHashing_Dynamic_ServicePopulation
-- name    : CatalanHashing_Dynamic_ServicePopulation
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T17:25:24.629445+00:00
-- url     : https://prove2.me/theorems/986fe2ed-ee5b-51fb-a4a8-a95bceaceefe
-- title:
--   Population sampled during a tagged job’s processor-sharing service
-- statement:
--   Sample a uniform fraction of the service requirement of a tagged job $x$. Its virtual service level at that instant is its start tag plus that fraction of its size. Count all virtual service intervals containing the sampled level. The service tail is the fraction of service during which more than $k$ jobs are present. Its mean also averages over the independent uniform arrival times.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, Appendix B, especially Lemmas B.5–B.6. https://arxiv.org/html/2611.05235v1#A2

import Definitions.hex_74.hex_70.Def_CatalanHashing_Dynamic_VirtualIntervals

namespace CatalanHashing.Dynamic.FairSojourn

open MeasureTheory
open scoped Classical ENNReal

/-- At virtual level u every job whose half-open virtual service interval contains u
is receiving service. -/
noncomputable def activeCount {ι : Type*} (len : ι → ℕ) (tags : List (ι × ℝ)) (u : ℝ) : ℕ :=
  (tags.filter fun p => decide (p.2 - len p.1 ≤ u ∧ u < p.2)).length

/-- The fraction of the tagged job's service for which the population exceeds k.
The uniform parameter locates the attained service as a fraction of the job size. -/
noncomputable def serviceTail {ι : Type*} (len : ι → ℕ) (tags : List (ι × ℝ))
    (x : ι) (k : ℕ) : ℝ≥0∞ :=
  let finish := (tags.lookup x).getD 0
  ∫⁻ u : unitInterval, if k < activeCount len tags (finish - len x + (u : ℝ) * len x)
    then 1 else 0

/-- Average the tagged service fraction over independent uniform circular arrivals. -/
noncomputable def meanServiceTail {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m]
    (len : ι → ℕ) (x : ι) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ h : ι → unitInterval, serviceTail len (finishTags m len h) x k ∂(Measure.pi fun _ => volume)

end CatalanHashing.Dynamic.FairSojourn


