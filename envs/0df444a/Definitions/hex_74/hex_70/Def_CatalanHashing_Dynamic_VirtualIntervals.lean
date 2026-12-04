-- Prove2me | Definitions.hex_74.hex_70.Def_CatalanHashing_Dynamic_VirtualIntervals
-- name    : CatalanHashing_Dynamic_VirtualIntervals
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T17:17:04.098278+00:00
-- url     : https://prove2.me/theorems/747014e4-103b-5220-a7ce-57f9e589c1a2
-- title:
--   Virtual service intervals and continuous processor-sharing sojourn
-- statement:
--   For each item, the processor-sharing clock records a finish tag. Its virtual service interval ends at that tag and has width equal to its service requirement. Over each unit of virtual service, wall time advances by the number of active jobs. The sojourn of a tagged item is therefore the sum, over all jobs including itself, of the lengths of intersection with its virtual service interval.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing: Efficient Linear Probing for Variable-Length Items, §7 and Appendix B. https://arxiv.org/html/2611.05235v1#S7.SS4

import Definitions.hex_eb.hex_6c.Def_CatalanHashing_Dynamic_FairSojourn

namespace CatalanHashing.Dynamic.FairSojourn

open scoped ENNReal Classical

/-- Final virtual finish tags in departure order for one lap of the queue. -/
noncomputable def finishTags {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m]
    (len : ι → ℕ) (h : ι → unitInterval) : List (ι × ℝ) :=
  let cut := lapStart m len (fun x => canonical m (h x))
  let arr := fun x => arrival cut (h x)
  let jobs := (Finset.univ : Finset ι).toList.mergeSort (fun x y => decide (arr x ≤ arr y))
  (jobs.foldl (admitJob len arr) (⟨0, 0, []⟩ : Clock ι)).finishes

/-- The virtual service interval of x ends at its finish tag and has length len x.
Its wall-clock sojourn is the sum of its overlap lengths with the service
intervals of all jobs, including itself. -/
noncomputable def sojourn {ι : Type*} [Fintype ι] (m : ℕ) [NeZero m]
    (len : ι → ℕ) (h : ι → unitInterval) (x : ι) : ℝ≥0∞ :=
  let tags := finishTags m len h
  let f := (tags.lookup x).getD 0
  ENNReal.ofReal <| (tags.map fun p =>
    max 0 (min f p.2 - max (f - len x) (p.2 - len p.1))).sum

end CatalanHashing.Dynamic.FairSojourn


