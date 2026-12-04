-- Prove2me | Definitions.hex_3f.hex_38.Def_CatalanHashing_Dynamic_PSService
-- name    : CatalanHashing_Dynamic_PSService
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T17:53:32.376007+00:00
-- url     : https://prove2.me/theorems/3f384cdb-2572-5ba4-a4ef-ba14c952ee82
-- title:
--   Processor-sharing service in wall time
-- statement:
--   For fixed vectors of arrival and departure times, define the half-open active set, the service rate of a resident job, its integrated service, and validity of a schedule. The virtual clock is cumulative per-job service from time zero.
-- source:
--   Conway, Komlós and Kuszmaul, Catalan Hashing, Section 7 and Appendix B. https://arxiv.org/html/2611.05235v1#A2

import Mathlib

open MeasureTheory Set
open scoped Classical ENNReal Interval
namespace CatalanHashing.Dynamic.PSService
variable {ι : Type*} [Fintype ι]

/-- Jobs in service at time t using half-open arrival-to-departure intervals. -/
noncomputable def active (a d : ι → ℝ) (t : ℝ) : Finset ι :=
  Finset.univ.filter fun i => a i ≤ t ∧ t < d i

/-- Instantaneous service per active job. The rate is zero when the system is idle. -/
noncomputable def rate (a d : ι → ℝ) (t : ℝ) : ℝ :=
  ((active a d t).card : ℝ)⁻¹

/-- Service received by a job active throughout the indicated interval. -/
noncomputable def received (a d : ι → ℝ) (l r : ℝ) : ℝ :=
  ∫ t in l..r, rate a d t

/-- Every job has a positive sojourn and receives exactly its required service by departure. -/
def Valid (size a d : ι → ℝ) : Prop :=
  ∀ i, a i < d i ∧ received a d (a i) (d i) = size i

/-- Attained service on the shared virtual clock, measured from time zero. -/
noncomputable def wallClock (a d : ι → ℝ) (u : ℝ) := received a d 0 u

end CatalanHashing.Dynamic.PSService


