-- Prove2me | Definitions.hex_f8.hex_d4.Def_CVQKD_Purification_HaarMeasure
-- name    : CVQKD_Purification_HaarMeasure
-- status  : Definition
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:02:13.946943+00:00
-- url     : https://prove2.me/theorems/f8d4f464-66a2-5931-beb8-fd52f024aa4b
-- title:
--   CVQKD definitions for Purification / HaarMeasure
-- statement:
--   This definition module collects the core Lean 4 structures, constants, and structural APIs from `CVQKD.Purification.HaarMeasure` within the formalization of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*. Specifically, it provides `unitaryGroup_borelSpace`, `unitaryGroup_compactSpace`, `unitaryGroup_measurableSpace`, `unitaryHaar`, `unitaryHaar_leftInvariant`, `unitaryHaar_probability` (6 declarations in total).
--
--   Mathematically, these definitions belong to the purification, Haar twirling, and completely positive map constructions layer of the finite-key discrete-modulation CVQKD security proof via the Gaussian de Finetti reduction, supplying reusable interfaces imported by downstream lemmas and the end-to-end composable security theorems.
--
--   **Formalization Note:** Extracted verbatim from `CVQKD.Purification.HaarMeasure` in `aleverrier/dm-cvqkd` (commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f`). All declarations are sorry-free and depend only on standard Lean/Mathlib foundations. Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/HaarMeasure.lean#L12-L35

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary

noncomputable section
open scoped Matrix.Norms.L2Operator
open Set TopologicalSpace MeasureTheory
namespace CVQKD.Purification
variable (I : Type*) [Fintype I] [DecidableEq I]

instance unitaryGroup_compactSpace : CompactSpace (Matrix.unitaryGroup I ℂ) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact (unitary (Matrix I I ℂ) : Set (Matrix I I ℂ))
  apply (isCompact_closedBall (0 : Matrix I I ℂ) 1).of_isClosed_subset isClosed_unitary
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  nontriviality (Matrix I I ℂ)
  exact (CStarRing.norm_of_mem_unitary hU).le

instance unitaryGroup_measurableSpace : MeasurableSpace (Matrix.unitaryGroup I ℂ) :=
  borel _

instance unitaryGroup_borelSpace : BorelSpace (Matrix.unitaryGroup I ℂ) := ⟨rfl⟩

/-- Haar measure normalized on the entire compact unitary group. -/
def unitaryHaar : Measure (Matrix.unitaryGroup I ℂ) := Measure.haarMeasure ⊤

instance unitaryHaar_probability : IsProbabilityMeasure (unitaryHaar I) where
  measure_univ := by
    simpa only [unitaryHaar, ← PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (Matrix.unitaryGroup I ℂ))))

instance unitaryHaar_leftInvariant : (unitaryHaar I).IsMulLeftInvariant :=
  inferInstanceAs ((Measure.haarMeasure (⊤ : PositiveCompacts (Matrix.unitaryGroup I ℂ))).IsMulLeftInvariant)

end CVQKD.Purification


