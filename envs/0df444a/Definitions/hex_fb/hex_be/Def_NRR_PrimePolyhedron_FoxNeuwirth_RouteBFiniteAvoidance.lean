-- Prove2me | Definitions.hex_fb.hex_be.Def_NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RouteBFiniteAvoidance
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T21:32:19.274593+00:00
-- url     : https://prove2.me/theorems/fbbea727-7eb0-465d-b490-544985cdc590
-- title:
--   Route BFinite Avoidance
-- statement:
--   Definitions and structural lemmas for Route BFinite Avoidance, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RouteBFiniteAvoidance.lean

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.MetricSpace.Pseudo.Defs
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSectionVars false
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace RouteBFiniteAvoidance
open MeasureTheory
variable {E ι : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
end RouteBFiniteAvoidance
end FoxNeuwirthOrderComplex
end NRR


