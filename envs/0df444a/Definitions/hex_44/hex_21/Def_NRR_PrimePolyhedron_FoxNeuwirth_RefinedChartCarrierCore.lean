-- Prove2me | Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:09:44.696119+00:00
-- url     : https://prove2.me/theorems/44213e61-175a-5f42-85a3-289b2b7d179e
-- title:
--   Refined Chart Carrier Core
-- statement:
--   Definitions and structural lemmas for Refined Chart Carrier Core, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/RefinedChartCarrierCore.lean

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace RefinedChartCarrierCore
open MaximalFlagCode
variable {p : Nat}
end RefinedChartCarrierCore
end FoxNeuwirthOrderComplex
end NRR
namespace NRR
namespace FoxNeuwirthOrderComplex
namespace RefinedChartCarrierCore
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p : Nat}
noncomputable def maximalRefinementWord
    (N : Nat) (rho : RefinementWord p N) :
    Fin N → Equiv.Perm (Fin (p - 1 + 1)) :=
  fun k => Simplex.refinementIndexPerm (p := p) (rho k)
end RefinedChartCarrierCore
end FoxNeuwirthOrderComplex
end NRR


