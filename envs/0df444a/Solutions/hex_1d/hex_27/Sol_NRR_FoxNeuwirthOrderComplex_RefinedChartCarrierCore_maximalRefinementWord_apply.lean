-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore.maximalRefinementWord_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:10:17.580135+00:00
-- url     : https://prove2.me/submissions/a7da483f-6769-490a-ae2f-abb036692189

import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
import Definitions.hex_e5.hex_45.Def_NRR_PrimePolyhedron_FoxNeuwirth_MaximalFlagClassification
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_c8.hex_20.Def_NRR_PrimePolyhedron_FoxNeuwirth_PrimeOrbitCycle
import Definitions.hex_44.hex_21.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierCore

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
theorem _root_.solution
    (N : Nat) (rho : RefinementWord p N) (k : Fin N) :
    maximalRefinementWord N rho k = Simplex.refinementIndexPerm (p := p) (rho k) := rfl
end NRR.FoxNeuwirthOrderComplex.RefinedChartCarrierCore
