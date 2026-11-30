-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.Simplex.continuous_refinedPoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:51:35.748978+00:00
-- url     : https://prove2.me/submissions/512f6033-4008-4906-8a75-c0ccdc3cd398

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
import Theorems.hex_24.hex_3e.Thm_NRR_IsPrimeEquivariant_comp


set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex.Simplex
variable (s : Simplex p (p - 1))
namespace NRR.FoxNeuwirthOrderComplex.Simplex
theorem _root_.solution (N : Nat) (rho : RefinementWord p N) :
    Continuous (s.refinedPoint N rho) :=
  (s.refinedContinuousMap N rho).continuous.comp
    (continuous_induced_rng.2 continuous_subtype_val)
end NRR.FoxNeuwirthOrderComplex.Simplex
