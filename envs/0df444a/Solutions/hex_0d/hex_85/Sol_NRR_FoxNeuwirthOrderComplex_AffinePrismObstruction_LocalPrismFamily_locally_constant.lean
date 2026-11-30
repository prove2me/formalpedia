-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily.locally_constant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:07:15.944061+00:00
-- url     : https://prove2.me/submissions/c856faa4-2afd-452e-8e9a-104dae6010e9

import Definitions.hex_66.hex_51.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceAffineOrbitCount
import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_3d.hex_07.Def_NRR_PrimeRefinement_ProjectedZeroSet
import Definitions.hex_8d.hex_66.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffinePrismObstruction
import Theorems.hex_e3.hex_b7.Thm_NRR_FoxNeuwirthOrderComplex_AffinePrismObstruction_Transgression_zeroCount_eq
import Theorems.hex_69.hex_c7.Thm_NRR_FiniteIncidenceCycle_IndexHomotopy_zeroCount_eq


set_option autoImplicit true
open NRR
open scoped BigOperators
open Geometry
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction
open CoordinateAffineVertexMap
open NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily
namespace NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily
theorem _root_.solution
    {X : Type*} [TopologicalSpace X]
    {hp : Nat.Prime p} {carrier : Set X}
    (D : LocalPrismFamily hp carrier)
    (z : X) (hz : z ∈ carrierᶜ) :
    ∃ (U : Set X) (hUout : U ⊆ carrierᶜ),
      IsOpen U ∧ z ∈ U ∧
        ∀ (w : X) (hw : w ∈ U),
          D.value w (hUout hw) = D.value z hz := by
  obtain ⟨U, hUout, hUopen, hzU, hprism⟩ := D.local_prism z hz
  refine ⟨U, hUout, hUopen, hzU, ?_⟩
  intro w hw
  obtain ⟨H⟩ := hprism w hw
  exact H.zeroCount_eq.symm
end NRR.FoxNeuwirthOrderComplex.AffinePrismObstruction.LocalPrismFamily
