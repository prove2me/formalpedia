-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision.integralCoefficient_eq_of_initial_and_bars_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:42:53.440055+00:00
-- url     : https://prove2.me/submissions/711ee181-9b6c-472f-8a31-a2adbe084ab7

import Definitions.hex_5e.hex_32.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopIncidenceComplex
import Definitions.hex_77.hex_58.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexChain
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_f0.hex_87.Def_NRR_PrimePolyhedron_FoxNeuwirth_TopFlagSubdivision
import Theorems.hex_ef.hex_c8.Thm_SphereOddDegree_RP_funext


set_option autoImplicit true
open NRR
open scoped BigOperators
variable {p : Nat}
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
namespace NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
theorem _root_.solution
    (s t : Simplex p (p - 1))
    (hzero : s 0 = t 0)
    (hbars : ∀ i : Fin (p - 1 + 1), (s i).bars = (t i).bars) :
    integralCoefficient s = integralCoefficient t := by
  unfold integralCoefficient
  rw [hzero]
  congr 1
  unfold barRemovalDeterminant
  congr 1
  funext r k
  unfold barDifferenceMatrix barIndicator
  rw [hbars k.castSucc, hbars k.succ]
end NRR.FoxNeuwirthOrderComplex.TopFlagSubdivision
