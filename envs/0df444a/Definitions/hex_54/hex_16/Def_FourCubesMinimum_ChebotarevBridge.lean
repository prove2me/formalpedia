-- Prove2me | Definitions.hex_54.hex_16.Def_FourCubesMinimum_ChebotarevBridge
-- name    : FourCubesMinimum_ChebotarevBridge
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T20:25:24.435235+00:00
-- url     : https://prove2.me/theorems/5416f035-2d19-5212-8f07-abd14bd823eb
-- title:
--   Density inputs for the minimum-parameter proof
-- statement:
--   For a number field K, this class packages two analytic assumptions: the prime counting function on all primes tends to infinity, and the Frobenius prime set of each conjugacy class in any finite Galois extension L/K has natural density equal to the class cardinality divided by the cardinality of the Galois group. The class records hypotheses, not an additional axiom.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/ChebotarevBridge.lean

import Definitions.hex_78.hex_8e.Def_TauCeti_NumberTheory_ArithmeticDirichletSeries_NaturalDensity
import Definitions.hex_87.hex_3c.Def_TauCeti_NumberTheory_Chebotarev_FrobeniusPrimeSet
import Mathlib.Topology.Algebra.Order.Field

set_option autoImplicit false


open Filter IsDedekindDomain
open scoped NumberField Topology Pointwise

namespace NumberField.Chebotarev

universe u

/-- The two analytic inputs already proved in the Prove2Me v4.33.1 environment. -/
class DensityInputs (K : Type u) [Field K] [NumberField K] : Prop where
  primeCount_unbounded : Tendsto (TauCeti.primeCount K Set.univ) atTop atTop
  frobenius_density (L : Type u) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
      (C : ConjClasses (L ≃ₐ[K] L)) :
      NumberField.Set.HasNaturalDensity (frobeniusPrimeSet K L C)
        ((Nat.card C.carrier : ℝ) / Nat.card (L ≃ₐ[K] L))







end NumberField.Chebotarev


