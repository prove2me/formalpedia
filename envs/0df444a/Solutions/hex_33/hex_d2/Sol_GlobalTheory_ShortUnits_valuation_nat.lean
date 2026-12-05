-- Prove2me | solution 1 for GlobalTheory.ShortUnits.valuation_nat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:18:08.870992+00:00
-- url     : https://prove2.me/submissions/d34a9b25-d580-42fa-be4c-bf1b33e46ae7

import Mathlib
import Definitions.hex_e4.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortValDesc
import Definitions.hex_3d.hex_59.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_ShortPlaceB
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_44.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_EqZeroOfComplex
import Definitions.hex_f2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CardFunLevQ
import Definitions.hex_01.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_LatticeTrivialAtPrimeIndicesAndUnits
import Definitions.hex_9a.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IsIntegralZpowOfPowEqOne
import Definitions.hex_8b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NotMemOfCoprime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ShortUnits
open GlobalTheory.LatticeIndex GlobalTheory.TrivLattice
variable {K : Type} [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K))
theorem solution {k : ℕ} (hk : (k : 𝓞 K) ∉ la.asIdeal) : la.valuation K (k : K) = 1 := by
  rw [← map_natCast (algebraMap (𝓞 K) K)]
  exact la.valuation_eq_one_iff_notMem.2 hk
