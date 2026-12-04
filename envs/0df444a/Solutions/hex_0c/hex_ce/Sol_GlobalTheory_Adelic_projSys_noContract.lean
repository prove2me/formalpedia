-- Prove2me | solution 1 for GlobalTheory.Adelic.projSys.noContract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:35:09.742615+00:00
-- url     : https://prove2.me/submissions/814e2e63-9e9d-46b8-8c38-6823bbbad9f3

import Mathlib
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_70.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_LocusEqTopOfDualPow
import Definitions.hex_7b.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsIsoGrCechMapPolyToGamma
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Theorems.hex_2a.hex_b9.Thm_GlobalTheory_Adelic_projSys_eq_of_sameImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.Points GlobalTheory.Twist GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable (k : Type) [Field k] (M : ℕ)
open GlobalTheory.Adelic.projSys
namespace GlobalTheory.Adelic.projSys
theorem _root_.solution (bd : Set (PSpace k M)) : (projSys k M).NoContract bd := fun C _ _ hC _ h => by
  have : Subsingleton C := ⟨fun a b => Subtype.ext (eq_of_sameImage k M (h _ a.2 _ b.2))⟩
  have := topologicalKrullDim_zero_of_discreteTopology C
  rw [hC] at this
  exact absurd this (by decide)
end GlobalTheory.Adelic.projSys
