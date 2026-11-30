-- Prove2me | solution 1 for GlobalTheory.CM.Indep.finrank_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T08:51:50.084432+00:00
-- url     : https://prove2.me/submissions/e327bda3-6df8-494d-b926-aeab5161148d

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralTangentVectorCoordinates
import Definitions.hex_30.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignatureStatement
import Definitions.hex_15.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ISupRangeDifferentialEqTopOfJointlyOntoStatement
import Definitions.hex_67.hex_74.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_InjectiveOfSumEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.Indep
variable {K V J : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Fintype J]
namespace GlobalTheory.CM.Indep
theorem _root_.solution {N : J → Submodule K V} (h : ⨆ i, N i = ⊤) :
    Module.finrank K V ≤ ∑ i, Module.finrank K (N i) := by
  classical
  have hs : Function.Surjective (DirectSum.coeLinearMap N) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, h]
  rw [← Module.finrank_directSum]
  exact LinearMap.finrank_le_finrank_of_surjective hs
end GlobalTheory.CM.Indep
