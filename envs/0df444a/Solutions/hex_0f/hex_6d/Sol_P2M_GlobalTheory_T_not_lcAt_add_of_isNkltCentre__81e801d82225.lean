-- Prove2me | solution 1 for P2M_GlobalTheory_T_not_lcAt_add_of_isNkltCentre__81e801d82225
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:47:39.066771+00:00
-- url     : https://prove2.me/submissions/e176c399-958f-4faf-a684-377327dcfbb9

import Mathlib
import Definitions.hex_87.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotLcAtAddOfIsNkltCentre
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
import Definitions.hex_ce.hex_87.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PointSeparationPair_dc3de5feb595dd3f
import Definitions.hex_ba.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NotLcAtAddOfIsNkltCentreStatement
import Theorems.hex_7f.hex_a5.Thm_GlobalTheory_PairStep_not_lcAt_add_of_isNkltCentre

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep
set_option maxHeartbeats 1000000
theorem solution : ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X] [GlobalTheory.IsNormalScheme X] (p : X ⟶ Sp ℂ) (n : ℕ), IsProjOver p → topologicalKrullDim X = n → ∀ (Γ A : X → ℚ) (z x : X), IsNkltCentre p n Γ z → IsQCart A → ¬ Off A z → z ⤳ x → ¬ LcAt p n (Γ + A) x := by
  first | exact @GlobalTheory.PairStep.not_lcAt_add_of_isNkltCentre | exact GlobalTheory.PairStep.not_lcAt_add_of_isNkltCentre | (intros; apply GlobalTheory.PairStep.not_lcAt_add_of_isNkltCentre <;> assumption)
