-- Prove2me | solution 1 for GlobalTheory.T.common_refinement_of_cover_and_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:16:23.497978+00:00
-- url     : https://prove2.me/submissions/46720916-98d8-4806-83d0-56418746678c

import Mathlib
import Definitions.hex_27.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModel
import Mathlib
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModelInducesRootMetric
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Definitions.hex_64.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRefinementOfCoverAndModelStatement
import Theorems.hex_c4.hex_6a.Thm_GlobalTheory_Mean4O_CoverDom_exists_cover_dominating
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (M : TrueGeo.Model Y), ∃ (V' : Cover Y) (a : V'.X ⟶ V.X) (g : V'.G ⟶ V.G) (b : V'.X ⟶ M.X), a ≫ V.p = V'.p ∧ b ≫ M.p = V'.p ∧ V'.j ≫ a = g ≫ V.j ∧ g ≫ V.π = V'.π ∧ g (genericPoint V'.G) = genericPoint V.G ∧ V'.j ≫ b = V'.π ≫ M.j := by
  first | exact @GlobalTheory.Mean4O.CoverDom.exists_cover_dominating | exact GlobalTheory.Mean4O.CoverDom.exists_cover_dominating | (intros; apply GlobalTheory.Mean4O.CoverDom.exists_cover_dominating <;> assumption)
end _root_.GlobalTheory.T
