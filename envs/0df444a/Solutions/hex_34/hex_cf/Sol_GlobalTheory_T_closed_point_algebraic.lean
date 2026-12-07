-- Prove2me | solution 1 for GlobalTheory.T.closed_point_algebraic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:58:06.61524+00:00
-- url     : https://prove2.me/submissions/a5a8c0d9-233b-4a4f-8357-f30746eb0708

import Mathlib
import Definitions.hex_73.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraic
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_e4.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosedPointAlgebraicStatement
import Theorems.hex_95.hex_66.Thm_GlobalTheory_TrueGeo_ClosedAlg_isAlgPt_of_isClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (M : TrueGeo.Model Y) (x : Y.X), IsClosed ({x} : Set Y.X) → ArInt.IsAlgPt (M.j x) := by
  first | exact @GlobalTheory.TrueGeo.ClosedAlg.isAlgPt_of_isClosed | exact GlobalTheory.TrueGeo.ClosedAlg.isAlgPt_of_isClosed | (intros; apply GlobalTheory.TrueGeo.ClosedAlg.isAlgPt_of_isClosed <;> assumption)
end _root_.GlobalTheory.T
