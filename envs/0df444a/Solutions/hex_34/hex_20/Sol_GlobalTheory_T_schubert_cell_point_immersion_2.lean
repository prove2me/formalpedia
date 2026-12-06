-- Prove2me | solution 2 for GlobalTheory.T.schubert_cell_point_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:03:25.229269+00:00
-- url     : https://prove2.me/submissions/94ca22de-b99f-42ab-b9fb-6a57d00a3e5c

import Mathlib
import Definitions.hex_2f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersion
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_55.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellPointImmersionStatement
import Theorems.hex_de.hex_40.Thm_GlobalTheory_FlagZ_isImmersion_plPt_cellGL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.FlagZ GlobalTheory.FlagPoly Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)), IsImmersion (plPt a l (cellGL a l w)) := by
  first | exact @GlobalTheory.FlagZ.isImmersion_plPt_cellGL | exact GlobalTheory.FlagZ.isImmersion_plPt_cellGL | (intros; apply GlobalTheory.FlagZ.isImmersion_plPt_cellGL <;> assumption)
end _root_.GlobalTheory.T
