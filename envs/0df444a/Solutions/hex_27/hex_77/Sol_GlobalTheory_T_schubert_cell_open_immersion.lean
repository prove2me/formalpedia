-- Prove2me | solution 1 for GlobalTheory.T.schubert_cell_open_immersion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:28:45.090838+00:00
-- url     : https://prove2.me/submissions/3dabec1c-5b1a-4113-9f1d-24a12fe70f9f

import Mathlib
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Mathlib
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_1e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersionStatement
import Theorems.hex_ff.hex_bb.Thm_GlobalTheory_isOpenImmersion_cell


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
theorem _root_.solution : ∀ (ι κ : Type) [Fintype ι] [Finite κ] (N : ℕ) (a : κ → ι) (l : κ → Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)), IsOpenImmersion (cell a l w) := by
  first | exact @GlobalTheory.isOpenImmersion_cell | exact GlobalTheory.isOpenImmersion_cell | (intros; apply GlobalTheory.isOpenImmersion_cell <;> assumption)
end _root_.GlobalTheory.T
