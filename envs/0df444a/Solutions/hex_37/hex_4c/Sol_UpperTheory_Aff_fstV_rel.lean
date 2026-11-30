-- Prove2me | solution 1 for UpperTheory.Aff.fstV_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:28:17.427523+00:00
-- url     : https://prove2.me/submissions/323eb529-cb8c-4d88-9fc7-465947bba626

import Mathlib
import Definitions.hex_91.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRing
import Definitions.hex_24.hex_69.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BothToSecondRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open UpperTheory UpperTheory.Aff
variable (D : Type) [CommRing D]
variable {D}
variable (D)
namespace UpperTheory.Aff
theorem _root_.solution (d : ℕ) : (fstV D d).Rel := by
  intro A _ x y h
  obtain ⟨h1, u, h2⟩ := h
  exact ⟨h1, u, funext fun j => congrFun h2 j.castSucc⟩
end UpperTheory.Aff
