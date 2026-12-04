-- Prove2me | solution 1 for CompanionTheory.PRW.ACWD.finExt_isClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T06:20:48.117114+00:00
-- url     : https://prove2.me/submissions/a9876c13-61f8-40a8-b9f1-14caf60c644c

import Mathlib
import Definitions.hex_24.hex_48.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_UnitPart
import Definitions.hex_83.hex_f7.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_CrystallineUnitParts_FinExtIsClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc
open GlobalTheory.HeckeGal Polynomial
open CompanionTheory CompanionTheory.PRW CompanionTheory.PRW.ACWD
variable {E : Type} [Field E] [NumberField E] {l : ℕ} [Fact l.Prime]
namespace CompanionTheory.PRW.ACWD
theorem _root_.solution (L : FinExt l) : IsClosed (L.1 : Set (Qbar l)) := by
  have := L.2
  exact L.1.toSubalgebra.toSubmodule.closed_of_finiteDimensional
end CompanionTheory.PRW.ACWD
