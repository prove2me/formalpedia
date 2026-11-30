-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.Bsup_le_BallS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:11:20.356683+00:00
-- url     : https://prove2.me/submissions/49b7926d-97ef-4abd-8065-0b76dc24f9b8

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.ExistsIdealDenominator
theorem _root_.solution (i : D.ntw.Tw) (j : ℕ) (b : Bool) : D.nexp.Bsup i j b ≤ BallS i j b := by
  rw [D.nth.Bsup_def, Submodule.span_le]
  exact fun f hf => hf.2
end Formalism.MainNotions.ExistsIdealDenominator
