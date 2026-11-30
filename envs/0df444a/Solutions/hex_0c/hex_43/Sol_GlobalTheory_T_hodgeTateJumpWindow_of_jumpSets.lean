-- Prove2me | solution 1 for GlobalTheory.T.hodgeTateJumpWindow_of_jumpSets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:58:58.736128+00:00
-- url     : https://prove2.me/submissions/c7a51163-9efc-4923-a351-f34090b1ce90

import Mathlib
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpWindowOfJumpSets
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_c3.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JumpWindow
import Definitions.hex_f1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgeTateJumpWindowOfJumpSetsStatement
import Theorems.hex_08.hex_ba.Thm_GlobalTheory_BlockWindow_jumpWindow_of_jumpSets


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (large₂ : SizeData₂ D), AdmissibleParameterJ.JumpConditions large₂ → EmbeddingTypeJumps.ParametersPolynomiallyBounded large₂ → D.R.t ≤ ⌊2 * large₂.sc.b⌋₊ ∧ ∀ (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → ∀ π : D.nd.X i, GlobalTheory.BlockWindow.JumpWindow D i r π ⌊2 * large₂.sc.b⌋₊ := by
  first | exact @GlobalTheory.BlockWindow.jumpWindow_of_jumpSets | exact GlobalTheory.BlockWindow.jumpWindow_of_jumpSets | (intros; apply GlobalTheory.BlockWindow.jumpWindow_of_jumpSets <;> assumption)
end _root_.GlobalTheory.T
