-- Prove2me | solution 1 for UpperTheory.N.rowN_of_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T02:02:51.373873+00:00
-- url     : https://prove2.me/submissions/0b07c2a8-b1f0-455e-8252-e6bc1a73a0bb

import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Definitions.hex_5c.hex_cf.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowTwo
import Definitions.hex_83.hex_5a.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThree
import Definitions.hex_d7.hex_54.Def_Development_AutomorphicArithmetic_ResidueCharacters_ThreeHost
import Definitions.hex_50.hex_13.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodReductionCondition
import Definitions.hex_7d.hex_1c.Def_Development_AutomorphicArithmetic_ResidueCharacters_ClosedOfAll
import Theorems.hex_eb.hex_62.Thm_UpperTheory_N_closed_of_all
import Theorems.hex_0c.hex_45.Thm_Formalism_MainNotions_G_ExtremalProjector_R1
import Theorems.hex_0a.hex_58.Thm_GlobalTheory_Fc_RL_At_of_row


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
namespace UpperTheory.N
theorem _root_.solution (h : ∀ {eps : ℝ} (Fm : FamP eps), BoundAtTwoAndThreeForFamily Fm) {hL : GlobalTheory.Published.LocalLanglandsGL} (p : GlobalTheory.Mem.Top.Bl.Prm hL) :
    GlobalTheory.Fc.RL.At p (fun Q L => GlobalTheory.Fc.R1.PredicateAtBundlePoints Q L fun 𝒞 => Closed 𝒞 fun Fm _ => BoundAtTwoAndThreeForFamily Fm) :=
  GlobalTheory.Fc.RL.At.of_row (GlobalTheory.Fc.Row.of_sel fun _ _ _ => closed_of_all _ fun Fm _ => h Fm)
end UpperTheory.N
