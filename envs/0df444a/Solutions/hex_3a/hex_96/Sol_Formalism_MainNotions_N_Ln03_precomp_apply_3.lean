-- Prove2me | solution 3 for Formalism.MainNotions.N.Ln03.precomp_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:44:01.345291+00:00
-- url     : https://prove2.me/submissions/ffe9bb4a-1b80-4963-8eb9-3be2389402a9

import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_96.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_LinkRing
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable (LL : Type) [Field LL] (l : ℕ) [Fact l.Prime]
theorem solution (s : ℕ) (a : (ZMod (l ^ (s + 1)))ˣ) (f : LevelStatements.Link.Ks LL l s) (ζ : Rs LL l s) :
    precomp LL l s a f ζ = f (powR LL l s a ζ) := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold precomp; try unfold powR; first | rfl | simp_all | ring | omega | grind | aesop)
