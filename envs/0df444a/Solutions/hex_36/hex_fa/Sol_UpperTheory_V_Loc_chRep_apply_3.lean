-- Prove2me | solution 3 for UpperTheory.V.Loc.chRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:30:59.5321+00:00
-- url     : https://prove2.me/submissions/cfb0aaf2-805c-4877-825a-610af0931a63

import Definitions.hex_28.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsInertiaInfiniteCyclotomic
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc
open Formalism.BasicNotions Formalism.BasicNotions.Loc UpperTheory.V.U3 ReciprocityTheory.Gal
variable {G B : Type} [Group G] [CommRing B]
theorem solution (a : G →* Bˣ) (g : G) (v : B) : chRep a g v = (a g : B) * v := by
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
