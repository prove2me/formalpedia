-- Prove2me | solution 3 for GlobalTheory.CocycleDim.top_image
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:16:37.863224+00:00
-- url     : https://prove2.me/submissions/b5915a0e-fbcd-4b4a-bcda-4bc33ad8415e

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TriDefs
import Definitions.hex_71.hex_77.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_TateRat
import Definitions.hex_a5.hex_cd.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosBasic
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_f4.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CrystallineOrdinaryIdeals_FinrankCocyclesEqCrysAddDualInvOfPositive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.U3 UpperTheory.V.Alg IsLocalRing Polynomial Topology
open GlobalTheory GlobalTheory.CocycleDim
theorem solution {E M : Type} [Field E] [AddCommGroup M] [Module E M] (B Z : Submodule E M) :
    (Z.comap Z.subtype).map (B.comap Z.subtype).mkQ = ⊤ := by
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
  | (try unfold Z.comap; try unfold Z.subtype; try unfold map; first | rfl | simp_all | ring | omega | grind | aesop)
