-- Prove2me | solution 1 for GlobalTheory.CocycleDim.top_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T04:05:37.045482+00:00
-- url     : https://prove2.me/submissions/8e44ae96-9a4d-41c9-bd05-8b15ff7f5cad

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
namespace GlobalTheory.CocycleDim
theorem _root_.solution {E M : Type} [Field E] [AddCommGroup M] [Module E M] (B Z : Submodule E M) :
    (Z.comap Z.subtype).map (B.comap Z.subtype).mkQ = ⊤ := by
  rw [Submodule.comap_subtype_self, Submodule.map_top, Submodule.range_mkQ]
end GlobalTheory.CocycleDim
