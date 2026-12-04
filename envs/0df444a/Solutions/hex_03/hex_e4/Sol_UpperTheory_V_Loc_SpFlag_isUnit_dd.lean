-- Prove2me | solution 1 for UpperTheory.V.Loc.SpFlag.isUnit_dd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:12:04.203664+00:00
-- url     : https://prove2.me/submissions/d3feb259-61ba-43f0-93dc-fce065429244

import Definitions.hex_bc.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsFirstOrderDeformationOfRZero
import Definitions.hex_01.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_SpFlag
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V.Loc UpperTheory.V.Alg UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.HV UpperTheory.V.Base IsLocalRing
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.SpFlag
open Polynomial
variable {R E : Type} [CommRing R] [CommRing E]
namespace UpperTheory.V.Loc.SpFlag
theorem _root_.solution {c : Fin 4 → R} (hd : ∀ i j, i ≠ j → IsUnit (c i - c j)) (i : Fin 4) : IsUnit (dd c i) := by
  unfold dd
  exact Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one
    (fun j hj => hd i j (Finset.ne_of_mem_erase hj).symm)
end UpperTheory.V.Loc.SpFlag
