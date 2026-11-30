-- Prove2me | solution 1 for GlobalTheory.LamTie.TeichTriv.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:50:20.452189+00:00
-- url     : https://prove2.me/submissions/96202b06-8eaa-40c4-b280-328f9b75521a

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
variable {R : Ranks} (H : Formalism.BasicNotions.Host R)
variable {H} {χ χ' : Formalism.L2.Host.HChar H.E}
open GlobalTheory.LamTie.TeichTriv
namespace GlobalTheory.LamTie.TeichTriv
theorem _root_.solution (h : TeichTriv H χ) (h' : TeichTriv H χ') : TeichTriv H (χ * χ') := fun w hw x hx => by
  rw [HChar.loc_mul, h w hw x hx, h' w hw x hx, one_mul]
end GlobalTheory.LamTie.TeichTriv
