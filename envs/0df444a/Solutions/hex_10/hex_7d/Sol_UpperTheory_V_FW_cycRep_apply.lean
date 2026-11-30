-- Prove2me | solution 1 for UpperTheory.V.FW.cycRep_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:38:07.987077+00:00
-- url     : https://prove2.me/submissions/f8739362-c72a-4090-ab64-b0fd0e5451c0

import Definitions.hex_61.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_TwSingle
import Definitions.hex_8a.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_StickelbergerTheorem_StickelbergerAt
import Definitions.hex_1e.hex_e0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_FerreroWashingtonIndex_CycRepApply
import Theorems.hex_a1.hex_30.Thm_UpperTheory_V_Stick_clRep_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.V.Kum UpperTheory.V.Stick
open UpperTheory UpperTheory.V UpperTheory.V.FW
variable (M : ℕ) [NeZero M] (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {M} ℚ L]
namespace UpperTheory.V.FW
theorem _root_.solution (t : (ZMod M)ˣ) (x : Cl L) :
    cycRep M L t (Additive.ofMul x) = Additive.ofMul (clA M L t x) := by
  rw [cycRep, MonoidHom.comp_apply, MonoidHom.comp_apply, invMonoidHom_apply, MulEquiv.coe_toMonoidHom, map_inv, clRep_apply]
  rfl
end UpperTheory.V.FW
