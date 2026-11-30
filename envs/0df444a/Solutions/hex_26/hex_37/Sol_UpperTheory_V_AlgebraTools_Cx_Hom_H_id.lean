-- Prove2me | solution 1 for UpperTheory.V.AlgebraTools.Cx.Hom.H_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:10.945782+00:00
-- url     : https://prove2.me/submissions/cf08f204-f53a-46e3-9b79-fc6b28f647b7

import Mathlib
import Definitions.hex_b9.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ContinuousContractNth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.AlgebraTools
attribute [instance] Cx.grp Cx.mod
open UpperTheory.V.AlgebraTools.Cx
variable {A : Type} [CommRing A]
open UpperTheory.V.AlgebraTools.Cx.Hom
variable {K L N : Cx A}
namespace UpperTheory.V.AlgebraTools.Cx.Hom
theorem _root_.solution (n : ℕ) (x : K.H n) : (Hom.id K).H n x = x :=
  Submodule.Quotient.induction_on _ x fun _ => rfl
end UpperTheory.V.AlgebraTools.Cx.Hom
