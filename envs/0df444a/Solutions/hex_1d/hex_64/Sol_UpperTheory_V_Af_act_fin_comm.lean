-- Prove2me | solution 1 for UpperTheory.V.Af.act_fin_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:18:08.882552+00:00
-- url     : https://prove2.me/submissions/c4e7e12f-3eba-42a9-8a3b-a947cc28592a

import Mathlib
import Definitions.hex_33.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_HasCohomology
import Definitions.hex_4e.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ConjSep
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_30.hex_79.Thm_GlobalTheory_CuspRep_lie_rt_fin
import Theorems.hex_ca.hex_9a.Thm_UpperTheory_V_TR_lie_rt_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.LFun
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace UpperTheory.V.Af
theorem _root_.solution (k : GL (Fin a) (Af E)) (o : Op E a) (ho : ∀ k', o ≠ .fin k') :
    act o * act (.fin k) = act (.fin k) * act o := by
  cases o with
  | fin k' => exact (ho k' rfl).elim
  | cpt u =>
    change rt E a _ * rt E a _ = rt E a _ * rt E a _
    rw [← map_mul, ← map_mul]
    exact congrArg _ (infGL_comm _ _)
  | lie X => exact lie_rt_fin X k
end UpperTheory.V.Af
