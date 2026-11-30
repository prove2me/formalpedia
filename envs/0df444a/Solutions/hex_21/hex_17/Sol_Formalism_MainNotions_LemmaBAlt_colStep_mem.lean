-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.colStep_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:00.259155+00:00
-- url     : https://prove2.me/submissions/8ce9d692-b03c-4cc0-a9e3-e4b10137209f

import Definitions.hex_cb.hex_4d.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftSubstitutionCoeffDivisible
import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (Sg : Subalgebra A R) (c : ℤ) (hP hN : ℕ) (x : Fin k → R) (Kv : Finset (Fin k) → R)
    (hx : ∀ b, x b ∈ Sg) (hK : ∀ J, Kv J ∈ Sg) (J : Finset (Fin k)) : colStep c hP hN x Kv J ∈ Sg := by
  have h1 : ∀ n : ℕ, ((-1 : R)) ^ n ∈ Sg := fun n => Sg.pow_mem (Sg.neg_mem Sg.one_mem) n
  unfold colStep wedgeR contrR
  split_ifs
  all_goals first
    | exact hK J
    | exact Sg.sum_mem fun m _ => Sg.mul_mem (Sg.mul_mem (h1 _) (hx m)) (hK _)
end Formalism.MainNotions.LemmaBAlt
