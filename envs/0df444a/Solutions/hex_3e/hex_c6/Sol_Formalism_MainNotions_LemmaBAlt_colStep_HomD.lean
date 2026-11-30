-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.colStep_HomD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:12:06.158131+00:00
-- url     : https://prove2.me/submissions/568a8911-987b-44bb-aeda-0a0a72c35fe5

import Definitions.hex_0e.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ColumnKernelComponentsIntegral
import Definitions.hex_15.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_LiftedColumnMultidegree
import Theorems.hex_62.hex_3d.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sum
import Theorems.hex_bd.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_HomD_mul
import Theorems.hex_7a.hex_db.Thm_Formalism_MainNotions_LemmaBAlt_HomD_sign
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
variable {R : Type*} [CommRing R] {N k : ℕ}
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (c : ℤ) (hP hN : ℕ) (hne : hP ≠ hN) (i : Fin N) (d : Fin N → ℕ)
    (x : Fin k → MvPolynomial (Fin N × Fin k) R) (Kv : Finset (Fin k) → MvPolynomial (Fin N × Fin k) R)
    (hx : ∀ b, HomD (eI i) (x b)) (hK : ∀ J, HomD d (Kv J)) (J : Finset (Fin k)) :
    HomD (eI i + d) (colStep c hP hN x Kv J) := by
  have hw : HomD (eI i + d) (wedgeR x Kv J) := by
    unfold wedgeR
    exact HomD.sum _ _ fun m _ => ((hx m).sign _).mul (hK _)
  have hc : HomD (eI i + d) (contrR x Kv J) := by
    unfold contrR
    exact HomD.sum _ _ fun m _ => ((hx m).sign _).mul (hK _)
  unfold colStep
  split_ifs
  all_goals first | exact hw | exact hc | exact (hne (by omega)).elim
end Formalism.MainNotions.LemmaBAlt
