-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.PH.posc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:01:48.639605+00:00
-- url     : https://prove2.me/submissions/c3ba714d-c888-4186-bb1b-17c2c65835d1

import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Definitions.hex_71.hex_7a.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_AntitoneOfAppend
import Definitions.hex_b9.hex_ad.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NotCostlyZero
import Theorems.hex_a0.hex_0c.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_stepC
import Theorems.hex_85.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_not_costly_zero
import Theorems.hex_4f.hex_3b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_PH_costly_succ
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {N K : ℕ}
variable {vecc : Fin N → Bool} {B : Fin N → ℕ} {ka : Fin (N + 1) → Fin K → ℤ} {nu : ℕ → ℤ}
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
namespace PH
theorem _root_.solution (h : PH vecc B ka nu) (LL : LiftLetters (Fin (N + 1))) (hvs : ∀ i : Fin N, LL.vec i.succ = vecc i)
    (hpos : ∀ i i' : Fin (N + 1), i < i' → LL.vec i' = true → LL.pos i < LL.pos i') (c : ℤ) :
    ∀ i i' : Fin (N + 1), i < i' → IsUsed (muP nu ka) c i → IsCostly (muP nu ka) c i' → LL.pos i < LL.pos i' := by
  intro i i' hii' _ hc
  apply hpos i i' hii'
  induction i' using Fin.cases with
  | zero => exact absurd hc (h.not_costly_zero c)
  | succ k =>
    rw [hvs]
    rw [h.costly_succ] at hc
    cases hv : vecc k
    · have := (h.stepC k hv c).1
      exfalso
      omega
    · rfl
end PH
end Formalism.MainNotions.ColumnSystems.Pf.Col
