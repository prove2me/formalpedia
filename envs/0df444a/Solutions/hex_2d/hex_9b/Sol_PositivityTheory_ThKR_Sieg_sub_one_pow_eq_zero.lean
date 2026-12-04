-- Prove2me | solution 1 for PositivityTheory.ThKR.Sieg.sub_one_pow_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:29.255487+00:00
-- url     : https://prove2.me/submissions/7582a280-bc62-4cc3-924f-8ffd58298c99

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}
namespace PositivityTheory.ThKR.Sieg
theorem _root_.solution {B : Matrix (Fin k) (Fin k) R} (hB : B.BlockTriangular id) (hd : ∀ i, B i i = 1) :
    (B - 1) ^ k = 0 := by
  have key : ∀ m (i j : Fin k), j.val < i.val + m → ((B - 1) ^ m) i j = 0 := by
    intro m
    induction m with
    | zero =>
      intro i j hij
      rw [pow_zero, Matrix.one_apply_ne]
      intro e
      subst e
      omega
    | succ m ih =>
      intro i j hij
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l.val < i.val + m
      · rw [ih i l hl, zero_mul]
      · have hjl : j.val ≤ l.val := by omega
        rcases hjl.lt_or_eq with h' | h'
        · have hne : l ≠ j := fun e => by rw [e] at h'; exact lt_irrefl _ h'
          rw [Matrix.sub_apply, hB (show id j < id l from h'), Matrix.one_apply_ne hne, sub_zero, mul_zero]
        · have e : l = j := Fin.ext h'.symm
          rw [e, Matrix.sub_apply, hd, Matrix.one_apply_eq, sub_self, mul_zero]
  ext i j
  rw [key k i j (by omega), Matrix.zero_apply]
end PositivityTheory.ThKR.Sieg
