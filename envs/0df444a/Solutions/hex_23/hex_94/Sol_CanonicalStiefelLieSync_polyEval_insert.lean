-- Prove2me | solution 1 for CanonicalStiefelLieSync.polyEval_insert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T20:17:48.559011+00:00
-- url     : https://prove2.me/submissions/e5357e0c-8718-4286-81cc-2ef8b0250f31

import Definitions.hex_bb.hex_ef.Def_CanonicalStiefelLieSync_9GNAQ9
import Theorems.hex_8b.hex_d7.Thm_CanonicalStiefelLieSync_monCmp_eq
import Theorems.hex_93.hex_b5.Thm_CanonicalStiefelLieSync_polyEval_cons

open CanonicalStiefelLieSync CanonicalStiefelLieSync.ZC CanonicalStiefelLieSync.ZQ CanonicalStiefelLieSync.Expr4 CanonicalStiefelLieSync.Z5

theorem solution (m : Mon4) (c : Int) (p : Poly4) (x0 x1 x2 x3 : Int) :
    polyEval (polyInsert m c p) x0 x1 x2 x3 = c * monEval m x0 x1 x2 x3 + polyEval p x0 x1 x2 x3 := by
  induction p with
  | nil => simp [polyInsert, polyEval_cons, polyEval]
  | cons hd tl ih =>
    rcases hd with ⟨m', c'⟩
    simp only [polyInsert]
    cases hcmp : monCmp m m'
    · simp only [polyEval_cons, polyEval]
    · have hm : m = m' := monCmp_eq m m' hcmp
      subst hm
      simp only [polyEval_cons, polyEval]
      rw [Int.add_mul, Int.add_assoc]
    · simp only [polyEval, ih]
      rw [← Int.add_assoc, Int.add_comm (c' * monEval m' x0 x1 x2 x3), Int.add_assoc]
