-- Prove2me | Definitions.hex_46.hex_ca.Def_ThreeSumFull21fix4t6b
-- name    : ThreeSumFull21fix4t6b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:02:12.527863+00:00
-- url     : https://prove2.me/theorems/46cad636-33b3-5f99-9aff-a7c6e97fb60c
-- title:
--   ThreeSumFull21fix4t6b
-- statement:
--   ThreeSumFull21fix4t6b is a chunk of the three-sum development, importing the published server module Def_ThreeSumFull21fix4t6a and Mathlib. It executes one exact original-position triple test in the LightOriginalTripleRow section: the body program, its time cost, and its word size. $$\\mathrm{time}(n)=20\\cdot(n\\cdot n+n)+500$$ The time cost of the triple test is quadratic in the input size. Formalization Note: Definitions-chunk submission; predecessor import is the published SERVER module Def_ThreeSumFull21fix4t6a (job c365b386 PUBLISHED run444), following the keeper import graph.

import Definitions.hex_49.hex_39.Def_ThreeSumFull21fix4t6a
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightOriginalTripleRow (from Submission/Submission/ThreeSum/LightOriginalTripleRow.lean) -/

/-! # Execute one exact original-position triple test -/

namespace ThreeSum.LightOriginalTripleRow

open Light BruteTripleIndex

set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def body (pDivide : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDivide [v 2,v 1] 3 ) (Stmt.seq (
  .call pDivide [v 3,v 1] 4 ) (Stmt.seq (
  .set 5 ((Expr.op Op.sub (v 3 ) ( (Expr.op Op.mul (v 4 ) ( v 1))))) ) (Stmt.seq (
  .set 6 ((Expr.op Op.sub (v 2 ) ( (Expr.op Op.mul (v 3 ) ( v 1))))) ) (Stmt.seq (
  .set 7 (M ((Expr.op Op.add (v 0 ) ( v 4)))) ) (Stmt.seq (
  .set 8 (M ((Expr.op Op.add (v 0 ) ( v 5)))) ) (Stmt.seq (
  .set 9 (M ((Expr.op Op.add (v 0 ) ( v 6)))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (Expr.op Op.add (v 7 ) ( v 8 )) ( v 9))) ) (
  .ite ((Cond.eq (v 4 ) ( v 5))) (.set 0 (k 0))
    (.ite ((Cond.eq (v 4 ) ( v 6))) (.set 0 (k 0))
      (.ite ((Cond.eq (v 5 ) ( v 6))) (.set 0 (k 0))
        (.ite ((Cond.eq (v 10 ) ( k 0))) (.set 0 (k 1)) (.set 0 (k 0)))))
)))))))))

def time (n : ℕ) : ℕ := 20*(n*n+n)+500
def word (n U : ℕ) : ℕ := n^3+3*U+n+20

variable {lim : Limits} {P : Program}

end ThreeSum.LightOriginalTripleRow
end


