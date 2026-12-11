-- Prove2me | Definitions.hex_0f.hex_36.Def_ThreeSumFull21fix4t4a
-- name    : ThreeSumFull21fix4t4a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:39:30.656344+00:00
-- url     : https://prove2.me/theorems/0f36e88b-b445-5f79-8c04-517524327d9e
-- title:
--   ThreeSumFull21fix4t4a
-- statement:
--   ThreeSumFull21fix4t4a is the next chunk of the cont24 repair of the three-sum development, importing only the published Def_ThreeSumFull21fix4t3b module (with Mathlib). It contains the light encoded-color normalization preamble unit, splitting the former monolith at section and declaration boundaries for server-feasible verification.

import Definitions.hex_6a.hex_76.Def_ThreeSumFull21fix4t3b
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightEncodedColorNormalize (from Submission/Submission/ThreeSum/LightEncodedColorNormalize.lean) -/

/-! # Selected-color normalization from actual parameter and color rows -/

namespace ThreeSum.LightEncodedColorNormalize

open Light Scales BandScales ColorClassLists EncodedColorLayout EncodedColorNormalizedData

set_option maxHeartbeats 2600000
set_option maxRecDepth 14000

/-- src,n,parameter header,color row,first free address. -/
def body (pLayout pColor : ℕ) : Stmt :=
  (Stmt.seq (
  .set 5 ((Expr.op Op.add (M (v 2) ) ( k 1))) ) (Stmt.seq (
  .set 6 (M ((Expr.op Op.add (v 2 ) ( k 17)))) ) (Stmt.seq (
  .call pLayout [v 1,v 6,v 4] 7 ) (Stmt.seq (
  .set 8 ((Expr.op Op.add (v 4 ) ( k 8))) ) (Stmt.seq (
  .set 9 ((Expr.op Op.add (v 8 ) ( v 1))) ) (Stmt.seq (
  .set 10 ((Expr.op Op.add (Expr.op Op.add (v 9 ) ( v 1 )) ( k 1))) ) (Stmt.seq (
  .set 11 ((Expr.op Op.add (Expr.op Op.add (v 10 ) ( v 1 )) ( k 1))) ) (Stmt.seq (
  .set 12 (M (v 4)) ) (Stmt.seq (
  .set 13 (M ((Expr.op Op.add (v 4 ) ( k 1)))) ) (Stmt.seq (
  .set 14 (M ((Expr.op Op.add (v 4 ) ( k 2)))) ) (Stmt.seq (
  .set 15 (M ((Expr.op Op.add (v 4 ) ( k 3)))) ) (Stmt.seq (
  .set 16 (M ((Expr.op Op.add (v 4 ) ( k 4)))) ) (Stmt.seq (
  .set 17 (M ((Expr.op Op.add (v 4 ) ( k 5)))) ) (Stmt.seq (
  .set 18 (M ((Expr.op Op.add (v 4 ) ( k 6)))) ) (Stmt.seq (
  .set 19 (M ((Expr.op Op.add (v 4 ) ( k 7)))) ) (Stmt.seq (
  .set 20 ((Expr.op Op.add (Expr.op Op.add (v 17 ) ( k 2 )) ( (Expr.op Op.mul (k 2 ) ( v 1))))) ) (Stmt.seq (
  .set 21 (M (v 3)) ) (Stmt.seq (
  .set 22 (M ((Expr.op Op.add (v 3 ) ( k 1)))) ) (Stmt.seq (
  .set 23 (M ((Expr.op Op.add (v 3 ) ( k 2)))) ) (Stmt.seq (
  .set 24 (M ((Expr.op Op.add (v 3 ) ( k 3)))) ) (Stmt.seq (
  .set 25 (M ((Expr.op Op.add (v 3 ) ( k 4)))) ) (Stmt.seq (
  .set 26 (M ((Expr.op Op.add (v 3 ) ( k 5)))) ) (Stmt.seq (
  .call pColor [v 0,v 1,v 5,v 21,v 22,v 23,v 24,v 25,v 26,v 8,v 9,v 10,v 11,v 6,
    v 12,v 13,v 14,v 15,v 16,v 17,v 20,v 18,v 19] 27 ) (Stmt.seq (
  .store (v 7) (v 27) ) (
  .set 0 (v 7)
)))))))))))))))))))))))))

def program : Program := LightBandRawAColor.program ++ [LightEncodedColorLayout.body 9,body 44 43]

theorem program_length : program.length=46 := rfl

def time (n : ℕ) : ℕ := LightEncodedColorLayout.time n (bandSize n)+
  LightBandRawAColor.time (inputBits n+1) n (bandSize n)+1200

def space (free n : ℕ) : ℕ :=
  LightBandRawAColor.space (tables free n) (vals free n (bandSize n)) (inputBits n+1) n (bandSize n)+1

def word (n U : ℕ) : ℕ :=
  LightBandRawAColor.word (inputBits n+1) n (bandSize n) U+
    LightEncodedColorLayout.word n (bandSize n)+(inputBits n+1)+100


variable {lim : Limits} {d : ℕ}

end ThreeSum.LightEncodedColorNormalize
end


