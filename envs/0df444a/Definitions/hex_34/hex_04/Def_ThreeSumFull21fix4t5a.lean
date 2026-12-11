-- Prove2me | Definitions.hex_34.hex_04.Def_ThreeSumFull21fix4t5a
-- name    : ThreeSumFull21fix4t5a
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T09:46:39.356465+00:00
-- url     : https://prove2.me/theorems/3404ae62-66f9-5e89-8d19-32b053ba7a7d
-- title:
--   ThreeSumFull21fix4t5a
-- statement:
--   ThreeSumFull21fix4t5a is the next chunk of the cont24 repair of the three-sum development, importing only the published Def_ThreeSumFull21fix4t4b module (with Mathlib). It contains the next encoded-color normalization unit, the former monolith split at section and declaration boundaries into finer chunks for server-feasible verification.

import Definitions.hex_48.hex_f0.Def_ThreeSumFull21fix4t4b
import Mathlib

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.LightEncodedColorPrimeHost (from Submission/Submission/ThreeSum/LightEncodedColorPrimeHost.lean) -/

/-! # Original selected color to its retained common prime and physical arrays -/

namespace ThreeSum.LightEncodedColorPrimeHost

open Light Scales BandScales ArithmeticStageBounds ColorClassLists EncodedColorLayout

set_option maxHeartbeats 3200000
set_option maxRecDepth 15000

def body (pNormalize pPrime : ℕ) : Stmt :=
  (Stmt.seq (
  .call pNormalize [v 0,v 1,v 2,v 3,v 4] 5 ) (Stmt.seq (
  .set 6 ((Expr.op Op.add (v 5 ) ( k 1))) ) (Stmt.seq (
  .set 7 (M (v 4)) ) (Stmt.seq (
  .set 8 (M ((Expr.op Op.add (v 4 ) ( k 1)))) ) (Stmt.seq (
  .set 9 (M ((Expr.op Op.add (v 4 ) ( k 2)))) ) (Stmt.seq (
  .set 10 (M ((Expr.op Op.add (v 4 ) ( k 3)))) ) (Stmt.seq (
  .set 11 (M ((Expr.op Op.add (v 4 ) ( k 4)))) ) (Stmt.seq (
  .set 12 (M ((Expr.op Op.add (v 4 ) ( k 5)))) ) (Stmt.seq (
  .set 13 (M ((Expr.op Op.add (v 4 ) ( k 6)))) ) (Stmt.seq (
  .set 14 (M ((Expr.op Op.add (v 2 ) ( k 17)))) ) (Stmt.seq (
  .set 15 (M ((Expr.op Op.add (v 2 ) ( k 14)))) ) (Stmt.seq (
  .set 16 (M ((Expr.op Op.add (v 2 ) ( k 18)))) ) (Stmt.seq (
  .call pPrime [v 7,v 8,v 9,v 10,v 11,v 12,v 14,v 13,v 15,v 16,v 6] 17 ) (
  .set 0 (v 6)
))))))))))))))

def joined : Program := ReportingHostRelocation.program LightEncodedColorNormalize.program LightEncodedColorPrime.program
def program : Program := joined ++ [body 45 70]

theorem program_length : program.length=72 := rfl

def time (k n : ℕ) : ℕ := LightEncodedColorNormalize.time n+BandPrimeCosts.timeBudget k n+1760

def space (free k n : ℕ) : ℕ := max (LightEncodedColorNormalize.space free n)
  (LightEncodedColorPrimeCore.space (prime free n (bandSize n)) (maxMod n) (bandSize n)
    (radix n) (primeWindow n) (n^k))

def word (k n : ℕ) : ℕ := max (LightEncodedColorNormalize.word n (n^k))
  (LightEncodedColorPrime.word (maxMod n) n n n (bandSize n) (radix n) (primeWindow n) (n^k))+
    bandSize n+radix n+primeWindow n+100

def depth (n : ℕ) : ℕ := max
  (LightBandRawAColor.depth (inputBits n+1) n (bandSize n)+3)
  (Nat.clog 2 (maxMod n)+11)

def inputTime (n U : ℕ) : ℕ := LightEncodedColorNormalize.time n+
  LightEncodedColorPrime.time (maxMod n) n n n (bandSize n) (radix n) (primeWindow n) U+600

def inputSpace (free n U : ℕ) : ℕ := max (LightEncodedColorNormalize.space free n)
  (LightEncodedColorPrimeCore.space (prime free n (bandSize n)) (maxMod n) (bandSize n)
    (radix n) (primeWindow n) U)

def inputWord (n U : ℕ) : ℕ := max (LightEncodedColorNormalize.word n U)
  (LightEncodedColorPrime.word (maxMod n) n n n (bandSize n) (radix n) (primeWindow n) U)+
    bandSize n+radix n+primeWindow n+100


variable {lim : Limits} {d : ℕ}

end ThreeSum.LightEncodedColorPrimeHost
end


