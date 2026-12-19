-- Prove2me | Definitions.hex_27.hex_77.Def_P03_FourPieceRankModel
-- name    : P03_FourPieceRankModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:22:23.96032+00:00
-- url     : https://prove2.me/theorems/2777c659-04f2-52ec-9ad2-920868647213
-- title:
--   Explicit two-column factorizations over ZMod 2 for the four Boolean pieces
-- statement:
--   Embed the fixed 34 by 34 Boolean tables entrywise into ZMod 2. Define the two-column and two-row factors from the original Boolean vectors, and require each product to equal its specified piece with Matrix.rank at most two and zero diagonal.
-- source:
--   The public P03_FourPieceWitness supplies the concrete Boolean diagonals and reconstruction. The rank bounds follow from explicit matrix factorizations, Matrix.rank_mul_le_left and Matrix.rank_le_width.

import Definitions.hex_59.hex_df.Def_P03_FourPieceWitnessModel
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.Basic

namespace P03FourPieceRank
open P03FourPieces

abbrev Bits := Fin 34 → Bool
abbrev Table := Fin 34 → Fin 34 → Bool

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def mat (b : Table) : Matrix (Fin 34) (Fin 34) (ZMod 2) :=
  Matrix.of fun i j => bit (b i j)

def cols (u x : Bits) : Matrix (Fin 34) (Fin 2) (ZMod 2) :=
  Matrix.of fun i k => if k = 0 then bit (u i) else bit (x i)

def rows (v y : Bits) : Matrix (Fin 2) (Fin 34) (ZMod 2) :=
  Matrix.of fun k j => if k = 0 then bit (v j) else bit (y j)

def Piece (b : Table) (u v x y : Bits) : Prop :=
  mat b = cols u x * rows v y ∧ (mat b).rank ≤ 2 ∧ ∀ i, mat b i i = 0

def Statement : Prop :=
  Piece b0 u0 v0 u1 w ∧
  Piece b1 u1 (fun j => v1 j ^^ w j) u2 v2 ∧
  Piece b2 u3 v3 u4 w ∧
  Piece b3 u4 (fun j => v4 j ^^ w j) u5 v5 ∧
  mat b0 + mat b1 + mat b2 + mat b3 = mat orig

end P03FourPieceRank


