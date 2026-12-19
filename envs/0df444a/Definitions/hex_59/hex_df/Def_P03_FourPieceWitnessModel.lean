-- Prove2me | Definitions.hex_59.hex_df.Def_P03_FourPieceWitnessModel
-- name    : P03_FourPieceWitnessModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:11:55.639025+00:00
-- url     : https://prove2.me/theorems/59dfea1d-dc12-5abb-bb07-165329e31872
-- title:
--   An explicit 34 by 34 Boolean matrix and four two-term pieces
-- statement:
--   Twelve Boolean vectors u0 through u5 and v0 through v5 on Fin 34 define orig by the XOR of six outer products. The correction vector w is supported on indices 30 and 32. Each of b0, b1, b2, b3 is given explicitly as the XOR of two Boolean outer products.
-- source:
--   Historical P13 workbench A/P03-explicit-four-blocks-211300/Proof.lean, P03FourPieces.diagonalsZero and P03FourPieces.reconstruct (SHA-256 c7062477361a2cd829a843ff88d947f653b511165f7ec0a768d534d67cd0896e). The accompanying README cites research-archive/math-seats/live/2026-12-08/P03-20261208T210730Z.jsonl at 4a0e19cbc09b909e3d46e30dd9013b6ea6d40909.

import Std

namespace P03FourPieces

def u0 (i : Fin 34) : Bool := (i.val == 0) || (i.val == 1) || (i.val == 2) || (i.val == 3) || (i.val == 4) || (i.val == 30)
def u1 (i : Fin 34) : Bool := (i.val == 5) || (i.val == 6) || (i.val == 7) || (i.val == 8) || (i.val == 9) || (i.val == 30) || (i.val == 31)
def u2 (i : Fin 34) : Bool := (i.val == 10) || (i.val == 11) || (i.val == 12) || (i.val == 13) || (i.val == 14) || (i.val == 31)
def u3 (i : Fin 34) : Bool := (i.val == 15) || (i.val == 16) || (i.val == 17) || (i.val == 18) || (i.val == 19) || (i.val == 32)
def u4 (i : Fin 34) : Bool := (i.val == 20) || (i.val == 21) || (i.val == 22) || (i.val == 23) || (i.val == 24) || (i.val == 32) || (i.val == 33)
def u5 (i : Fin 34) : Bool := (i.val == 25) || (i.val == 26) || (i.val == 27) || (i.val == 28) || (i.val == 29) || (i.val == 33)
def v0 (i : Fin 34) : Bool := (i.val == 5) || (i.val == 10) || (i.val == 15) || (i.val == 20) || (i.val == 25) || (i.val == 30)
def v1 (i : Fin 34) : Bool := (i.val == 0) || (i.val == 11) || (i.val == 16) || (i.val == 21) || (i.val == 26) || (i.val == 30) || (i.val == 31)
def v2 (i : Fin 34) : Bool := (i.val == 1) || (i.val == 6) || (i.val == 17) || (i.val == 22) || (i.val == 27) || (i.val == 31)
def v3 (i : Fin 34) : Bool := (i.val == 2) || (i.val == 7) || (i.val == 12) || (i.val == 23) || (i.val == 28) || (i.val == 32)
def v4 (i : Fin 34) : Bool := (i.val == 3) || (i.val == 8) || (i.val == 13) || (i.val == 18) || (i.val == 29) || (i.val == 32) || (i.val == 33)
def v5 (i : Fin 34) : Bool := (i.val == 4) || (i.val == 9) || (i.val == 14) || (i.val == 19) || (i.val == 24) || (i.val == 33)
def w (j : Fin 34) : Bool := j.val == 30 || j.val == 32
def prod (u v : Bool) : Bool := u && v
def orig (i j : Fin 34) : Bool :=
  (prod (u0 i) (v0 j)) ^^ (prod (u1 i) (v1 j)) ^^ (prod (u2 i) (v2 j)) ^^
  (prod (u3 i) (v3 j)) ^^ (prod (u4 i) (v4 j)) ^^ (prod (u5 i) (v5 j))
def b0 (i j : Fin 34) : Bool := prod (u0 i) (v0 j) ^^ prod (u1 i) (w j)
def b1 (i j : Fin 34) : Bool := prod (u1 i) (v1 j ^^ w j) ^^ prod (u2 i) (v2 j)
def b2 (i j : Fin 34) : Bool := prod (u3 i) (v3 j) ^^ prod (u4 i) (w j)
def b3 (i j : Fin 34) : Bool := prod (u4 i) (v4 j ^^ w j) ^^ prod (u5 i) (v5 j)

def Statement : Prop :=
  (∀ i : Fin 34, b0 i i = false ∧ b1 i i = false ∧ b2 i i = false ∧ b3 i i = false) ∧
  (∀ i j : Fin 34, b0 i j ^^ b1 i j ^^ b2 i j ^^ b3 i j = orig i j)

end P03FourPieces


