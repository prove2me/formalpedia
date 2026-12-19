-- Prove2me | solution 1 for KrennGu.NoGo64.pureCore_class_19
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-12-18T21:08:02.021255+00:00
-- url     : https://prove2.me/submissions/c2ba60d4-5b3a-4fb7-93b1-9e2b326e18e6

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_58.hex_ef.Def_KrennGu_EqSystem
import Definitions.hex_26.hex_05.Def_KrennGu_NoGo64_Core
import Definitions.hex_d5.hex_29.Def_KrennGu_NoGo64_Bridge

set_option autoImplicit false

namespace KrennGu.NoGo64

def cls19_S : Fin 6 → Fin 6 := mkS 0 0 0 5 5 5
def cls19_a0 : Nat := 35
def cls19_a1 : Nat := 35
def cls19_a2 : Nat := 28672
def cls19_a3 : Nat := 28672
def cls19_o0 : List Nat := [16896, 9216, 6144, 16448, 8320, 4352, 16388, 2180, 1284, 8200, 2120, 776, 4112, 1104, 656]
def cls19_o1 : List Nat := [16896, 9216, 6144, 16448, 8320, 4352, 16388, 2180, 1284, 8200, 2120, 776, 4112, 1104, 656]
def cls19_o2 : List Nat := [513, 1025, 2049, 66, 130, 258, 36, 2180, 1284, 40, 2120, 776, 48, 1104, 656]
def cls19_o3 : List Nat := [513, 1025, 2049, 66, 130, 258, 36, 2180, 1284, 40, 2120, 776, 48, 1104, 656]
def cls19_aut : List (P6 × P4) := [
  ((0,1,2,3,4,5), (0,1,2,3)),
  ((0,1,2,3,4,5), (0,1,3,2)),
  ((0,1,2,3,4,5), (1,0,2,3)),
  ((0,1,2,3,4,5), (1,0,3,2)),
  ((0,1,2,3,5,4), (0,1,2,3)),
  ((0,1,2,3,5,4), (0,1,3,2)),
  ((0,1,2,3,5,4), (1,0,2,3)),
  ((0,1,2,3,5,4), (1,0,3,2)),
  ((0,1,2,4,3,5), (0,1,2,3)),
  ((0,1,2,4,3,5), (0,1,3,2)),
  ((0,1,2,4,3,5), (1,0,2,3)),
  ((0,1,2,4,3,5), (1,0,3,2)),
  ((0,1,2,4,5,3), (0,1,2,3)),
  ((0,1,2,4,5,3), (0,1,3,2)),
  ((0,1,2,4,5,3), (1,0,2,3)),
  ((0,1,2,4,5,3), (1,0,3,2)),
  ((0,1,2,5,3,4), (0,1,2,3)),
  ((0,1,2,5,3,4), (0,1,3,2)),
  ((0,1,2,5,3,4), (1,0,2,3)),
  ((0,1,2,5,3,4), (1,0,3,2)),
  ((0,1,2,5,4,3), (0,1,2,3)),
  ((0,1,2,5,4,3), (0,1,3,2)),
  ((0,1,2,5,4,3), (1,0,2,3)),
  ((0,1,2,5,4,3), (1,0,3,2)),
  ((0,2,1,3,4,5), (0,1,2,3)),
  ((0,2,1,3,4,5), (0,1,3,2)),
  ((0,2,1,3,4,5), (1,0,2,3)),
  ((0,2,1,3,4,5), (1,0,3,2)),
  ((0,2,1,3,5,4), (0,1,2,3)),
  ((0,2,1,3,5,4), (0,1,3,2)),
  ((0,2,1,3,5,4), (1,0,2,3)),
  ((0,2,1,3,5,4), (1,0,3,2)),
  ((0,2,1,4,3,5), (0,1,2,3)),
  ((0,2,1,4,3,5), (0,1,3,2)),
  ((0,2,1,4,3,5), (1,0,2,3)),
  ((0,2,1,4,3,5), (1,0,3,2)),
  ((0,2,1,4,5,3), (0,1,2,3)),
  ((0,2,1,4,5,3), (0,1,3,2)),
  ((0,2,1,4,5,3), (1,0,2,3)),
  ((0,2,1,4,5,3), (1,0,3,2)),
  ((0,2,1,5,3,4), (0,1,2,3)),
  ((0,2,1,5,3,4), (0,1,3,2)),
  ((0,2,1,5,3,4), (1,0,2,3)),
  ((0,2,1,5,3,4), (1,0,3,2)),
  ((0,2,1,5,4,3), (0,1,2,3)),
  ((0,2,1,5,4,3), (0,1,3,2)),
  ((0,2,1,5,4,3), (1,0,2,3)),
  ((0,2,1,5,4,3), (1,0,3,2)),
  ((1,0,2,3,4,5), (0,1,2,3)),
  ((1,0,2,3,4,5), (0,1,3,2)),
  ((1,0,2,3,4,5), (1,0,2,3)),
  ((1,0,2,3,4,5), (1,0,3,2)),
  ((1,0,2,3,5,4), (0,1,2,3)),
  ((1,0,2,3,5,4), (0,1,3,2)),
  ((1,0,2,3,5,4), (1,0,2,3)),
  ((1,0,2,3,5,4), (1,0,3,2)),
  ((1,0,2,4,3,5), (0,1,2,3)),
  ((1,0,2,4,3,5), (0,1,3,2)),
  ((1,0,2,4,3,5), (1,0,2,3)),
  ((1,0,2,4,3,5), (1,0,3,2)),
  ((1,0,2,4,5,3), (0,1,2,3)),
  ((1,0,2,4,5,3), (0,1,3,2)),
  ((1,0,2,4,5,3), (1,0,2,3)),
  ((1,0,2,4,5,3), (1,0,3,2)),
  ((1,0,2,5,3,4), (0,1,2,3)),
  ((1,0,2,5,3,4), (0,1,3,2)),
  ((1,0,2,5,3,4), (1,0,2,3)),
  ((1,0,2,5,3,4), (1,0,3,2)),
  ((1,0,2,5,4,3), (0,1,2,3)),
  ((1,0,2,5,4,3), (0,1,3,2)),
  ((1,0,2,5,4,3), (1,0,2,3)),
  ((1,0,2,5,4,3), (1,0,3,2)),
  ((1,2,0,3,4,5), (0,1,2,3)),
  ((1,2,0,3,4,5), (0,1,3,2)),
  ((1,2,0,3,4,5), (1,0,2,3)),
  ((1,2,0,3,4,5), (1,0,3,2)),
  ((1,2,0,3,5,4), (0,1,2,3)),
  ((1,2,0,3,5,4), (0,1,3,2)),
  ((1,2,0,3,5,4), (1,0,2,3)),
  ((1,2,0,3,5,4), (1,0,3,2)),
  ((1,2,0,4,3,5), (0,1,2,3)),
  ((1,2,0,4,3,5), (0,1,3,2)),
  ((1,2,0,4,3,5), (1,0,2,3)),
  ((1,2,0,4,3,5), (1,0,3,2)),
  ((1,2,0,4,5,3), (0,1,2,3)),
  ((1,2,0,4,5,3), (0,1,3,2)),
  ((1,2,0,4,5,3), (1,0,2,3)),
  ((1,2,0,4,5,3), (1,0,3,2)),
  ((1,2,0,5,3,4), (0,1,2,3)),
  ((1,2,0,5,3,4), (0,1,3,2)),
  ((1,2,0,5,3,4), (1,0,2,3)),
  ((1,2,0,5,3,4), (1,0,3,2)),
  ((1,2,0,5,4,3), (0,1,2,3)),
  ((1,2,0,5,4,3), (0,1,3,2)),
  ((1,2,0,5,4,3), (1,0,2,3)),
  ((1,2,0,5,4,3), (1,0,3,2)),
  ((2,0,1,3,4,5), (0,1,2,3)),
  ((2,0,1,3,4,5), (0,1,3,2)),
  ((2,0,1,3,4,5), (1,0,2,3)),
  ((2,0,1,3,4,5), (1,0,3,2)),
  ((2,0,1,3,5,4), (0,1,2,3)),
  ((2,0,1,3,5,4), (0,1,3,2)),
  ((2,0,1,3,5,4), (1,0,2,3)),
  ((2,0,1,3,5,4), (1,0,3,2)),
  ((2,0,1,4,3,5), (0,1,2,3)),
  ((2,0,1,4,3,5), (0,1,3,2)),
  ((2,0,1,4,3,5), (1,0,2,3)),
  ((2,0,1,4,3,5), (1,0,3,2)),
  ((2,0,1,4,5,3), (0,1,2,3)),
  ((2,0,1,4,5,3), (0,1,3,2)),
  ((2,0,1,4,5,3), (1,0,2,3)),
  ((2,0,1,4,5,3), (1,0,3,2)),
  ((2,0,1,5,3,4), (0,1,2,3)),
  ((2,0,1,5,3,4), (0,1,3,2)),
  ((2,0,1,5,3,4), (1,0,2,3)),
  ((2,0,1,5,3,4), (1,0,3,2)),
  ((2,0,1,5,4,3), (0,1,2,3)),
  ((2,0,1,5,4,3), (0,1,3,2)),
  ((2,0,1,5,4,3), (1,0,2,3)),
  ((2,0,1,5,4,3), (1,0,3,2)),
  ((2,1,0,3,4,5), (0,1,2,3)),
  ((2,1,0,3,4,5), (0,1,3,2)),
  ((2,1,0,3,4,5), (1,0,2,3)),
  ((2,1,0,3,4,5), (1,0,3,2)),
  ((2,1,0,3,5,4), (0,1,2,3)),
  ((2,1,0,3,5,4), (0,1,3,2)),
  ((2,1,0,3,5,4), (1,0,2,3)),
  ((2,1,0,3,5,4), (1,0,3,2)),
  ((2,1,0,4,3,5), (0,1,2,3)),
  ((2,1,0,4,3,5), (0,1,3,2)),
  ((2,1,0,4,3,5), (1,0,2,3)),
  ((2,1,0,4,3,5), (1,0,3,2)),
  ((2,1,0,4,5,3), (0,1,2,3)),
  ((2,1,0,4,5,3), (0,1,3,2)),
  ((2,1,0,4,5,3), (1,0,2,3)),
  ((2,1,0,4,5,3), (1,0,3,2)),
  ((2,1,0,5,3,4), (0,1,2,3)),
  ((2,1,0,5,3,4), (0,1,3,2)),
  ((2,1,0,5,3,4), (1,0,2,3)),
  ((2,1,0,5,3,4), (1,0,3,2)),
  ((2,1,0,5,4,3), (0,1,2,3)),
  ((2,1,0,5,4,3), (0,1,3,2)),
  ((2,1,0,5,4,3), (1,0,2,3)),
  ((2,1,0,5,4,3), (1,0,3,2)),
  ((3,4,5,0,1,2), (2,3,0,1)),
  ((3,4,5,0,1,2), (2,3,1,0)),
  ((3,4,5,0,1,2), (3,2,0,1)),
  ((3,4,5,0,1,2), (3,2,1,0)),
  ((3,4,5,0,2,1), (2,3,0,1)),
  ((3,4,5,0,2,1), (2,3,1,0)),
  ((3,4,5,0,2,1), (3,2,0,1)),
  ((3,4,5,0,2,1), (3,2,1,0)),
  ((3,4,5,1,0,2), (2,3,0,1)),
  ((3,4,5,1,0,2), (2,3,1,0)),
  ((3,4,5,1,0,2), (3,2,0,1)),
  ((3,4,5,1,0,2), (3,2,1,0)),
  ((3,4,5,1,2,0), (2,3,0,1)),
  ((3,4,5,1,2,0), (2,3,1,0)),
  ((3,4,5,1,2,0), (3,2,0,1)),
  ((3,4,5,1,2,0), (3,2,1,0)),
  ((3,4,5,2,0,1), (2,3,0,1)),
  ((3,4,5,2,0,1), (2,3,1,0)),
  ((3,4,5,2,0,1), (3,2,0,1)),
  ((3,4,5,2,0,1), (3,2,1,0)),
  ((3,4,5,2,1,0), (2,3,0,1)),
  ((3,4,5,2,1,0), (2,3,1,0)),
  ((3,4,5,2,1,0), (3,2,0,1)),
  ((3,4,5,2,1,0), (3,2,1,0)),
  ((3,5,4,0,1,2), (2,3,0,1)),
  ((3,5,4,0,1,2), (2,3,1,0)),
  ((3,5,4,0,1,2), (3,2,0,1)),
  ((3,5,4,0,1,2), (3,2,1,0)),
  ((3,5,4,0,2,1), (2,3,0,1)),
  ((3,5,4,0,2,1), (2,3,1,0)),
  ((3,5,4,0,2,1), (3,2,0,1)),
  ((3,5,4,0,2,1), (3,2,1,0)),
  ((3,5,4,1,0,2), (2,3,0,1)),
  ((3,5,4,1,0,2), (2,3,1,0)),
  ((3,5,4,1,0,2), (3,2,0,1)),
  ((3,5,4,1,0,2), (3,2,1,0)),
  ((3,5,4,1,2,0), (2,3,0,1)),
  ((3,5,4,1,2,0), (2,3,1,0)),
  ((3,5,4,1,2,0), (3,2,0,1)),
  ((3,5,4,1,2,0), (3,2,1,0)),
  ((3,5,4,2,0,1), (2,3,0,1)),
  ((3,5,4,2,0,1), (2,3,1,0)),
  ((3,5,4,2,0,1), (3,2,0,1)),
  ((3,5,4,2,0,1), (3,2,1,0)),
  ((3,5,4,2,1,0), (2,3,0,1)),
  ((3,5,4,2,1,0), (2,3,1,0)),
  ((3,5,4,2,1,0), (3,2,0,1)),
  ((3,5,4,2,1,0), (3,2,1,0)),
  ((4,3,5,0,1,2), (2,3,0,1)),
  ((4,3,5,0,1,2), (2,3,1,0)),
  ((4,3,5,0,1,2), (3,2,0,1)),
  ((4,3,5,0,1,2), (3,2,1,0)),
  ((4,3,5,0,2,1), (2,3,0,1)),
  ((4,3,5,0,2,1), (2,3,1,0)),
  ((4,3,5,0,2,1), (3,2,0,1)),
  ((4,3,5,0,2,1), (3,2,1,0)),
  ((4,3,5,1,0,2), (2,3,0,1)),
  ((4,3,5,1,0,2), (2,3,1,0)),
  ((4,3,5,1,0,2), (3,2,0,1)),
  ((4,3,5,1,0,2), (3,2,1,0)),
  ((4,3,5,1,2,0), (2,3,0,1)),
  ((4,3,5,1,2,0), (2,3,1,0)),
  ((4,3,5,1,2,0), (3,2,0,1)),
  ((4,3,5,1,2,0), (3,2,1,0)),
  ((4,3,5,2,0,1), (2,3,0,1)),
  ((4,3,5,2,0,1), (2,3,1,0)),
  ((4,3,5,2,0,1), (3,2,0,1)),
  ((4,3,5,2,0,1), (3,2,1,0)),
  ((4,3,5,2,1,0), (2,3,0,1)),
  ((4,3,5,2,1,0), (2,3,1,0)),
  ((4,3,5,2,1,0), (3,2,0,1)),
  ((4,3,5,2,1,0), (3,2,1,0)),
  ((4,5,3,0,1,2), (2,3,0,1)),
  ((4,5,3,0,1,2), (2,3,1,0)),
  ((4,5,3,0,1,2), (3,2,0,1)),
  ((4,5,3,0,1,2), (3,2,1,0)),
  ((4,5,3,0,2,1), (2,3,0,1)),
  ((4,5,3,0,2,1), (2,3,1,0)),
  ((4,5,3,0,2,1), (3,2,0,1)),
  ((4,5,3,0,2,1), (3,2,1,0)),
  ((4,5,3,1,0,2), (2,3,0,1)),
  ((4,5,3,1,0,2), (2,3,1,0)),
  ((4,5,3,1,0,2), (3,2,0,1)),
  ((4,5,3,1,0,2), (3,2,1,0)),
  ((4,5,3,1,2,0), (2,3,0,1)),
  ((4,5,3,1,2,0), (2,3,1,0)),
  ((4,5,3,1,2,0), (3,2,0,1)),
  ((4,5,3,1,2,0), (3,2,1,0)),
  ((4,5,3,2,0,1), (2,3,0,1)),
  ((4,5,3,2,0,1), (2,3,1,0)),
  ((4,5,3,2,0,1), (3,2,0,1)),
  ((4,5,3,2,0,1), (3,2,1,0)),
  ((4,5,3,2,1,0), (2,3,0,1)),
  ((4,5,3,2,1,0), (2,3,1,0)),
  ((4,5,3,2,1,0), (3,2,0,1)),
  ((4,5,3,2,1,0), (3,2,1,0)),
  ((5,3,4,0,1,2), (2,3,0,1)),
  ((5,3,4,0,1,2), (2,3,1,0)),
  ((5,3,4,0,1,2), (3,2,0,1)),
  ((5,3,4,0,1,2), (3,2,1,0)),
  ((5,3,4,0,2,1), (2,3,0,1)),
  ((5,3,4,0,2,1), (2,3,1,0)),
  ((5,3,4,0,2,1), (3,2,0,1)),
  ((5,3,4,0,2,1), (3,2,1,0)),
  ((5,3,4,1,0,2), (2,3,0,1)),
  ((5,3,4,1,0,2), (2,3,1,0)),
  ((5,3,4,1,0,2), (3,2,0,1)),
  ((5,3,4,1,0,2), (3,2,1,0)),
  ((5,3,4,1,2,0), (2,3,0,1)),
  ((5,3,4,1,2,0), (2,3,1,0)),
  ((5,3,4,1,2,0), (3,2,0,1)),
  ((5,3,4,1,2,0), (3,2,1,0)),
  ((5,3,4,2,0,1), (2,3,0,1)),
  ((5,3,4,2,0,1), (2,3,1,0)),
  ((5,3,4,2,0,1), (3,2,0,1)),
  ((5,3,4,2,0,1), (3,2,1,0)),
  ((5,3,4,2,1,0), (2,3,0,1)),
  ((5,3,4,2,1,0), (2,3,1,0)),
  ((5,3,4,2,1,0), (3,2,0,1)),
  ((5,3,4,2,1,0), (3,2,1,0)),
  ((5,4,3,0,1,2), (2,3,0,1)),
  ((5,4,3,0,1,2), (2,3,1,0)),
  ((5,4,3,0,1,2), (3,2,0,1)),
  ((5,4,3,0,1,2), (3,2,1,0)),
  ((5,4,3,0,2,1), (2,3,0,1)),
  ((5,4,3,0,2,1), (2,3,1,0)),
  ((5,4,3,0,2,1), (3,2,0,1)),
  ((5,4,3,0,2,1), (3,2,1,0)),
  ((5,4,3,1,0,2), (2,3,0,1)),
  ((5,4,3,1,0,2), (2,3,1,0)),
  ((5,4,3,1,0,2), (3,2,0,1)),
  ((5,4,3,1,0,2), (3,2,1,0)),
  ((5,4,3,1,2,0), (2,3,0,1)),
  ((5,4,3,1,2,0), (2,3,1,0)),
  ((5,4,3,1,2,0), (3,2,0,1)),
  ((5,4,3,1,2,0), (3,2,1,0)),
  ((5,4,3,2,0,1), (2,3,0,1)),
  ((5,4,3,2,0,1), (2,3,1,0)),
  ((5,4,3,2,0,1), (3,2,0,1)),
  ((5,4,3,2,0,1), (3,2,1,0)),
  ((5,4,3,2,1,0), (2,3,0,1)),
  ((5,4,3,2,1,0), (2,3,1,0)),
  ((5,4,3,2,1,0), (3,2,0,1)),
  ((5,4,3,2,1,0), (3,2,1,0)),
]
def cls19_wit : ValTree := ValTree.node 18051859486871568 181 (ValTree.node 2322872974581768 27 (ValTree.node 1408753589557248 208 (ValTree.node 1268837528379520 75 (ValTree.node 1267341839307008 79 (ValTree.node 1266914442086472 102 (ValTree.node 1266708564149000 96 (ValTree.node 1266708463485584 100 (ValTree.node 1266708287592448 127 (ValTree.node 1266708283663360 123 (ValTree.node 1266708283660288 102 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 1266708287595520 98 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1266708463494144 108 (ValTree.node 1266708463485704 125 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1266708564148880 121 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1266777017811720 96 (ValTree.node 1266777007064144 98 (ValTree.node 1266708564154368 110 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1266777007069184 127 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1266777182962440 125 (ValTree.node 1266777017817088 110 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1266777182962768 108 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1267188294226176 79 (ValTree.node 1266914722579088 121 (ValTree.node 1266914490057360 100 (ValTree.node 1266914442093568 123 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1266914490065920 118 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1267188260933888 54 (ValTree.node 1266914722580552 116 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267188260937856 75 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1267188367368320 60 (ValTree.node 1267188367361104 52 (ValTree.node 1267188294230144 50 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267188367362120 77 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1267188497385544 48 (ValTree.node 1267188497384528 73 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267188497387776 62 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 1267738002067712 62 (ValTree.node 1267470655037568 75 (ValTree.node 1267342071826504 185 (ValTree.node 1267341912450048 184 (ValTree.node 1267341912442952 77 (ValTree.node 1267341839311872 184 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 1267341971170304 184 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1267342071830528 185 (ValTree.node 1267342071828736 185 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267470655035392 160 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1267470891484240 73 (ValTree.node 1267470820188288 161 (ValTree.node 1267470820181072 161 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267470820189184 161 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1267470920849408 160 (ValTree.node 1267470891489280 160 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267738002065480 48 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1267823007499016 125 (ValTree.node 1267738123176008 77 (ValTree.node 1267738050040064 79 (ValTree.node 1267738050036368 50 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267738123174544 60 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1267822831607936 176 (ValTree.node 1267822831605760 127 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267822948786304 176 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1267823078807552 177 (ValTree.node 1267823078802184 177 (ValTree.node 1267823007506560 176 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1267823078805760 177 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1268837517631616 70 (ValTree.node 1268837517624400 52 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1268837528371976 54 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 1407925749287044 56 (ValTree.node 1407514506172416 110 (ValTree.node 1268914029855376 121 (ValTree.node 1268913870471824 153 (ValTree.node 1268913749364992 152 (ValTree.node 1268837764826192 73 (ValTree.node 1268837764825864 68 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 1268913749369856 123 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1268913870480384 153 (ValTree.node 1268913870479488 153 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1268914000498944 152 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1407445792588432 106 (ValTree.node 1407445772010756 104 (ValTree.node 1268914029859072 152 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407445772015616 102 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1407445951840912 100 (ValTree.node 1407445792593920 135 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407445951841540 133 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1407515023639812 104 (ValTree.node 1407514671318096 108 (ValTree.node 1407514512070656 135 (ValTree.node 1407514506183168 131 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407514512081408 106 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1407514671333888 100 (ValTree.node 1407514671318276 133 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407515023639632 129 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1407651980379216 108 (ValTree.node 1407651945121924 110 (ValTree.node 1407515023644672 102 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407651945136640 131 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1407652462593104 129 (ValTree.node 1407651980395008 114 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407652462594180 112 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 1408475540361472 87 (ValTree.node 1408079400812608 224 (ValTree.node 1407925855716432 52 (ValTree.node 1407925784544336 58 (ValTree.node 1407925749289216 54 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1407925784547584 87 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1408079300270080 135 (ValTree.node 1407925855717508 85 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408079300280384 224 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1408079797162240 225 (ValTree.node 1408079459532864 224 (ValTree.node 1408079459517700 133 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408079797159172 225 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1408475490423040 62 (ValTree.node 1408079797164032 225 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408475490435136 83 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1408560365965568 87 (ValTree.node 1408475611545664 52 (ValTree.node 1408475611529872 60 (ValTree.node 1408475540373568 58 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408475611531396 85 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1408476007893124 56 (ValTree.node 1408476007891600 81 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408476007895296 54 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1408560495870464 232 (ValTree.node 1408560437135492 85 (ValTree.node 1408560365978112 232 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408560437150208 232 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1408560848179456 233 (ValTree.node 1408560848177284 233 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1408560848181248 233 (ValTree.leaf) (ValTree.leaf)))))))) (ValTree.node 1690228817397832 249 (ValTree.node 1688990000351304 137 (ValTree.node 1409715783352384 201 (ValTree.node 1409575002062912 83 (ValTree.node 1408754107024016 81 (ValTree.node 1408753769398336 209 (ValTree.node 1408753769382544 209 (ValTree.node 1408753589567552 83 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 1408753769398784 209 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1408754121709568 208 (ValTree.node 1408754107029504 208 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1409575002047748 62 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1409575519520004 64 (ValTree.node 1409575022641216 66 (ValTree.node 1409575022625424 60 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1409575519519376 81 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1409715676922368 131 (ValTree.node 1409715676909824 200 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1409715783337040 201 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1688920798667776 143 (ValTree.node 1409716194382080 200 (ValTree.node 1409716179702016 200 (ValTree.node 1409715783352832 201 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1409716194378832 129 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1688920752661504 98 (ValTree.node 1688920752654468 112 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1688920798659336 114 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1688989488792064 106 (ValTree.node 1688921029216388 141 (ValTree.node 1688921029214984 96 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1688989488777288 116 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1688989516186112 139 (ValTree.node 1688989516170500 118 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1688990000350468 104 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 1689683155362816 143 (ValTree.node 1689127439304836 112 (ValTree.node 1689127187646536 116 (ValTree.node 1689126957097984 143 (ValTree.node 1689126955139584 139 (ValTree.node 1689126955131904 118 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 1689126957105664 114 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1689127187661312 96 (ValTree.node 1689127187646596 141 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1689127439304776 137 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1689400759289092 64 (ValTree.node 1689400731895880 66 (ValTree.node 1689127439311872 98 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1689400731902080 95 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1689400962450692 93 (ValTree.node 1689400759296128 50 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1689400962451528 48 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1689950471063684 70 (ValTree.node 1689683385925696 272 (ValTree.node 1689683356565568 272 (ValTree.node 1689683155370048 272 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1689683385911428 141 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1689683622895744 273 (ValTree.node 1689683622889604 273 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1689683622896640 273 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1689950984602376 89 (ValTree.node 1689950517068552 68 (ValTree.node 1689950471077952 91 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1689950517084224 58 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1690228614242432 248 (ValTree.node 1689950984603780 56 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1690228614251008 139 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 2322207234073600 122 (ValTree.node 1691126235021824 280 (ValTree.node 1691049999351872 66 (ValTree.node 1690229098422400 248 (ValTree.node 1690229083742336 248 (ValTree.node 1690228817412608 249 (ValTree.node 1690228817412160 249 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 1690229098416200 137 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1691049982705728 91 (ValTree.node 1691049982697600 70 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1691049999343744 95 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1691050496230152 89 (ValTree.node 1691050229892356 93 (ValTree.node 1691050229891848 68 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1691050229907520 48 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1691050496237696 50 (ValTree.node 1691050496230660 64 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1691126235013248 95 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 1691190642884672 91 (ValTree.node 1691126746580228 281 (ValTree.node 1691126465577472 280 (ValTree.node 1691126465561860 93 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1691126494937600 280 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1691126746588160 281 (ValTree.node 1691126746587264 281 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1691190642877440 256 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 1691191156409096 89 (ValTree.node 1691190919446592 257 (ValTree.node 1691190919430920 257 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 1691190919447040 257 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 1691191171097600 256 (ValTree.node 1691191156417536 256 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322207234070528 103 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 2322220122907648 99 (ValTree.node 2322207514564608 111 (ValTree.node 2322207413895944 124 (ValTree.node 2322207238005760 99 (ValTree.node 2322207238002688 126 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322207413895824 101 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2322207514559120 120 (ValTree.node 2322207413904384 109 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322207514559240 97 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 2322211549616128 134 (ValTree.node 2322211529037824 103 (ValTree.node 2322211529032964 105 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322211549610640 107 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2322211708863748 132 (ValTree.node 2322211708863120 101 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322220122900612 113 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 2322719458861064 2 (ValTree.node 2322220399462532 140 (ValTree.node 2322220168913920 142 (ValTree.node 2322220168905480 115 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322220399461128 97 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2322719429500936 27 (ValTree.node 2322719429496848 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322719458856976 31 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 2322719656117508 25 (ValTree.node 2322719522162820 29 (ValTree.node 2322719522161924 4 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322719522168840 12 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2322719656120336 14 (ValTree.node 2322719656118404 0 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2322872974579712 164 (ValTree.leaf) (ValTree.leaf))))))))) (ValTree.node 9077619608003584 119 (ValTree.node 4574519243182096 6 (ValTree.node 2324368923558544 20 (ValTree.node 2323269214667528 2 (ValTree.node 2323001916262532 29 (ValTree.node 2322873201203200 164 (ValTree.node 2322873133835264 165 (ValTree.node 2322873133834248 165 (ValTree.node 2322873133827332 165 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 2322873201198340 25 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2323001852956688 31 (ValTree.node 2322873234495488 164 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2323001852961792 188 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 2323002083512336 189 (ValTree.node 2323001982854144 188 (ValTree.node 2323001916269568 188 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2323002083510404 189 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2323269168662660 0 (ValTree.node 2323002083514368 189 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2323269168664592 14 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 2323547443699720 168 (ValTree.node 2323547263866880 103 (ValTree.node 2323269277975304 12 (ValTree.node 2323269214670864 31 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2323269277976708 29 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2323547377115144 168 (ValTree.node 2323547263868936 168 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2323547443692176 101 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 2324368676357380 4 (ValTree.node 2323547511066640 169 (ValTree.node 2323547511063184 169 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2323547511068672 169 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2324368696935056 6 (ValTree.node 2324368676364296 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2324368696942600 27 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 4574011357413888 130 (ValTree.node 2324509617033232 144 (ValTree.node 2324509449789448 145 (ValTree.node 2324509340476416 99 (ValTree.node 2324509340471312 144 (ValTree.node 2324368923559172 25 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 2324509449782024 145 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 2324509583740944 144 (ValTree.node 2324509449790464 145 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 2324509617029896 97 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 4574007062435840 111 (ValTree.node 4574007051687936 126 (ValTree.node 4574007051682896 99 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574007062430472 97 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4574007227581520 109 (ValTree.node 4574007227581192 124 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574011357403136 111 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 4574011874875392 103 (ValTree.node 4574011522548996 132 (ValTree.node 4574011363312128 107 (ValTree.node 4574011363301376 134 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574011522548816 109 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4574011874870352 128 (ValTree.node 4574011522564608 101 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574011874870532 105 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 4574019980640768 138 (ValTree.node 4574019953246720 107 (ValTree.node 4574019953231944 117 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574019980625156 119 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4574020464805960 136 (ValTree.node 4574020464805124 105 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574519243180104 8 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 4575347190794312 37 (ValTree.node 4575069091660552 12 (ValTree.node 4574801796546564 216 (ValTree.node 4574801631385600 111 (ValTree.node 4574519335847172 4 (ValTree.node 4574519270576144 39 (ValTree.node 4574519270573316 10 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 4574519335848008 37 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4574801729961988 216 (ValTree.node 4574801631395844 216 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574801796531280 109 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 4575068982349840 14 (ValTree.node 4574802132209680 217 (ValTree.node 4574802132206672 217 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4574802132211712 217 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4575069026390032 39 (ValTree.node 4575068982362116 35 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4575069026402308 10 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 4575153983849224 213 (ValTree.node 4575069493921864 8 (ValTree.node 4575069091676164 4 (ValTree.node 4575069091661896 37 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4575069493920520 33 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4575153807955968 212 (ValTree.node 4575069493923856 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4575153807966212 35 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 4575154319529984 212 (ValTree.node 4575153983865344 213 (ValTree.node 4575153983864836 213 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4575154319524616 33 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4575347125522448 39 (ValTree.node 4575154336176128 212 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4575347125535232 236 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 4576244838973952 193 (ValTree.node 4576168504722184 12 (ValTree.node 4575347609702416 237 (ValTree.node 4575347257393664 236 (ValTree.node 4575347190809088 236 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4575347609700424 237 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4576168493974608 14 (ValTree.node 4575347609704448 237 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4576168493989892 35 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 4576244746293264 192 (ValTree.node 4576169005548296 33 (ValTree.node 4576168504737796 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4576169005548624 16 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 4576244838958340 193 (ValTree.node 4576244746306048 107 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4576244838973444 193 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 9077606955614864 120 (ValTree.node 9077606675122248 103 (ValTree.node 4576245257864452 105 (ValTree.node 4576245241221136 192 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 4576245257867280 192 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9077606723093136 101 (ValTree.node 9077606675129344 122 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9077606723101696 119 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 9077611020026960 109 (ValTree.node 9077610984769668 111 (ValTree.node 9077606955616328 117 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9077610984784384 130 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9077611502240848 128 (ValTree.node 9077611020042752 115 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9077611502241924 113 (ValTree.leaf) (ValTree.leaf)))))))) (ValTree.node 18049621572460672 74 (ValTree.node 9078753678606340 241 (ValTree.node 9078272443039748 264 (ValTree.node 9077620092183552 99 (ValTree.node 9077619840518276 140 (ValTree.node 9077619609977344 115 (ValTree.node 9077619609969664 142 (ValTree.node 9077619608011264 138 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 9077619840518216 117 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9077620092176456 136 (ValTree.node 9077619840532992 97 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9077620092176516 113 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 9078118899916808 2 (ValTree.node 9078118864658440 47 (ValTree.node 9078118864652420 18 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078118899909712 16 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9078119097174148 0 (ValTree.node 9078119097173072 45 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078272443032576 119 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 9078668605800452 43 (ValTree.node 9078272910559304 265 (ValTree.node 9078272675547208 117 (ValTree.node 9078272642269188 264 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078272675561476 264 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9078272910566400 265 (ValTree.node 9078272910565384 265 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078668605786184 22 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 9078669121292360 8 (ValTree.node 9078668653772804 10 (ValTree.node 9078668653757072 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078669121290896 41 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9078753481343488 115 (ValTree.node 9078753481334792 240 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078753678592132 241 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 9079844353097732 43 (ValTree.node 9079768132108292 18 (ValTree.node 9078753963548680 240 (ValTree.node 9078753946902536 240 (ValTree.node 9078753678606848 241 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9078753963542660 113 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9079768117428228 43 (ValTree.node 9079768117420040 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9079768132100104 47 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 9079768632918672 41 (ValTree.node 9079768364614736 45 (ValTree.node 9079768364614288 20 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9079768364630020 0 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9079768632926216 2 (ValTree.node 9079768632919120 16 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9079844353090560 260 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 9079908792287744 284 (ValTree.node 9079844868588176 41 (ValTree.node 9079844633591812 261 (ValTree.node 9079844633576080 261 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9079844633592320 261 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9079844885242880 260 (ValTree.node 9079844868596736 260 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9079908792279048 47 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 9079909309744208 285 (ValTree.node 9079909024809472 284 (ValTree.node 9079909024793680 45 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 9079909058101760 284 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 9079909309752320 285 (ValTree.node 9079909309751304 285 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049621572456704 55 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 18049722537477380 11 (ValTree.node 18049634490647812 65 (ValTree.node 18049625867421828 57 (ValTree.node 18049621678891136 61 (ValTree.node 18049621678883920 53 (ValTree.node 18049621605752960 51 (ValTree.node 18049621605748992 78 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 18049621678884936 76 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18049621808908360 49 (ValTree.node 18049621808907344 72 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049621808910592 63 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 18049625973851216 53 (ValTree.node 18049625902679120 59 (ValTree.node 18049625867424000 55 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049625902682368 86 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18049634463254600 67 (ValTree.node 18049625973852292 84 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049634463260800 94 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 18049653883274500 5 (ValTree.node 18049653790609424 7 (ValTree.node 18049634693809412 92 (ValTree.node 18049634490654848 51 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049634693810248 49 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18049653819969552 30 (ValTree.node 18049653790613512 26 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049653819973640 3 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 18049654017230980 1 (ValTree.node 18049653883281416 13 (ValTree.node 18049653883275396 28 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049654017230084 24 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18049722510084168 9 (ValTree.node 18049654017232912 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049722510086160 7 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 18050768561246464 156 (ValTree.node 18049860175660112 44 (ValTree.node 18049859943139460 19 (ValTree.node 18049722602751236 5 (ValTree.node 18049722537480208 38 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049722602752072 36 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18049859978396752 17 (ValTree.node 18049859943145480 46 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18049859978403848 3 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 18050768435153028 157 (ValTree.node 18050768363983104 156 (ValTree.node 18049860175661188 1 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18050768363986952 3 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18050768435159168 157 (ValTree.node 18050768435159048 157 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18050768561244292 1 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 18050961838704712 49 (ValTree.node 18050961700816968 149 (ValTree.node 18050961635545104 148 (ValTree.node 18050768565178624 156 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18050961635549312 51 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18050961700823168 149 (ValTree.node 18050961700823048 149 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18050961834774544 148 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 18051859348980996 5 (ValTree.node 18051859256315920 7 (ValTree.node 18050961838706704 148 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18051859256320128 180 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18051859356852352 180 (ValTree.node 18051859348988032 180 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18051859486868740 181 (ValTree.leaf) (ValTree.leaf)))))))))) (ValTree.node 38845887685870080 215 (ValTree.node 36064020067258624 63 (ValTree.node 23083224724934912 166 (ValTree.node 23081019259230208 166 (ValTree.node 23080987046975488 187 (ValTree.node 18051923907449088 173 (ValTree.node 18051923781354576 53 (ValTree.node 18051923674931208 172 (ValTree.node 18051923674927360 55 (ValTree.node 18051859486871808 181 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 18051923773497352 172 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 18051923907445840 173 (ValTree.node 18051923781361672 172 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 18051923907448848 173 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 23080986887595008 186 (ValTree.node 23080986814456832 186 (ValTree.node 23080986814451968 78 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23080986887587912 76 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23080987046971464 187 (ValTree.node 23080986946315264 186 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23080987046973696 187 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 23080991578920960 227 (ValTree.node 23080991241274628 132 (ValTree.node 23080991082037312 226 (ValTree.node 23080991082027008 134 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23080991182569536 226 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23080991578916100 227 (ValTree.node 23080991241289792 226 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23080991578919168 227 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 23081019158568968 167 (ValTree.node 23081018999316488 26 (ValTree.node 23081018999314432 166 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23081019158562052 167 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23081019225933060 24 (ValTree.node 23081019158569984 167 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23081019225937920 166 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 23082326976110600 149 (ValTree.node 23082048745115904 206 (ValTree.node 23081225417670660 266 (ValTree.node 23081225384378372 266 (ValTree.node 23081225185148932 266 (ValTree.node 23081225185141760 118 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 23081225417656392 116 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23081225652674568 267 (ValTree.node 23081225652668488 267 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23081225652675584 267 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 23082048818266176 207 (ValTree.node 23082048818251848 207 (ValTree.node 23082048745127940 10 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23082048818266116 207 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23082049212649728 206 (ValTree.node 23082049212647496 8 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23082049214615808 206 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 23083148455970052 247 (ValTree.node 23082327313750016 206 (ValTree.node 23082327043479552 148 (ValTree.node 23082326976118848 207 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23082327043489856 249 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23083148229353480 246 (ValTree.node 23082327313752072 248 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23083148229361728 66 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 23083148726240516 64 (ValTree.node 23083148455985216 247 (ValTree.node 23083148455985156 247 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23083148724281352 246 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 23083224565556224 167 (ValTree.node 23083148726247432 246 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 23083224565563396 193 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 27303212864373840 219 (ValTree.node 27303124819511428 275 (ValTree.node 27303111668270160 72 (ValTree.node 27303111431823488 74 (ValTree.node 23083224959951872 246 (ValTree.node 23083224959947008 192 (ValTree.node 23083224724946948 247 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 27303111431821312 162 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27303111596974208 163 (ValTree.node 27303111596966992 163 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303111596975104 163 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 27303124351991872 274 (ValTree.node 27303111697635328 162 (ValTree.node 27303111668275200 162 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303124351984640 142 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27303124582533252 140 (ValTree.node 27303124553187392 274 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303124582547520 274 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 27303143909886084 191 (ValTree.node 27303143679337472 190 (ValTree.node 27303124819518464 275 (ValTree.node 27303124819517568 275 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303143679332368 30 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27303143742645248 190 (ValTree.node 27303143742638212 28 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303143809229824 190 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 27303212363563012 218 (ValTree.node 27303143909890048 191 (ValTree.node 27303143909888016 191 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303212363552768 110 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27303212528698448 108 (ValTree.node 27303212462129156 218 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27303212528713732 218 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 27304258688917632 240 (ValTree.node 27304173863309328 198 (ValTree.node 27304173397753920 58 (ValTree.node 27303212864378880 219 (ValTree.node 27303212864376848 219 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27304173397741584 198 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27304173461061636 199 (ValTree.node 27304173461047428 199 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27304173461061696 199 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 27304258353250308 199 (ValTree.node 27304173865275408 198 (ValTree.node 27304173865273476 56 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27304258353242240 157 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27304258424553476 241 (ValTree.node 27304258424543232 156 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27304258688915456 198 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 27305273376907392 254 (ValTree.node 27305273110577156 255 (ValTree.node 27305272874123268 18 (ValTree.node 27305272874115200 254 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27305273110561872 255 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27305273374934096 16 (ValTree.node 27305273110577216 255 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27305273374941312 254 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 27305413800116288 255 (ValTree.node 27305413632868416 201 (ValTree.node 27305413632861184 163 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 27305413800103952 162 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 27305414037087232 254 (ValTree.node 27305414037082128 200 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064020067256392 49 (ValTree.leaf) (ValTree.leaf)))))))) (ValTree.node 36066258260725776 221 (ValTree.node 36064121112248324 5 (ValTree.node 36064033002095368 69 (ValTree.node 36064024483332752 61 (ValTree.node 36064024362225920 63 (ValTree.node 36064020188365456 61 (ValTree.node 36064020115230976 78 (ValTree.node 36064020115227280 51 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 36064020188366920 76 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064024412164352 86 (ValTree.node 36064024362238016 82 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064024412176448 59 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 36064024879696004 57 (ValTree.node 36064024483348544 53 (ValTree.node 36064024483334276 84 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064024879694480 80 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064032956090500 71 (ValTree.node 36064024879698176 55 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064032956104768 90 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 36064052392755976 13 (ValTree.node 36064052283443332 1 (ValTree.node 36064033469629192 88 (ValTree.node 36064033002111040 59 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064033469630596 57 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064052329448200 3 (ValTree.node 36064052283445264 15 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064052329451536 30 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 36064121046962192 38 (ValTree.node 36064121002922000 15 (ValTree.node 36064052392757380 28 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064121002934276 34 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064121112232712 13 (ValTree.node 36064121046974468 11 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064121112234056 36 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 36064686302695680 204 (ValTree.node 36064258953446032 40 (ValTree.node 36064258437941320 23 (ValTree.node 36064121514494024 9 (ValTree.node 36064121514492680 32 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064121514496016 7 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064258485912208 21 (ValTree.node 36064258437955588 42 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064258485927940 11 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 36064685908297800 205 (ValTree.node 36064685835161856 204 (ValTree.node 36064258953447496 9 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064685835173892 11 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064685908312128 205 (ValTree.node 36064685908312068 205 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064686302693448 9 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 36064815153678468 57 (ValTree.node 36064814749452420 197 (ValTree.node 36064814686146576 196 (ValTree.node 36064686304661760 204 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064814686158912 59 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36064814749466688 197 (ValTree.node 36064814749466628 197 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36064815151714320 196 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 36066257858478084 220 (ValTree.node 36066257745219840 63 (ValTree.node 36064815153680400 196 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36066257745231876 220 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36066257866342404 220 (ValTree.node 36066257866326672 61 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36066258260722320 221 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 38843686926161920 214 (ValTree.node 38843585713412096 179 (ValTree.node 36066322687201536 229 (ValTree.node 36066322282987584 228 (ValTree.node 36066322173673536 228 (ValTree.node 36066322173661200 15 (ValTree.node 36066258260726016 221 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 36066322282971912 13 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 36066322687197960 229 (ValTree.node 36066322290851904 228 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 36066322687201296 229 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 38843585642103560 124 (ValTree.node 38843585466212480 178 (ValTree.node 38843585466210304 126 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843585583390848 178 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38843585713406728 179 (ValTree.node 38843585642111104 178 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843585713410304 179 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 38843590289397760 235 (ValTree.node 38843589878366720 234 (ValTree.node 38843589807194624 234 (ValTree.node 38843589807182080 86 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843589878352004 84 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38843590289393796 235 (ValTree.node 38843589937086976 234 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843590289395968 235 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 38843686573850628 215 (ValTree.node 38843686397952004 34 (ValTree.node 38843686397941760 214 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843686573835016 215 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38843686909510408 32 (ValTree.node 38843686573851136 215 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843686909515776 214 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 38844097888260352 158 (ValTree.node 38843824365117448 242 (ValTree.node 38843824080175108 243 (ValTree.node 38843823882912256 114 (ValTree.node 38843823882903560 242 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843824080160900 243 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38843824348471304 242 (ValTree.node 38843824080175616 243 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38843824365111428 112 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 38844097758240776 159 (ValTree.node 38844097687068680 2 (ValTree.node 38844097687064832 158 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38844097758234756 159 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38844097884326020 0 (ValTree.node 38844097758240896 159 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38844097884328192 158 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 38845746908512260 270 (ValTree.node 38844380282372100 243 (ValTree.node 38844380211068932 197 (ValTree.node 38844380211060864 159 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38844380282361856 158 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38844380546736256 242 (ValTree.node 38844380546734080 196 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38845746908504192 70 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 38845747420070664 271 (ValTree.node 38845747155698440 68 (ValTree.node 38845747151781892 270 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38845747155714052 270 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 38845747420078208 271 (ValTree.node 38845747420078088 271 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 38845887685861384 145 (ValTree.leaf) (ValTree.leaf))))))))) (ValTree.node 72093964358000648 269 (ValTree.node 72092817090158720 71 (ValTree.node 45176873549840896 238 (ValTree.node 45176785574314496 251 (ValTree.node 45176776913076736 211 (ValTree.node 45176776733235200 210 (ValTree.node 38845888096899328 214 (ValTree.node 38845887811961344 257 (ValTree.node 38845887811948800 144 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 38845888096903176 256 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45176776913060496 211 (ValTree.node 45176776733245504 82 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176776913076288 211 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45176785371144320 250 (ValTree.node 45176777250707456 210 (ValTree.node 45176777250701968 80 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176777265387520 210 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45176785574299720 251 (ValTree.node 45176785371152896 138 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176785574314048 251 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 45176804830355464 170 (ValTree.node 45176804650522624 102 (ValTree.node 45176785855318088 136 (ValTree.node 45176785840644224 250 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176785855324288 250 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45176804763770888 170 (ValTree.node 45176804650524680 170 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176804830347920 100 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45176873417969680 38 (ValTree.node 45176804897722384 171 (ValTree.node 45176804897718928 171 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176804897724416 171 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45176873483241544 36 (ValTree.node 45176873417982464 238 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45176873483256320 238 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 45177438675673096 250 (ValTree.node 45177284860317712 150 (ValTree.node 45177284661092480 50 (ValTree.node 45176873902151680 239 (ValTree.node 45176873902149648 239 (ValTree.node 45176873902147656 239 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 45177284661088272 150 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45177284726366216 151 (ValTree.node 45177284726360136 151 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45177284726366336 151 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45177438338039872 205 (ValTree.node 45177284864249872 150 (ValTree.node 45177284864247880 48 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45177438338031624 151 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45177438405410880 251 (ValTree.node 45177438405400576 150 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45177438675671040 204 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 45178934398034048 279 (ValTree.node 45178934127771712 278 (ValTree.node 45178933880569920 278 (ValTree.node 45178933880561672 22 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45178934127755920 20 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45178934398026384 279 (ValTree.node 45178934131703872 278 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45178934398033928 279 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 45179010367373824 261 (ValTree.node 45179010229486080 211 (ValTree.node 45179010229477504 153 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 45179010367361040 152 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 45179010648383616 260 (ValTree.node 45179010648379408 210 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092817090151504 53 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 72093055456911368 23 (ValTree.node 72092830222270528 49 (ValTree.node 72092821898658448 80 (ValTree.node 72092821381186820 63 (ValTree.node 72092817337352968 69 (ValTree.node 72092817100906624 74 (ValTree.node 72092817100899080 55 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 72092817337353296 72 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72092821401764496 61 (ValTree.node 72092821381201984 82 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092821401780288 67 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 72092829991706752 94 (ValTree.node 72092829975060608 71 (ValTree.node 72092821898659076 65 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092829975068736 90 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72092830222254856 69 (ValTree.node 72092829991714880 67 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092830222255364 92 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 72092849545675408 21 (ValTree.node 72092849298474244 5 (ValTree.node 72092830488593668 65 (ValTree.node 72092830488593160 88 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092830488600704 51 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72092849319051920 7 (ValTree.node 72092849298481160 23 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092849319059464 26 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 72092918032630536 13 (ValTree.node 72092918021882960 15 (ValTree.node 72092849545676036 24 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092918021898244 34 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72092918533456648 32 (ValTree.node 72092918032646148 19 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72092918533456976 17 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 72093483323622660 65 (ValTree.node 72093055972410448 17 (ValTree.node 72093055704105616 21 (ValTree.node 72093055471591432 46 (ValTree.node 72093055456919556 42 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093055471599620 19 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72093055704121348 1 (ValTree.node 72093055704106064 44 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093055972410000 40 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 72093483053352196 245 (ValTree.node 72093482826735624 244 (ValTree.node 72093055972417544 3 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093482826743872 67 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72093483053367360 245 (ValTree.node 72093483053367300 245 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093483321663496 244 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 72093612170682496 252 (ValTree.node 72093611906303056 253 (ValTree.node 72093611669856384 252 (ValTree.node 72093483323629576 244 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093611669864452 19 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72093611906318400 253 (ValTree.node 72093611906318340 253 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093612170675280 17 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 72093964089704452 268 (ValTree.node 72093963846426752 71 (ValTree.node 72093612172648576 252 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093963846434820 268 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72093964093636612 268 (ValTree.node 72093964093621000 69 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72093964357993224 269 (ValTree.leaf) (ValTree.leaf)))))))) (ValTree.node 74592247647584768 209 (ValTree.node 74591008968413200 194 (ValTree.node 74590907785023744 154 (ValTree.node 72094157633495168 277 (ValTree.node 72094157363232832 276 (ValTree.node 72094157116031040 276 (ValTree.node 72094157116022792 23 (ValTree.node 72093964358000768 269 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 72094157363217040 21 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 72094157633487504 277 (ValTree.node 72094157367164992 276 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 72094157633495048 277 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 74590907625644160 155 (ValTree.node 74590907504534528 122 (ValTree.node 74590907504529664 154 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74590907625636496 155 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74590907755663616 154 (ValTree.node 74590907625645056 155 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74590907785020048 120 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 74590920921588736 283 (ValTree.node 74590920640578048 282 (ValTree.node 74590920410022400 282 (ValTree.node 74590920410013824 94 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74590920640562436 92 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74590920921580804 283 (ValTree.node 74590920669938176 282 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74590920921587840 283 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 74591008549519364 195 (ValTree.node 74591008456851968 106 (ValTree.node 74591008456839184 194 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591008549504260 195 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74591008951767056 194 (ValTree.node 74591008549519872 195 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591008968410372 104 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 74591419930513664 183 (ValTree.node 74591146407371776 262 (ValTree.node 74591146155720708 263 (ValTree.node 74591145875226628 42 (ValTree.node 74591145875219456 262 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591146155704976 263 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74591146390717072 40 (ValTree.node 74591146155721216 263 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591146390725632 262 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 74591419792629888 182 (ValTree.node 74591419699961984 182 (ValTree.node 74591419699957776 6 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591419792622852 4 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74591419930510596 183 (ValTree.node 74591419800494208 182 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591419930513424 183 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 74591969435205636 222 (ValTree.node 74591573504966660 245 (ValTree.node 74591573345583108 195 (ValTree.node 74591573345575936 165 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591573504954624 164 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74591573739971584 244 (ValTree.node 74591573739966720 194 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591969435193600 62 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 74591969950696080 223 (ValTree.node 74591969556300432 60 (ValTree.node 74591969548451844 222 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74591969556316164 222 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 74591969950699776 223 (ValTree.node 74591969950699536 223 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 74592247647576192 155 (ValTree.leaf) (ValTree.leaf))))))) (ValTree.node 76702208481051136 286 (ValTree.node 76701982995268096 259 (ValTree.node 76701974245949952 203 (ValTree.node 76701974139506944 202 (ValTree.node 74592248066478096 208 (ValTree.node 74592247785472512 263 (ValTree.node 74592247785459728 154 (ValTree.leaf) (ValTree.leaf)) (ValTree.leaf)) (ValTree.node 74592248066482304 262 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76701974245934160 203 (ValTree.node 76701974139519488 130 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76701974245949504 203 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 76701982718698496 258 (ValTree.node 76701974656975952 128 (ValTree.node 76701974642299136 202 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76701974656979200 202 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76701982995251976 259 (ValTree.node 76701982718705728 90 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76701982995267648 259 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 76702002155365376 147 (ValTree.node 76702002046046224 146 (ValTree.node 76701983232238592 258 (ValTree.node 76701983232230152 88 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76701983246918656 258 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76702002155356936 147 (ValTree.node 76702002046051328 98 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702002155364360 147 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 76702208215228424 46 (ValTree.node 76702002322604808 96 (ValTree.node 76702002289315856 146 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702002322608144 146 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76702208447743056 44 (ValTree.node 76702208215237120 286 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702208447758848 286 (ValTree.leaf) (ValTree.leaf)))))) (ValTree.node 76702764916281360 202 (ValTree.node 76702482125824008 174 (ValTree.node 76702482019389696 54 (ValTree.node 76702208732700680 287 (ValTree.node 76702208732693584 287 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702208732701696 287 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76702482117959688 174 (ValTree.node 76702482019393544 174 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702482125816912 52 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 76702764512060416 161 (ValTree.node 76702482251911184 175 (ValTree.node 76702482251908176 175 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702482251911424 175 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76702764679303184 160 (ValTree.node 76702764512067648 203 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76702764679315520 253 (ValTree.leaf) (ValTree.leaf))))) (ValTree.node 76703032277995536 231 (ValTree.node 76703031873766152 12 (ValTree.node 76703031764455440 14 (ValTree.node 76702764916286464 252 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76703031764467776 230 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76703031881646144 230 (ValTree.node 76703031873781824 230 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76703032277992200 231 (ValTree.leaf) (ValTree.leaf)))) (ValTree.node 76703116833329408 146 (ValTree.node 76703116707241992 147 (ValTree.node 76703032277995776 231 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76703116707250688 213 (ValTree.leaf) (ValTree.leaf))) (ValTree.node 76703117118279936 212 (ValTree.node 76703116833341952 259 (ValTree.leaf) (ValTree.leaf)) (ValTree.node 76703117118283784 258 (ValTree.leaf) (ValTree.leaf))))))))))
def cls19_certs : List (Nat × Nat × Nat × Nat × List Step) := [
  (2180, 8200, 513, 66, [Step.forceMono 1 5, Step.forceMono 2 14, Step.forceMono 3 14, Step.contraNM 1844 10]),
  (2180, 776, 1025, 66, [Step.forceMono 2 13, Step.forceMono 3 14, Step.contraNM 393 8]),
  (16388, 8200, 2049, 258, [Step.forceMono 0 5, Step.forceMono 1 5, Step.forceMono 2 12, Step.forceMono 3 12, Step.contraNM 320 6]),
  (2180, 8200, 513, 1104, [Step.forceMono 1 5, Step.forceMono 2 14, Step.contraNM 330 6]),
  (2180, 8200, 513, 258, [Step.forceMono 1 5, Step.forceMono 2 14, Step.forceMono 3 12, Step.contraNM 330 6]),
]

def cls19_step (m0 : Nat) : Bool :=
  let tree := buildTreeFromList cls19_certs
  cls19_o1.all fun m1 => if (m0 &&& m1) != 0 then true else
  let m01 := m0 ||| m1
  cls19_o2.all fun m2 => if (m01 &&& m2) != 0 then true else
  let m012 := m01 ||| m2
  cls19_o3.all fun m3 => if (m012 &&& m3) != 0 then true else
    let used := m012 ||| m3
    let free := 32767 ^^^ used
    if !(hasPM15 (m0 ||| (cls19_a0 &&& free)) &&
         hasPM15 (m1 ||| (cls19_a1 &&& free)) &&
         hasPM15 (m2 ||| (cls19_a2 &&& free)) &&
         hasPM15 (m3 ||| (cls19_a3 &&& free))) then true
    else
      match cls19_aut[cls19_wit.find (packM m0 m1 m2 m3)]? with
      | none => false
      | some (pv, pc) =>
        let M := mkM m0 m1 m2 m3
        let m'0 := pullEdgeMask pv (M (applyP4 pc 0))
        let m'1 := pullEdgeMask pv (M (applyP4 pc 1))
        let m'2 := pullEdgeMask pv (M (applyP4 pc 2))
        let m'3 := pullEdgeMask pv (M (applyP4 pc 3))
        tree.mem (packM m'0 m'1 m'2 m'3)

end KrennGu.NoGo64

namespace KrennGu.NoGo64

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls19_cov_a : ([16896, 9216, 6144, 16448, 8320] : List Nat).all cls19_step = true := by rfl

end KrennGu.NoGo64

namespace KrennGu.NoGo64

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls19_cov_b : ([4352, 16388, 2180, 1284, 8200] : List Nat).all cls19_step = true := by rfl

end KrennGu.NoGo64

namespace KrennGu.NoGo64

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls19_cov_c : ([2120, 776, 4112, 1104, 656] : List Nat).all cls19_step = true := by rfl

end KrennGu.NoGo64

namespace KrennGu.NoGo64

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls19_hdr :
  ((cls19_a0 == monoAvailMask cls19_S 0) && (cls19_a1 == monoAvailMask cls19_S 1) &&
   (cls19_a2 == monoAvailMask cls19_S 2) && (cls19_a3 == monoAvailMask cls19_S 3) &&
   (cls19_o0 == mOpts cls19_S 0) && (cls19_o1 == mOpts cls19_S 1) &&
   (cls19_o2 == mOpts cls19_S 2) && (cls19_o3 == mOpts cls19_S 3) &&
   cls19_aut.all (fun (pv, pc) =>
     isBijective6 pv && isBijective4 pc &&
     (List.finRange 6).all (fun u =>
       (List.finRange 4).all (fun c => decide (inPair (cls19_S (applyP6 pv u)) (applyP4 pc c) = inPair (cls19_S u) c))))) = true := by rfl

theorem cls19_cov : checkOrbitCoverage cls19_S cls19_a0 cls19_a1 cls19_a2 cls19_a3 cls19_o0 cls19_o1 cls19_o2 cls19_o3 cls19_aut cls19_wit (buildTreeFromList cls19_certs) = true := by
  dsimp only [checkOrbitCoverage]
  rw [Bool.and_eq_true]
  refine ⟨cls19_hdr, ?_⟩
  change cls19_o0.all cls19_step = true
  have ho : cls19_o0 = [16896, 9216, 6144, 16448, 8320] ++ ([4352, 16388, 2180, 1284, 8200] ++ [2120, 776, 4112, 1104, 656]) := rfl
  rw [ho, List.all_append, List.all_append, cls19_cov_a, cls19_cov_b, cls19_cov_c]
  rfl

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 100000 in
theorem cls19_ok : cls19_certs.all (fun ⟨m0, m1, m2, m3, tr⟩ =>
    decide (m0 < 32768 ∧ m1 < 32768 ∧ m2 < 32768) &&
    checkTrace (fastInitMask cls19_S (mkM m0 m1 m2 m3)) (fastInitForced (mkM m0 m1 m2 m3)) tr) = true := by rfl

end KrennGu.NoGo64

open KrennGu KrennGu.NoGo64 in
theorem solution {F : Type*} [Field F]
    (W : WeightsN 6 4 F) (hW : EqSystemN 6 4 W)
    (v_of : Fin 6 → Fin 4 → Fin 6)
    (hpure : ∀ u c, inPair (mkS 0 0 0 5 5 5 u) c = false →
      v_of u c ≠ u ∧
      W (mkEdge u (v_of u c) c c) ≠ 0 ∧
      (∀ a b, (a, b) ≠ (c, c) → W (mkEdge u (v_of u c) a b) = 0) ∧
      (∀ x ≠ u, x ≠ v_of u c → ∀ b, W (mkEdge u x c b) = 0)) :
    False :=
  checkClass_sound W hW cls19_S v_of hpure cls19_a0 cls19_a1 cls19_a2 cls19_a3 cls19_o0 cls19_o1 cls19_o2 cls19_o3 cls19_aut cls19_wit cls19_certs cls19_cov cls19_ok
