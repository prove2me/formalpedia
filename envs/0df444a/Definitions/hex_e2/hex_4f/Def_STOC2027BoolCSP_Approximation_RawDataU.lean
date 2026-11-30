-- Prove2me | Definitions.hex_e2.hex_4f.Def_STOC2027BoolCSP_Approximation_RawDataU
-- name    : STOC2027BoolCSP_Approximation_RawDataU
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T19:15:53.515588+00:00
-- url     : https://prove2.me/theorems/e24fd641-25d2-4614-97b1-516821c2f935
-- title:
--   Raw list data and encodings for the polynomial-time analysis (Section 7)
-- statement:
--   Raw list-based representations of the data handled by the algorithm of Theorem 1.1, and their bit-string encodings in the polynomial-time calculus of complexitylib.
--
--   1. A **raw matrix** is the list of its rows, each a list of rationals. `rawMat A` lists the rows of a square matrix $A \in \mathbb{Q}^{N\times N}$; `rawGram G` lists the rows of a Gram-type matrix indexed by $e, d_1, \dots, d_n, z_1, \dots, z_M$, in that order.
--   2. A **raw instance** is a pair $(n, L)$: the number $n$ of variables and a list $L$ of triples (variable list, bit list, weight). For an instance of Max-CSP (`rawInst I`) the bit list is the explicit truth table of the constraint, indexed as in the input encoding; for an instance of signed $k$-conjunctions (`rawConj C`) it is the sign list.
--   3. The encodings are built from complexitylib's framed pairs and lists, natural numbers in binary (except the number of variables of an instance, written in unary as in the input code of Theorem 1.1), bit strings as themselves, and rationals as the pair (numerator, denominator) in lowest terms.
--
--   These representations are the interface between the exact arithmetic of Section 7 (the ellipsoid solver, the score factor, the sampler) and the machine model: each step of the algorithm is shown to be a polynomial-time map between raw data, and the coin bridge turns the composed map into a randomized bit machine.
--
--   **Formalization Note** The encodings are `Turing.MultiTapeTM.encPair`, `encList`, `encNat`, `encBits` (complexitylib) and `Encoding.encRat` (rationals in lowest terms).
-- source:
--   Approximation and Even Arity Hardness for Boolean Constraint Satisfaction (mission resource paper), Section 7 (pp. 12-16): input encoding and implementation of the algorithm of Theorem 1.1

import Mathlib
import Definitions.hex_10.hex_72.Def_STOC2027BoolCSP_Approximation_Instance
import Definitions.hex_2a.hex_39.Def_STOC2027BoolCSP_Approximation_Encoding
import Definitions.hex_e1.hex_38.Def_STOC2027BoolCSP_Approximation_SDP
import Definitions.hex_87.hex_2c.Def_BuhaiPapers_Background_Encoding
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary

/-!
# Raw (list-based) data for the polynomial-time analysis of Section 7

The data handled by the algorithm of Theorem 1.1 — instances, conjunction instances and rational
matrices — as plain lists of natural numbers, bits and rationals, together with bit-string
encodings of these lists in the polynomial-time calculus of complexitylib (pairs and lists of
framed words, natural numbers in binary, rationals as reduced numerator/denominator pairs).
Statements of the form `ComputableInPolyTime f encIn encOut` about functions between raw data
are the interface between the arithmetic parts of the algorithm and the machine model.
-/

namespace STOC2027BoolCSP.Approximation.Raw

open Turing.MultiTapeTM

/-- A raw rational matrix: the list of its rows. -/
abbrev RawMat := List (List ℚ)

/-- A raw instance: the number of variables and, for each constraint (or conjunction), the pair
(variable list, bit list) and the weight. For an instance of Max-CSP the bit list is the explicit
truth table; for a conjunction instance it is the sign list. -/
abbrev RawInst := ℕ × List ((List ℕ × List Bool) × ℚ)

/-- The rows of a square rational matrix indexed by `Fin N`. -/
def rawMat {N : ℕ} (A : Matrix (Fin N) (Fin N) ℚ) : RawMat :=
  List.ofFn fun i => List.ofFn fun j => A i j

/-- The rows of a Gram-type matrix, in the index order `e, d_1, …, d_n, z_1, …, z_M`. -/
def rawGram {n M : ℕ} (G : Matrix (Idx n M) (Idx n M) ℚ) : RawMat :=
  (idxList n M).map fun i => (idxList n M).map fun j => G i j

/-- The raw form of an instance of Max-CSP: scopes, explicit truth tables and weights. -/
def rawInst (I : Instance) : RawInst :=
  (I.n, I.cons.map fun c =>
    ((List.ofFn fun j => (c.scope j).val, truthTableCode c.arity c.pred), c.weight))

/-- The raw form of an instance of signed `k`-conjunctions: variables, signs and weights. -/
def rawConj {k : ℕ} (C : ConjInstance k) : RawInst :=
  (C.n, List.ofFn fun c =>
    ((List.ofFn fun j => ((C.clause c).vars j).val, List.ofFn (C.clause c).sign), C.w c))

/-- Encoding of raw matrices. -/
def encRawMat : RawMat ↪ List Bool := encList (encList Encoding.encRat)

/-- Encoding of raw instances. The number of variables is written in unary (as in the input
code of Theorem 1.1), so that objects of size linear in the number of variables have polynomial
size in the encoded input. -/
def encRawInst : RawInst ↪ List Bool :=
  encPair encUnary (encList (encPair (encPair (encList encNat) encBits) Encoding.encRat))

end STOC2027BoolCSP.Approximation.Raw


