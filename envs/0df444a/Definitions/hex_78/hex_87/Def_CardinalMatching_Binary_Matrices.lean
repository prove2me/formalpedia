-- Prove2me | Definitions.hex_78.hex_87.Def_CardinalMatching_Binary_Matrices
-- name    : CardinalMatching_Binary_Matrices
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-12T01:24:26.362404+00:00
-- url     : https://prove2.me/theorems/7887681f-a4bd-5eda-97cc-1ed97fa1a494
-- title:
--   List and binary representations of cardinal matching markets
-- statement:
--   A rational matrix and vector of size $n$ are represented by lists in increasing index order, with rows outermost for the matrix. The internal machine encodings use framed lists of binary rational numbers. The output functions first write $n$ in the self-delimiting binary code of the mission and then write the entries consecutively. In particular
--   $$
--   \operatorname{writeMat}(\operatorname{matrix}(u))=\operatorname{encRatMatrix}(n,u),
--   \qquad
--   \operatorname{writeVec}(\operatorname{vector}(r))=\operatorname{encRatVec}(n,r).
--   $$
--   These conventions allow polynomial-time algorithms on lists to be composed with the input and output maps for EF+PO and approximate HZ.
-- source:
--   Tröbst and Vazirani, https://arxiv.org/pdf/2402.08851v6, §2.2, Steps 1–5 (pp. 8–14), Theorems 8 and 24 (p. 14, proofs). Implementation of the mission's CardinalMatching.encRatMatrix and encRatVec using the public BuhaiPapers.Background rational encoding for internal data.

import Mathlib
import Definitions.hex_ef.hex_69.Def_CardinalMatching_encRatMatrix
import Definitions.hex_f6.hex_56.Def_LinearChoresCLS_LinearNashCodec

/-! List representations of the matching problem data for the multitape machine calculus. -/

namespace CardinalMatching.Binary
open Turing.MultiTapeTM QAlgorithms.LocalHamiltonian

abbrev Word := List Bool
abbrev Mat := List (List ℚ)
abbrev eQ := Encoding.encRat
abbrev eVec := encList eQ
abbrev eMat := encList eVec

def vector {n : ℕ} (v : Fin n → ℚ) : List ℚ := (List.finRange n).map v
def matrix {n : ℕ} (u : Fin n → Fin n → ℚ) : Mat := (List.finRange n).map fun i => vector (u i)
def writeVec (v : List ℚ) := encBin v.length ++ v.flatMap encRat
def writeMat (u : Mat) := encBin u.length ++ u.flatten.flatMap encRat

end CardinalMatching.Binary


