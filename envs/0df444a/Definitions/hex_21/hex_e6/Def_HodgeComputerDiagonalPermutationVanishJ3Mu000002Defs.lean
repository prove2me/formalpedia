-- Prove2me | Definitions.hex_21.hex_e6.Def_HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
-- name    : HodgeComputerDiagonalPermutationVanishJ3Mu000002Defs
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-11T03:07:13.301329+00:00
-- url     : https://prove2.me/theorems/21e6e087-3037-58a5-a56b-57548b50dd60
-- title:
--   Diagonal-permutation vanishing grid (j=3, mu=000002): polynomial data (V, PV, and chunks) + complex expressions
-- statement:
--   The polynomial data layer for the Kronecker-grid proof of the basis vanishing (j=3, mu=000002), L = F*q + r. It defines V = (Lz - Fz*qz) - rz in MvPolynomial (Fin 6) Z, its packed image PV in P3Z under the 6-to-3 exponent packing, the integer evaluation function IV, the bound function MV, and the base VB, together with all chunk definitions and the packing map packHom, plus the complex expressions Lexpr, qexpr, rexpr (in chunks) behind the bridge identity. The downstream theorems (the RespectsBound statement, the per-q grid evaluations, the assembly V = 0, the complex bridge, and Phi) are stated against these definitions.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of a basis vanishing L = F*q + r

import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit false

noncomputable section

open MvPolynomial PolynomialEncoding.KroneckerCheck

namespace VanishJ3Mu000002

def packExp (a : Fin 6 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (a 0 + 13 * a 5) + Finsupp.single 1 (a 1 + 13 * a 2) +
    Finsupp.single 2 (a 3 + 13 * a 4)

noncomputable def packHom : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] P3Z :=
  MvPolynomial.aeval (fun i : Fin 6 =>
    match i with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 1
    | 2 => (MvPolynomial.X 1) ^ 13
    | 3 => MvPolynomial.X 2
    | 4 => (MvPolynomial.X 2) ^ 13
    | _ => (MvPolynomial.X 0) ^ 13)

noncomputable def Lzc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc0 : P3Z :=
  (MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7) + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))

def ILzc0 (s q t : ℤ) : ℤ :=
  ((2732730 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 91 + (4294290 : ℤ) * Int.pow s 39 * Int.pow q 39 * Int.pow t 66)

noncomputable def Lzc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc1 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))

def ILzc1 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 53 + (825825 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 28)

noncomputable def Lzc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc2 : P3Z :=
  (MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 4)

def ILzc2 (s q t : ℤ) : ℤ :=
  ((175175 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 29 + (275275 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 4)

noncomputable def Lzc3 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc3 : P3Z :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def ILzc3 (s q t : ℤ) : ℤ :=
  ((325325 : ℤ) * Int.pow s 39 * Int.pow q 79 * Int.pow t 26 + (511225 : ℤ) * Int.pow s 52 * Int.pow q 79 * Int.pow t 1)

noncomputable def Lzc4 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc4 : P3Z :=
  (MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))

def ILzc4 (s q t : ℤ) : ℤ :=
  ((2732730 : ℤ) * Int.pow s 52 * Int.pow q 3 * Int.pow t 65 + (4294290 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 79)

noncomputable def Lzc5 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc5 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))

def ILzc5 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 27 + (825825 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 41)

noncomputable def Lzc6 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc6 : P3Z :=
  (MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))

def ILzc6 (s q t : ℤ) : ℤ :=
  ((175175 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 3 + (275275 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 17)

noncomputable def Lzc7 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc7 : P3Z :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def ILzc7 (s q t : ℤ) : ℤ :=
  ((325325 : ℤ) * Int.pow s 39 * Int.pow q 55 * Int.pow t 26 + (511225 : ℤ) * Int.pow s 52 * Int.pow q 55 * Int.pow t 1)

noncomputable def Lzc8 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc8 : P3Z :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def ILzc8 (s q t : ℤ) : ℤ :=
  ((325325 : ℤ) * Int.pow s 65 * Int.pow q 43 + (511225 : ℤ) * Int.pow s 39 * Int.pow q 43 * Int.pow t 14)

noncomputable def Lzc9 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc9 : P3Z :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def ILzc9 (s q t : ℤ) : ℤ :=
  ((325325 : ℤ) * Int.pow s 65 * Int.pow q 19 + (511225 : ℤ) * Int.pow s 39 * Int.pow q 19 * Int.pow t 14)

noncomputable def Lzc10 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 8 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc10 : P3Z :=
  (MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 8))

def ILzc10 (s q t : ℤ) : ℤ :=
  ((9249240 : ℤ) * Int.pow s 66 * Int.pow t 78 + (9249240 : ℤ) * Int.pow s 40 * Int.pow t 104)

noncomputable def Lzc11 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc11 : P3Z :=
  (MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))

def ILzc11 (s q t : ℤ) : ℤ :=
  ((1778700 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 40 + (1778700 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 66)

noncomputable def Lzc12 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc12 : P3Z :=
  (MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (592900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))

def ILzc12 (s q t : ℤ) : ℤ :=
  ((592900 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 16 + (592900 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 42)

noncomputable def Lzc13 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc13 : P3Z :=
  (MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))

def ILzc13 (s q t : ℤ) : ℤ :=
  ((1101100 : ℤ) * Int.pow s 79 * Int.pow q 40 * Int.pow t 13 + (1101100 : ℤ) * Int.pow s 53 * Int.pow q 40 * Int.pow t 39)

noncomputable def Lzc14 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc14 : P3Z :=
  (MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (1101100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))

def ILzc14 (s q t : ℤ) : ℤ :=
  ((1101100 : ℤ) * Int.pow s 79 * Int.pow q 16 * Int.pow t 13 + (1101100 : ℤ) * Int.pow s 53 * Int.pow q 16 * Int.pow t 39)

noncomputable def Lzc15 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc15 : P3Z :=
  (MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7) + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5))

def ILzc15 (s q t : ℤ) : ℤ :=
  ((24594570 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 91 + (38648610 : ℤ) * Int.pow s 41 * Int.pow q 13 * Int.pow t 66)

noncomputable def Lzc16 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc16 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))

def ILzc16 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 67 * Int.pow q 39 * Int.pow t 26 + (175175 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 52)

noncomputable def Lzc17 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc17 : P3Z :=
  (MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def ILzc17 (s q t : ℤ) : ℤ :=
  ((-275275 : ℤ) * Int.pow s 80 * Int.pow q 39 * Int.pow t 1 + (-825825 : ℤ) * Int.pow s 54 * Int.pow q 39 * Int.pow t 27)

noncomputable def Lzc18 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc18 : P3Z :=
  (MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))

def ILzc18 (s q t : ℤ) : ℤ :=
  ((4729725 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 53 + (7432425 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 28)

noncomputable def Lzc19 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc19 : P3Z :=
  (MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)

def ILzc19 (s q t : ℤ) : ℤ :=
  ((1576575 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 29 + (2477475 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 4)

noncomputable def Lzc20 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc20 : P3Z :=
  (MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))

def ILzc20 (s q t : ℤ) : ℤ :=
  ((24594570 : ℤ) * Int.pow s 54 * Int.pow q 1 * Int.pow t 65 + (38648610 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 79)

noncomputable def Lzc21 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc21 : P3Z :=
  (MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))

def ILzc21 (s q t : ℤ) : ℤ :=
  ((4729725 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 27 + (7432425 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 41)

noncomputable def Lzc22 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc22 : P3Z :=
  (MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))

def ILzc22 (s q t : ℤ) : ℤ :=
  ((1576575 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 3 + (2477475 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 17)

noncomputable def Lzc23 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc23 : P3Z :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def ILzc23 (s q t : ℤ) : ℤ :=
  ((2927925 : ℤ) * Int.pow s 41 * Int.pow q 53 * Int.pow t 26 + (4601025 : ℤ) * Int.pow s 54 * Int.pow q 53 * Int.pow t 1)

noncomputable def Lzc24 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc24 : P3Z :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def ILzc24 (s q t : ℤ) : ℤ :=
  ((2927925 : ℤ) * Int.pow s 67 * Int.pow q 41 + (4601025 : ℤ) * Int.pow s 41 * Int.pow q 41 * Int.pow t 14)

noncomputable def Lzc25 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 7 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def PLzc25 : P3Z :=
  (MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 3 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def ILzc25 (s q t : ℤ) : ℤ :=
  ((-175175 : ℤ) * Int.pow s 93 * Int.pow q 3 + (-525525 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 26)

noncomputable def Lzc26 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc26 : P3Z :=
  (MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))

def ILzc26 (s q t : ℤ) : ℤ :=
  ((275275 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 14 + (-275275 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 40)

noncomputable def Lzc27 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc27 : P3Z :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def ILzc27 (s q t : ℤ) : ℤ :=
  ((2927925 : ℤ) * Int.pow s 41 * Int.pow q 29 * Int.pow t 26 + (4601025 : ℤ) * Int.pow s 54 * Int.pow q 29 * Int.pow t 1)

noncomputable def Lzc28 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc28 : P3Z :=
  (MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def ILzc28 (s q t : ℤ) : ℤ :=
  ((2927925 : ℤ) * Int.pow s 67 * Int.pow q 17 + (4601025 : ℤ) * Int.pow s 41 * Int.pow q 17 * Int.pow t 14)

noncomputable def Lzc29 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1656200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (2602600 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc29 : P3Z :=
  (MvPolynomial.C (1656200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (2602600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def ILzc29 (s q t : ℤ) : ℤ :=
  ((1656200 : ℤ) * Int.pow s 29 * Int.pow q 52 * Int.pow t 39 + (2602600 : ℤ) * Int.pow s 42 * Int.pow q 52 * Int.pow t 14)

noncomputable def Lzc30 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2484300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (3253250 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc30 : P3Z :=
  (MvPolynomial.C (2484300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (3253250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def ILzc30 (s q t : ℤ) : ℤ :=
  ((2484300 : ℤ) * Int.pow s 55 * Int.pow q 40 * Int.pow t 13 + (3253250 : ℤ) * Int.pow s 29 * Int.pow q 40 * Int.pow t 27)

noncomputable def Lzc31 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1022450 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-828100 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc31 : P3Z :=
  (MvPolynomial.C (-1022450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-828100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def ILzc31 (s q t : ℤ) : ℤ :=
  ((-1022450 : ℤ) * Int.pow s 42 * Int.pow q 40 * Int.pow t 2 + (-828100 : ℤ) * Int.pow s 55 * Int.pow q 16 * Int.pow t 13)

noncomputable def Lzc32 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (650650 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (3067350 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc32 : P3Z :=
  (MvPolynomial.C (650650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (3067350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def ILzc32 (s q t : ℤ) : ℤ :=
  ((650650 : ℤ) * Int.pow s 29 * Int.pow q 16 * Int.pow t 27 + (3067350 : ℤ) * Int.pow s 42 * Int.pow q 16 * Int.pow t 2)

noncomputable def Lzc33 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1301300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (2044900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc33 : P3Z :=
  (MvPolynomial.C (1301300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (2044900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))

def ILzc33 (s q t : ℤ) : ℤ :=
  ((1301300 : ℤ) * Int.pow s 55 * Int.pow q 4 * Int.pow t 1 + (2044900 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 15)

noncomputable def Lzc34 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (875875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc34 : P3Z :=
  (MvPolynomial.C (-175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (875875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))

def ILzc34 (s q t : ℤ) : ℤ :=
  ((-175175 : ℤ) * Int.pow s 69 * Int.pow q 13 * Int.pow t 26 + (875875 : ℤ) * Int.pow s 43 * Int.pow q 13 * Int.pow t 52)

noncomputable def Lzc35 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def PLzc35 : P3Z :=
  (MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def ILzc35 (s q t : ℤ) : ℤ :=
  ((825825 : ℤ) * Int.pow s 82 * Int.pow q 13 * Int.pow t 1 + (2477475 : ℤ) * Int.pow s 56 * Int.pow q 13 * Int.pow t 27)

noncomputable def Lzc36 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 7 + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def PLzc36 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 1 + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def ILzc36 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 95 * Int.pow q 1 + (1576575 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 26)

noncomputable def Lzc37 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (1926925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc37 : P3Z :=
  (MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1926925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))

def ILzc37 (s q t : ℤ) : ℤ :=
  ((275275 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 14 + (1926925 : ℤ) * Int.pow s 43 * Int.pow q 1 * Int.pow t 40)

noncomputable def Lzc38 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc38 : P3Z :=
  (MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def ILzc38 (s q t : ℤ) : ℤ :=
  ((216432216 : ℤ) * Int.pow s 31 * Int.pow t 65 + (41621580 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 27)

noncomputable def Lzc39 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PLzc39 : P3Z :=
  (MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3))

def ILzc39 (s q t : ℤ) : ℤ :=
  ((13873860 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 3 + (25765740 : ℤ) * Int.pow s 44 * Int.pow q 40)

noncomputable def Lzc40 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (27327300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc40 : P3Z :=
  (MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def ILzc40 (s q t : ℤ) : ℤ :=
  ((25765740 : ℤ) * Int.pow s 44 * Int.pow q 16 + (27327300 : ℤ) * Int.pow s 32 * Int.pow q 39 * Int.pow t 13)

noncomputable def Lzc41 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (21471450 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def PLzc41 : P3Z :=
  (MvPolynomial.C (21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (7 + 13 * 5))

def ILzc41 (s q t : ℤ) : ℤ :=
  ((21471450 : ℤ) * Int.pow s 32 * Int.pow q 3 * Int.pow t 1 + (9249240 : ℤ) * Int.pow s 72)

noncomputable def Lzc42 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (27747720 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 7 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (16396380 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 8 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PLzc42 : P3Z :=
  (MvPolynomial.C (27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (7 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (8 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def ILzc42 (s q t : ℤ) : ℤ :=
  ((27747720 : ℤ) * Int.pow s 46 * Int.pow t 26 + (16396380 : ℤ) * Int.pow s 34 * Int.pow q 13 * Int.pow t 13)

noncomputable def Lzc43 : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.C (12882870 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 8 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2

noncomputable def PLzc43 : P3Z :=
  MvPolynomial.C (12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (8 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1

def ILzc43 (s q t : ℤ) : ℤ :=
  (12882870 : ℤ) * Int.pow s 34 * Int.pow q 1 * Int.pow t 1

noncomputable def Lzg0 : MvPolynomial (Fin 6) ℤ :=
  (((((((Lzc0 + Lzc1) + Lzc2) + Lzc3) + Lzc4) + Lzc5) + Lzc6) + Lzc7)

noncomputable def PLzg0 : P3Z :=
  (((((((PLzc0 + PLzc1) + PLzc2) + PLzc3) + PLzc4) + PLzc5) + PLzc6) + PLzc7)

def ILzg0 (s q t : ℤ) : ℤ :=
  (((((((ILzc0 s q t + ILzc1 s q t) + ILzc2 s q t) + ILzc3 s q t) + ILzc4 s q t) + ILzc5 s q t) + ILzc6 s q t) + ILzc7 s q t)

def MLzg0 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((2732730 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 91)) + (((4294290 * (1 ^ 39)) * (Qmax ^ 39)) * (Tmax ^ 66))) + ((((525525 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 53)) + (((825825 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 28)))) + ((((175175 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 29)) + (((275275 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 4)))) + ((((325325 * (1 ^ 39)) * (Qmax ^ 79)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 79)) * (Tmax ^ 1)))) + ((((2732730 * (1 ^ 52)) * (Qmax ^ 3)) * (Tmax ^ 65)) + (((4294290 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 79)))) + ((((525525 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 27)) + (((825825 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 41)))) + ((((175175 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 3)) + (((275275 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)))) + ((((325325 * (1 ^ 39)) * (Qmax ^ 55)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 55)) * (Tmax ^ 1))))

noncomputable def Lzg1 : MvPolynomial (Fin 6) ℤ :=
  (((((((Lzc8 + Lzc9) + Lzc10) + Lzc11) + Lzc12) + Lzc13) + Lzc14) + Lzc15)

noncomputable def PLzg1 : P3Z :=
  (((((((PLzc8 + PLzc9) + PLzc10) + PLzc11) + PLzc12) + PLzc13) + PLzc14) + PLzc15)

def ILzg1 (s q t : ℤ) : ℤ :=
  (((((((ILzc8 s q t + ILzc9 s q t) + ILzc10 s q t) + ILzc11 s q t) + ILzc12 s q t) + ILzc13 s q t) + ILzc14 s q t) + ILzc15 s q t)

def MLzg1 (Qmax Tmax : ℕ) : ℕ :=
  ((((((((((325325 * (1 ^ 65)) * (Qmax ^ 43)) + (((511225 * (1 ^ 39)) * (Qmax ^ 43)) * (Tmax ^ 14))) + (((325325 * (1 ^ 65)) * (Qmax ^ 19)) + (((511225 * (1 ^ 39)) * (Qmax ^ 19)) * (Tmax ^ 14)))) + (((9249240 * (1 ^ 66)) * (Tmax ^ 78)) + ((9249240 * (1 ^ 40)) * (Tmax ^ 104)))) + ((((1778700 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 40)) + (((1778700 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 66)))) + ((((592900 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 16)) + (((592900 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 42)))) + ((((1101100 * (1 ^ 79)) * (Qmax ^ 40)) * (Tmax ^ 13)) + (((1101100 * (1 ^ 53)) * (Qmax ^ 40)) * (Tmax ^ 39)))) + ((((1101100 * (1 ^ 79)) * (Qmax ^ 16)) * (Tmax ^ 13)) + (((1101100 * (1 ^ 53)) * (Qmax ^ 16)) * (Tmax ^ 39)))) + ((((24594570 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 91)) + (((38648610 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 66))))

noncomputable def Lzg2 : MvPolynomial (Fin 6) ℤ :=
  (((((((Lzc16 + Lzc17) + Lzc18) + Lzc19) + Lzc20) + Lzc21) + Lzc22) + Lzc23)

noncomputable def PLzg2 : P3Z :=
  (((((((PLzc16 + PLzc17) + PLzc18) + PLzc19) + PLzc20) + PLzc21) + PLzc22) + PLzc23)

def ILzg2 (s q t : ℤ) : ℤ :=
  (((((((ILzc16 s q t + ILzc17 s q t) + ILzc18 s q t) + ILzc19 s q t) + ILzc20 s q t) + ILzc21 s q t) + ILzc22 s q t) + ILzc23 s q t)

def MLzg2 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((525525 * (1 ^ 67)) * (Qmax ^ 39)) * (Tmax ^ 26)) + (((175175 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 52))) + ((((275275 * (1 ^ 80)) * (Qmax ^ 39)) * (Tmax ^ 1)) + (((825825 * (1 ^ 54)) * (Qmax ^ 39)) * (Tmax ^ 27)))) + ((((4729725 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 53)) + (((7432425 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 28)))) + ((((1576575 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((2477475 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 4)))) + ((((24594570 * (1 ^ 54)) * (Qmax ^ 1)) * (Tmax ^ 65)) + (((38648610 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 79)))) + ((((4729725 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 27)) + (((7432425 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 41)))) + ((((1576575 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 3)) + (((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 17)))) + ((((2927925 * (1 ^ 41)) * (Qmax ^ 53)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 53)) * (Tmax ^ 1))))

noncomputable def Lzg3 : MvPolynomial (Fin 6) ℤ :=
  (((((((Lzc24 + Lzc25) + Lzc26) + Lzc27) + Lzc28) + Lzc29) + Lzc30) + Lzc31)

noncomputable def PLzg3 : P3Z :=
  (((((((PLzc24 + PLzc25) + PLzc26) + PLzc27) + PLzc28) + PLzc29) + PLzc30) + PLzc31)

def ILzg3 (s q t : ℤ) : ℤ :=
  (((((((ILzc24 s q t + ILzc25 s q t) + ILzc26 s q t) + ILzc27 s q t) + ILzc28 s q t) + ILzc29 s q t) + ILzc30 s q t) + ILzc31 s q t)

def MLzg3 (Qmax Tmax : ℕ) : ℕ :=
  ((((((((((2927925 * (1 ^ 67)) * (Qmax ^ 41)) + (((4601025 * (1 ^ 41)) * (Qmax ^ 41)) * (Tmax ^ 14))) + (((175175 * (1 ^ 93)) * (Qmax ^ 3)) + (((525525 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 26)))) + ((((275275 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 14)) + (((275275 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 40)))) + ((((2927925 * (1 ^ 41)) * (Qmax ^ 29)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 29)) * (Tmax ^ 1)))) + (((2927925 * (1 ^ 67)) * (Qmax ^ 17)) + (((4601025 * (1 ^ 41)) * (Qmax ^ 17)) * (Tmax ^ 14)))) + ((((1656200 * (1 ^ 29)) * (Qmax ^ 52)) * (Tmax ^ 39)) + (((2602600 * (1 ^ 42)) * (Qmax ^ 52)) * (Tmax ^ 14)))) + ((((2484300 * (1 ^ 55)) * (Qmax ^ 40)) * (Tmax ^ 13)) + (((3253250 * (1 ^ 29)) * (Qmax ^ 40)) * (Tmax ^ 27)))) + ((((1022450 * (1 ^ 42)) * (Qmax ^ 40)) * (Tmax ^ 2)) + (((828100 * (1 ^ 55)) * (Qmax ^ 16)) * (Tmax ^ 13))))

noncomputable def Lzg4 : MvPolynomial (Fin 6) ℤ :=
  (((((((Lzc32 + Lzc33) + Lzc34) + Lzc35) + Lzc36) + Lzc37) + Lzc38) + Lzc39)

noncomputable def PLzg4 : P3Z :=
  (((((((PLzc32 + PLzc33) + PLzc34) + PLzc35) + PLzc36) + PLzc37) + PLzc38) + PLzc39)

def ILzg4 (s q t : ℤ) : ℤ :=
  (((((((ILzc32 s q t + ILzc33 s q t) + ILzc34 s q t) + ILzc35 s q t) + ILzc36 s q t) + ILzc37 s q t) + ILzc38 s q t) + ILzc39 s q t)

def MLzg4 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((650650 * (1 ^ 29)) * (Qmax ^ 16)) * (Tmax ^ 27)) + (((3067350 * (1 ^ 42)) * (Qmax ^ 16)) * (Tmax ^ 2))) + ((((1301300 * (1 ^ 55)) * (Qmax ^ 4)) * (Tmax ^ 1)) + (((2044900 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 15)))) + ((((175175 * (1 ^ 69)) * (Qmax ^ 13)) * (Tmax ^ 26)) + (((875875 * (1 ^ 43)) * (Qmax ^ 13)) * (Tmax ^ 52)))) + ((((825825 * (1 ^ 82)) * (Qmax ^ 13)) * (Tmax ^ 1)) + (((2477475 * (1 ^ 56)) * (Qmax ^ 13)) * (Tmax ^ 27)))) + (((525525 * (1 ^ 95)) * (Qmax ^ 1)) + (((1576575 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 26)))) + ((((275275 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 14)) + (((1926925 * (1 ^ 43)) * (Qmax ^ 1)) * (Tmax ^ 40)))) + (((216432216 * (1 ^ 31)) * (Tmax ^ 65)) + (((41621580 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 27)))) + ((((13873860 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 3)) + ((25765740 * (1 ^ 44)) * (Qmax ^ 40))))

noncomputable def Lzg5 : MvPolynomial (Fin 6) ℤ :=
  (((Lzc40 + Lzc41) + Lzc42) + Lzc43)

noncomputable def PLzg5 : P3Z :=
  (((PLzc40 + PLzc41) + PLzc42) + PLzc43)

def ILzg5 (s q t : ℤ) : ℤ :=
  (((ILzc40 s q t + ILzc41 s q t) + ILzc42 s q t) + ILzc43 s q t)

def MLzg5 (Qmax Tmax : ℕ) : ℕ :=
  ((((((25765740 * (1 ^ 44)) * (Qmax ^ 16)) + (((27327300 * (1 ^ 32)) * (Qmax ^ 39)) * (Tmax ^ 13))) + ((((21471450 * (1 ^ 32)) * (Qmax ^ 3)) * (Tmax ^ 1)) + (9249240 * (1 ^ 72)))) + (((27747720 * (1 ^ 46)) * (Tmax ^ 26)) + (((16396380 * (1 ^ 34)) * (Qmax ^ 13)) * (Tmax ^ 13)))) + (((12882870 * (1 ^ 34)) * (Qmax ^ 1)) * (Tmax ^ 1)))

noncomputable def Lz : MvPolynomial (Fin 6) ℤ :=
  (((((Lzg0 + Lzg1) + Lzg2) + Lzg3) + Lzg4) + Lzg5)

noncomputable def PLz : P3Z :=
  (((((PLzg0 + PLzg1) + PLzg2) + PLzg3) + PLzg4) + PLzg5)

def ILz (s q t : ℤ) : ℤ :=
  (((((ILzg0 s q t + ILzg1 s q t) + ILzg2 s q t) + ILzg3 s q t) + ILzg4 s q t) + ILzg5 s q t)

def MLz (Qmax Tmax : ℕ) : ℕ :=
  (((((MLzg0 Qmax Tmax + MLzg1 Qmax Tmax) + MLzg2 Qmax Tmax) + MLzg3 Qmax Tmax) + MLzg4 Qmax Tmax) + MLzg5 Qmax Tmax)

noncomputable def Fzc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (4 : Fin 6)) ^ 6)

noncomputable def PFzc0 : P3Z :=
  (MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6))

def IFzc0 (s q t : ℤ) : ℤ :=
  ((1001 : ℤ) * Int.pow s 78 + (1001 : ℤ) * Int.pow t 78)

noncomputable def Fzc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (3 : Fin 6)) ^ 6 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3)

noncomputable def PFzc1 : P3Z :=
  (MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))

def IFzc1 (s q t : ℤ) : ℤ :=
  ((1001 : ℤ) * Int.pow t 6 + (385 : ℤ) * Int.pow q 26 * Int.pow t 40)

noncomputable def Fzc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 6)

noncomputable def PFzc2 : P3Z :=
  (MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))

def IFzc2 (s q t : ℤ) : ℤ :=
  ((385 : ℤ) * Int.pow q 26 * Int.pow t 16 + (1001 : ℤ) * Int.pow q 78)

noncomputable def Fzc3 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2)

noncomputable def PFzc3 : P3Z :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def IFzc3 (s q t : ℤ) : ℤ :=
  ((715 : ℤ) * Int.pow s 13 * Int.pow q 40 * Int.pow t 13 + (455 : ℤ) * Int.pow q 40 * Int.pow t 2)

noncomputable def Fzc4 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)

noncomputable def PFzc4 : P3Z :=
  (MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def IFzc4 (s q t : ℤ) : ℤ :=
  ((385 : ℤ) * Int.pow s 39 * Int.pow q 2 * Int.pow t 1 + (385 : ℤ) * Int.pow s 13 * Int.pow q 2 * Int.pow t 3)

noncomputable def Fzc5 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2)

noncomputable def PFzc5 : P3Z :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def IFzc5 (s q t : ℤ) : ℤ :=
  ((715 : ℤ) * Int.pow s 13 * Int.pow q 16 * Int.pow t 13 + (455 : ℤ) * Int.pow q 16 * Int.pow t 2)

noncomputable def Fzc6 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2)

noncomputable def PFzc6 : P3Z :=
  (MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def IFzc6 (s q t : ℤ) : ℤ :=
  ((1001 : ℤ) * Int.pow q 6 + (455 : ℤ) * Int.pow s 1 * Int.pow q 39 * Int.pow t 26)

noncomputable def Fzc7 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PFzc7 : P3Z :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3)

def IFzc7 (s q t : ℤ) : ℤ :=
  ((715 : ℤ) * Int.pow s 14 * Int.pow q 39 * Int.pow t 1 + (455 : ℤ) * Int.pow s 27 * Int.pow q 3)

noncomputable def Fzc8 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def PFzc8 : P3Z :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def IFzc8 (s q t : ℤ) : ℤ :=
  ((715 : ℤ) * Int.pow s 1 * Int.pow q 3 * Int.pow t 14 + (385 : ℤ) * Int.pow s 41 * Int.pow t 13)

noncomputable def Fzc9 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2)

noncomputable def PFzc9 : P3Z :=
  (MvPolynomial.C (385 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def IFzc9 (s q t : ℤ) : ℤ :=
  ((385 : ℤ) * Int.pow s 15 * Int.pow t 39 + (455 : ℤ) * Int.pow s 3 * Int.pow q 13 * Int.pow t 26)

noncomputable def Fzc10 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def PFzc10 : P3Z :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (455 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1)

def IFzc10 (s q t : ℤ) : ℤ :=
  ((715 : ℤ) * Int.pow s 16 * Int.pow q 13 * Int.pow t 1 + (455 : ℤ) * Int.pow s 29 * Int.pow q 1)

noncomputable def Fzc11 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6)

noncomputable def PFzc11 : P3Z :=
  (MvPolynomial.C (715 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (1001 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6)

def IFzc11 (s q t : ℤ) : ℤ :=
  ((715 : ℤ) * Int.pow s 3 * Int.pow q 1 * Int.pow t 14 + (1001 : ℤ) * Int.pow s 6)

noncomputable def Fzg0 : MvPolynomial (Fin 6) ℤ :=
  (((((((Fzc0 + Fzc1) + Fzc2) + Fzc3) + Fzc4) + Fzc5) + Fzc6) + Fzc7)

noncomputable def PFzg0 : P3Z :=
  (((((((PFzc0 + PFzc1) + PFzc2) + PFzc3) + PFzc4) + PFzc5) + PFzc6) + PFzc7)

def IFzg0 (s q t : ℤ) : ℤ :=
  (((((((IFzc0 s q t + IFzc1 s q t) + IFzc2 s q t) + IFzc3 s q t) + IFzc4 s q t) + IFzc5 s q t) + IFzc6 s q t) + IFzc7 s q t)

def MFzg0 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((1001 * (1 ^ 78)) + (1001 * (Tmax ^ 78))) + ((1001 * (Tmax ^ 6)) + ((385 * (Qmax ^ 26)) * (Tmax ^ 40)))) + (((385 * (Qmax ^ 26)) * (Tmax ^ 16)) + (1001 * (Qmax ^ 78)))) + ((((715 * (1 ^ 13)) * (Qmax ^ 40)) * (Tmax ^ 13)) + ((455 * (Qmax ^ 40)) * (Tmax ^ 2)))) + ((((385 * (1 ^ 39)) * (Qmax ^ 2)) * (Tmax ^ 1)) + (((385 * (1 ^ 13)) * (Qmax ^ 2)) * (Tmax ^ 3)))) + ((((715 * (1 ^ 13)) * (Qmax ^ 16)) * (Tmax ^ 13)) + ((455 * (Qmax ^ 16)) * (Tmax ^ 2)))) + ((1001 * (Qmax ^ 6)) + (((455 * (1 ^ 1)) * (Qmax ^ 39)) * (Tmax ^ 26)))) + ((((715 * (1 ^ 14)) * (Qmax ^ 39)) * (Tmax ^ 1)) + ((455 * (1 ^ 27)) * (Qmax ^ 3))))

noncomputable def Fzg1 : MvPolynomial (Fin 6) ℤ :=
  (((Fzc8 + Fzc9) + Fzc10) + Fzc11)

noncomputable def PFzg1 : P3Z :=
  (((PFzc8 + PFzc9) + PFzc10) + PFzc11)

def IFzg1 (s q t : ℤ) : ℤ :=
  (((IFzc8 s q t + IFzc9 s q t) + IFzc10 s q t) + IFzc11 s q t)

def MFzg1 (Qmax Tmax : ℕ) : ℕ :=
  (((((((715 * (1 ^ 1)) * (Qmax ^ 3)) * (Tmax ^ 14)) + ((385 * (1 ^ 41)) * (Tmax ^ 13))) + (((385 * (1 ^ 15)) * (Tmax ^ 39)) + (((455 * (1 ^ 3)) * (Qmax ^ 13)) * (Tmax ^ 26)))) + ((((715 * (1 ^ 16)) * (Qmax ^ 13)) * (Tmax ^ 1)) + ((455 * (1 ^ 29)) * (Qmax ^ 1)))) + ((((715 * (1 ^ 3)) * (Qmax ^ 1)) * (Tmax ^ 14)) + (1001 * (1 ^ 6))))

noncomputable def Fz : MvPolynomial (Fin 6) ℤ :=
  (Fzg0 + Fzg1)

noncomputable def PFz : P3Z :=
  (PFzg0 + PFzg1)

def IFz (s q t : ℤ) : ℤ :=
  (IFzg0 s q t + IFzg1 s q t)

def MFz (Qmax Tmax : ℕ) : ℕ :=
  (MFzg0 Qmax Tmax + MFzg1 Qmax Tmax)

noncomputable def qzc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (27300 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (21450 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Pqzc0 : P3Z :=
  (MvPolynomial.C (27300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (21450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Iqzc0 (s q t : ℤ) : ℤ :=
  ((27300 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 13 + (21450 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 1)

noncomputable def qzc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (9240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (27720 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Pqzc1 : P3Z :=
  (MvPolynomial.C (9240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (27720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Iqzc1 (s q t : ℤ) : ℤ :=
  ((9240 : ℤ) * Int.pow s 66 + (27720 : ℤ) * Int.pow s 40 * Int.pow t 26)

noncomputable def qzc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (16380 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (12870 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Pqzc2 : P3Z :=
  (MvPolynomial.C (16380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (12870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Iqzc2 (s q t : ℤ) : ℤ :=
  ((16380 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 13 + (12870 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 1)

noncomputable def qzg0 : MvPolynomial (Fin 6) ℤ :=
  ((qzc0 + qzc1) + qzc2)

noncomputable def Pqzg0 : P3Z :=
  ((Pqzc0 + Pqzc1) + Pqzc2)

def Iqzg0 (s q t : ℤ) : ℤ :=
  ((Iqzc0 s q t + Iqzc1 s q t) + Iqzc2 s q t)

def Mqzg0 (Qmax Tmax : ℕ) : ℕ :=
  ((((((27300 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 13)) + (((21450 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 1))) + ((9240 * (1 ^ 66)) + ((27720 * (1 ^ 40)) * (Tmax ^ 26)))) + ((((16380 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 13)) + (((12870 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 1))))

noncomputable def qz : MvPolynomial (Fin 6) ℤ :=
  qzg0

noncomputable def Pqz : P3Z :=
  Pqzg0

def Iqz (s q t : ℤ) : ℤ :=
  Iqzg0 s q t

def Mqz (Qmax Tmax : ℕ) : ℕ :=
  Mqzg0 Qmax Tmax

noncomputable def rzc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 8 + MvPolynomial.C (-24594570 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc0 : P3Z :=
  (MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7))

def Irzc0 (s q t : ℤ) : ℤ :=
  ((-27327300 : ℤ) * Int.pow s 104 * Int.pow q 39 * Int.pow t 13 + (-24594570 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 91)

noncomputable def rzc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc1 : P3Z :=
  (MvPolynomial.C (4294290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))

def Irzc1 (s q t : ℤ) : ℤ :=
  ((4294290 : ℤ) * Int.pow s 39 * Int.pow q 39 * Int.pow t 66 + (-27327300 : ℤ) * Int.pow s 26 * Int.pow q 39 * Int.pow t 19)

noncomputable def rzc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-9984975 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc2 : P3Z :=
  (MvPolynomial.C (-9984975 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))

def Irzc2 (s q t : ℤ) : ℤ :=
  ((-9984975 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 53 + (825825 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 28)

noncomputable def rzc3 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-10335325 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc3 : P3Z :=
  (MvPolynomial.C (-10335325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (275275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 4)

def Irzc3 (s q t : ℤ) : ℤ :=
  ((-10335325 : ℤ) * Int.pow s 26 * Int.pow q 65 * Int.pow t 29 + (275275 : ℤ) * Int.pow s 39 * Int.pow q 65 * Int.pow t 4)

noncomputable def rzc4 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 9 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc4 : P3Z :=
  (MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 9) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Irzc4 (s q t : ℤ) : ℤ :=
  ((-27327300 : ℤ) * Int.pow s 26 * Int.pow q 117 * Int.pow t 13 + (-19194175 : ℤ) * Int.pow s 39 * Int.pow q 79 * Int.pow t 26)

noncomputable def rzc5 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc5 : P3Z :=
  (MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))

def Irzc5 (s q t : ℤ) : ℤ :=
  ((511225 : ℤ) * Int.pow s 52 * Int.pow q 79 * Int.pow t 1 + (-12421500 : ℤ) * Int.pow s 26 * Int.pow q 79 * Int.pow t 15)

noncomputable def rzc6 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc6 : P3Z :=
  (MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-10510500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))

def Irzc6 (s q t : ℤ) : ℤ :=
  ((-10510500 : ℤ) * Int.pow s 65 * Int.pow q 41 * Int.pow t 14 + (-10510500 : ℤ) * Int.pow s 39 * Int.pow q 41 * Int.pow t 16)

noncomputable def rzc7 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 8)

noncomputable def Przc7 : P3Z :=
  (MvPolynomial.C (2732730 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc7 (s q t : ℤ) : ℤ :=
  ((2732730 : ℤ) * Int.pow s 52 * Int.pow q 3 * Int.pow t 65 + (-21471450 : ℤ) * Int.pow s 104 * Int.pow q 3 * Int.pow t 1)

noncomputable def rzc8 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-17177160 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc8 : P3Z :=
  (MvPolynomial.C (-17177160 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 7)

def Irzc8 (s q t : ℤ) : ℤ :=
  ((-17177160 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 79 + (-21471450 : ℤ) * Int.pow s 26 * Int.pow q 3 * Int.pow t 7)

noncomputable def rzc9 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-7432425 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc9 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))

def Irzc9 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 27 + (-7432425 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 41)

noncomputable def rzc10 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-7982975 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc10 : P3Z :=
  (MvPolynomial.C (175175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-7982975 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))

def Irzc10 (s q t : ℤ) : ℤ :=
  ((175175 : ℤ) * Int.pow s 52 * Int.pow q 29 * Int.pow t 3 + (-7982975 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 17)

noncomputable def rzc11 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc11 : P3Z :=
  (MvPolynomial.C (-19194175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (511225 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc11 (s q t : ℤ) : ℤ :=
  ((-19194175 : ℤ) * Int.pow s 39 * Int.pow q 55 * Int.pow t 26 + (511225 : ℤ) * Int.pow s 52 * Int.pow q 55 * Int.pow t 1)

noncomputable def rzc12 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc12 : P3Z :=
  (MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc12 (s q t : ℤ) : ℤ :=
  ((-12421500 : ℤ) * Int.pow s 26 * Int.pow q 55 * Int.pow t 15 + (-21471450 : ℤ) * Int.pow s 26 * Int.pow q 81 * Int.pow t 1)

noncomputable def rzc13 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc13 : P3Z :=
  (MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def Irzc13 (s q t : ℤ) : ℤ :=
  ((325325 : ℤ) * Int.pow s 65 * Int.pow q 43 + (-14825525 : ℤ) * Int.pow s 39 * Int.pow q 43 * Int.pow t 14)

noncomputable def rzc14 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc14 : P3Z :=
  (MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def Irzc14 (s q t : ℤ) : ℤ :=
  ((-9759750 : ℤ) * Int.pow s 26 * Int.pow q 43 * Int.pow t 3 + (-8258250 : ℤ) * Int.pow s 65 * Int.pow q 5 * Int.pow t 2)

noncomputable def rzc15 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc15 : P3Z :=
  (MvPolynomial.C (-8258250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (325325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1))

def Irzc15 (s q t : ℤ) : ℤ :=
  ((-8258250 : ℤ) * Int.pow s 39 * Int.pow q 5 * Int.pow t 4 + (325325 : ℤ) * Int.pow s 65 * Int.pow q 19)

noncomputable def rzc16 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc16 : P3Z :=
  (MvPolynomial.C (-14825525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def Irzc16 (s q t : ℤ) : ℤ :=
  ((-14825525 : ℤ) * Int.pow s 39 * Int.pow q 19 * Int.pow t 14 + (-9759750 : ℤ) * Int.pow s 26 * Int.pow q 19 * Int.pow t 3)

noncomputable def rzc17 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 9 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc17 : P3Z :=
  (MvPolynomial.C (-27327300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-21471450 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc17 (s q t : ℤ) : ℤ :=
  ((-27327300 : ℤ) * Int.pow s 26 * Int.pow q 45 * Int.pow t 13 + (-21471450 : ℤ) * Int.pow s 26 * Int.pow q 9 * Int.pow t 1)

noncomputable def rzc18 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 11 + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 9)

noncomputable def Przc18 : P3Z :=
  (MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 11) + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 9) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Irzc18 (s q t : ℤ) : ℤ :=
  ((-9249240 : ℤ) * Int.pow s 144 + (-27747720 : ℤ) * Int.pow s 118 * Int.pow t 26)

noncomputable def rzc19 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-18498480 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 8 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc19 : P3Z :=
  (MvPolynomial.C (-18498480 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 8) + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (2 : Fin 3)) ^ 6)

def Irzc19 (s q t : ℤ) : ℤ :=
  ((-18498480 : ℤ) * Int.pow s 40 * Int.pow t 104 + (-9249240 : ℤ) * Int.pow s 66 * Int.pow t 6)

noncomputable def rzc20 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-1778700 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc20 : P3Z :=
  (MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 2) + MvPolynomial.C (-1778700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))

def Irzc20 (s q t : ℤ) : ℤ :=
  ((-27747720 : ℤ) * Int.pow s 40 * Int.pow t 32 + (-1778700 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 40)

noncomputable def rzc21 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-8893500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-2964500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc21 : P3Z :=
  (MvPolynomial.C (-8893500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-2964500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))

def Irzc21 (s q t : ℤ) : ℤ :=
  ((-8893500 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 66 + (-2964500 : ℤ) * Int.pow s 66 * Int.pow q 26 * Int.pow t 16)

noncomputable def rzc22 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-10079300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc22 : P3Z :=
  (MvPolynomial.C (-10079300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6))

def Irzc22 (s q t : ℤ) : ℤ :=
  ((-10079300 : ℤ) * Int.pow s 40 * Int.pow q 26 * Int.pow t 42 + (-9249240 : ℤ) * Int.pow s 66 * Int.pow q 78)

noncomputable def rzc23 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc23 : P3Z :=
  (MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))

def Irzc23 (s q t : ℤ) : ℤ :=
  ((-27747720 : ℤ) * Int.pow s 40 * Int.pow q 78 * Int.pow t 26 + (-12421500 : ℤ) * Int.pow s 27 * Int.pow q 78 * Int.pow t 39)

noncomputable def rzc24 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-19519500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6)

noncomputable def Przc24 : P3Z :=
  (MvPolynomial.C (-19519500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def Irzc24 (s q t : ℤ) : ℤ :=
  ((-19519500 : ℤ) * Int.pow s 40 * Int.pow q 78 * Int.pow t 14 + (-5505500 : ℤ) * Int.pow s 79 * Int.pow q 40 * Int.pow t 13)

noncomputable def rzc25 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc25 : P3Z :=
  (MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def Irzc25 (s q t : ℤ) : ℤ :=
  ((-18718700 : ℤ) * Int.pow s 53 * Int.pow q 40 * Int.pow t 39 + (-4204200 : ℤ) * Int.pow s 66 * Int.pow q 40 * Int.pow t 2)

noncomputable def rzc26 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 8)

noncomputable def Przc26 : P3Z :=
  (MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2) + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc26 (s q t : ℤ) : ℤ :=
  ((-12612600 : ℤ) * Int.pow s 40 * Int.pow q 40 * Int.pow t 28 + (-3557400 : ℤ) * Int.pow s 105 * Int.pow q 2 * Int.pow t 1)

noncomputable def rzc27 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 6)

noncomputable def Przc27 : P3Z :=
  (MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def Irzc27 (s q t : ℤ) : ℤ :=
  ((-10672200 : ℤ) * Int.pow s 79 * Int.pow q 2 * Int.pow t 27 + (-3557400 : ℤ) * Int.pow s 79 * Int.pow q 2 * Int.pow t 3)

noncomputable def rzc28 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6)

noncomputable def Przc28 : P3Z :=
  (MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-5505500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def Irzc28 (s q t : ℤ) : ℤ :=
  ((-10672200 : ℤ) * Int.pow s 53 * Int.pow q 2 * Int.pow t 29 + (-5505500 : ℤ) * Int.pow s 79 * Int.pow q 16 * Int.pow t 13)

noncomputable def rzc29 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc29 : P3Z :=
  (MvPolynomial.C (-18718700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-4204200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def Irzc29 (s q t : ℤ) : ℤ :=
  ((-18718700 : ℤ) * Int.pow s 53 * Int.pow q 16 * Int.pow t 39 + (-4204200 : ℤ) * Int.pow s 66 * Int.pow q 16 * Int.pow t 2)

noncomputable def rzc30 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc30 : P3Z :=
  (MvPolynomial.C (-12612600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2) + MvPolynomial.C (-12421500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def Irzc30 (s q t : ℤ) : ℤ :=
  ((-12612600 : ℤ) * Int.pow s 40 * Int.pow q 16 * Int.pow t 28 + (-12421500 : ℤ) * Int.pow s 53 * Int.pow q 42 * Int.pow t 13)

noncomputable def rzc31 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-29279250 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc31 : P3Z :=
  (MvPolynomial.C (-29279250 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def Irzc31 (s q t : ℤ) : ℤ :=
  ((-29279250 : ℤ) * Int.pow s 27 * Int.pow q 42 * Int.pow t 27 + (-15336750 : ℤ) * Int.pow s 40 * Int.pow q 42 * Int.pow t 2)

noncomputable def rzc32 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc32 : P3Z :=
  (MvPolynomial.C (-9249240 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 6 + MvPolynomial.C (-27747720 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Irzc32 (s q t : ℤ) : ℤ :=
  ((-9249240 : ℤ) * Int.pow s 66 * Int.pow q 6 + (-27747720 : ℤ) * Int.pow s 40 * Int.pow q 6 * Int.pow t 26)

noncomputable def rzc33 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc33 : P3Z :=
  (MvPolynomial.C (-9759750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-15336750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))

def Irzc33 (s q t : ℤ) : ℤ :=
  ((-9759750 : ℤ) * Int.pow s 53 * Int.pow q 6 * Int.pow t 1 + (-15336750 : ℤ) * Int.pow s 27 * Int.pow q 6 * Int.pow t 15)

noncomputable def rzc34 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 8 + MvPolynomial.C (8198190 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc34 : P3Z :=
  (MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (8198190 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 7))

def Irzc34 (s q t : ℤ) : ℤ :=
  ((-16396380 : ℤ) * Int.pow s 106 * Int.pow q 13 * Int.pow t 13 + (8198190 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 91)

noncomputable def rzc35 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc35 : P3Z :=
  (MvPolynomial.C (38648610 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 5) + MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))

def Irzc35 (s q t : ℤ) : ℤ :=
  ((38648610 : ℤ) * Int.pow s 41 * Int.pow q 13 * Int.pow t 66 + (-16396380 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 19)

noncomputable def rzc36 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-14189175 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-22947925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc36 : P3Z :=
  (MvPolynomial.C (-14189175 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-22947925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))

def Irzc36 (s q t : ℤ) : ℤ :=
  ((-14189175 : ℤ) * Int.pow s 67 * Int.pow q 39 * Int.pow t 26 + (-22947925 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 52)

noncomputable def rzc37 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-6881875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (-20645625 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc37 : P3Z :=
  (MvPolynomial.C (-6881875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-20645625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def Irzc37 (s q t : ℤ) : ℤ :=
  ((-6881875 : ℤ) * Int.pow s 80 * Int.pow q 39 * Int.pow t 1 + (-20645625 : ℤ) * Int.pow s 54 * Int.pow q 39 * Int.pow t 27)

noncomputable def rzc38 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1576575 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc38 : P3Z :=
  (MvPolynomial.C (-1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (7432425 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 2))

def Irzc38 (s q t : ℤ) : ℤ :=
  ((-1576575 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 53 + (7432425 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 28)

noncomputable def rzc39 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-4729725 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc39 : P3Z :=
  (MvPolynomial.C (-4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)

def Irzc39 (s q t : ℤ) : ℤ :=
  ((-4729725 : ℤ) * Int.pow s 28 * Int.pow q 39 * Int.pow t 29 + (2477475 : ℤ) * Int.pow s 41 * Int.pow q 39 * Int.pow t 4)

noncomputable def rzc40 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 7 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc40 : P3Z :=
  (MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (24594570 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))

def Irzc40 (s q t : ℤ) : ℤ :=
  ((-16396380 : ℤ) * Int.pow s 28 * Int.pow q 91 * Int.pow t 13 + (24594570 : ℤ) * Int.pow s 54 * Int.pow q 1 * Int.pow t 65)

noncomputable def rzc41 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 8 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc41 : P3Z :=
  (MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))

def Irzc41 (s q t : ℤ) : ℤ :=
  ((-12882870 : ℤ) * Int.pow s 106 * Int.pow q 1 * Int.pow t 1 + (25765740 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 79)

noncomputable def rzc42 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc42 : P3Z :=
  (MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 7 + MvPolynomial.C (4729725 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def Irzc42 (s q t : ℤ) : ℤ :=
  ((-12882870 : ℤ) * Int.pow s 28 * Int.pow q 1 * Int.pow t 7 + (4729725 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 27)

noncomputable def rzc43 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc43 : P3Z :=
  (MvPolynomial.C (2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3) + MvPolynomial.C (1576575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def Irzc43 (s q t : ℤ) : ℤ :=
  ((2477475 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 41 + (1576575 : ℤ) * Int.pow s 54 * Int.pow q 27 * Int.pow t 3)

noncomputable def rzc44 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-2477475 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc44 : P3Z :=
  (MvPolynomial.C (-2477475 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Irzc44 (s q t : ℤ) : ℤ :=
  ((-2477475 : ℤ) * Int.pow s 28 * Int.pow q 27 * Int.pow t 17 + (-8783775 : ℤ) * Int.pow s 41 * Int.pow q 53 * Int.pow t 26)

noncomputable def rzc45 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc45 : P3Z :=
  (MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))

def Irzc45 (s q t : ℤ) : ℤ :=
  ((4601025 : ℤ) * Int.pow s 54 * Int.pow q 53 * Int.pow t 1 + (-7452900 : ℤ) * Int.pow s 28 * Int.pow q 53 * Int.pow t 15)

noncomputable def rzc46 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc46 : P3Z :=
  (MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def Irzc46 (s q t : ℤ) : ℤ :=
  ((-12882870 : ℤ) * Int.pow s 28 * Int.pow q 79 * Int.pow t 1 + (-6306300 : ℤ) * Int.pow s 67 * Int.pow q 15 * Int.pow t 14)

noncomputable def rzc47 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc47 : P3Z :=
  (MvPolynomial.C (-6306300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3))

def Irzc47 (s q t : ℤ) : ℤ :=
  ((-6306300 : ℤ) * Int.pow s 41 * Int.pow q 15 * Int.pow t 16 + (2927925 : ℤ) * Int.pow s 67 * Int.pow q 41)

noncomputable def rzc48 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc48 : P3Z :=
  (MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def Irzc48 (s q t : ℤ) : ℤ :=
  ((-4601025 : ℤ) * Int.pow s 41 * Int.pow q 41 * Int.pow t 14 + (-5855850 : ℤ) * Int.pow s 28 * Int.pow q 41 * Int.pow t 3)

noncomputable def rzc49 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-4379375 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 7 + MvPolynomial.C (-13138125 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc49 : P3Z :=
  (MvPolynomial.C (-4379375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 3 + MvPolynomial.C (-13138125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Irzc49 (s q t : ℤ) : ℤ :=
  ((-4379375 : ℤ) * Int.pow s 93 * Int.pow q 3 + (-13138125 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 26)

noncomputable def rzc50 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-14589575 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-28353325 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc50 : P3Z :=
  (MvPolynomial.C (-14589575 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-28353325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))

def Irzc50 (s q t : ℤ) : ℤ :=
  ((-14589575 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 14 + (-28353325 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 40)

noncomputable def rzc51 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc51 : P3Z :=
  (MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-4954950 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 4)

def Irzc51 (s q t : ℤ) : ℤ :=
  ((-4954950 : ℤ) * Int.pow s 67 * Int.pow q 3 * Int.pow t 2 + (-4954950 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 4)

noncomputable def rzc52 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc52 : P3Z :=
  (MvPolynomial.C (-8783775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc52 (s q t : ℤ) : ℤ :=
  ((-8783775 : ℤ) * Int.pow s 41 * Int.pow q 29 * Int.pow t 26 + (4601025 : ℤ) * Int.pow s 54 * Int.pow q 29 * Int.pow t 1)

noncomputable def rzc53 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc53 : P3Z :=
  (MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (2927925 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1))

def Irzc53 (s q t : ℤ) : ℤ :=
  ((-7452900 : ℤ) * Int.pow s 28 * Int.pow q 29 * Int.pow t 15 + (2927925 : ℤ) * Int.pow s 67 * Int.pow q 17)

noncomputable def rzc54 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc54 : P3Z :=
  (MvPolynomial.C (-4601025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def Irzc54 (s q t : ℤ) : ℤ :=
  ((-4601025 : ℤ) * Int.pow s 41 * Int.pow q 17 * Int.pow t 14 + (-5855850 : ℤ) * Int.pow s 28 * Int.pow q 17 * Int.pow t 3)

noncomputable def rzc55 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 7 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc55 : P3Z :=
  (MvPolynomial.C (-16396380 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-12882870 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc55 (s q t : ℤ) : ℤ :=
  ((-16396380 : ℤ) * Int.pow s 28 * Int.pow q 19 * Int.pow t 13 + (-12882870 : ℤ) * Int.pow s 28 * Int.pow q 7 * Int.pow t 1)

noncomputable def rzc56 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 8 + MvPolynomial.C (-14229600 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 6)

noncomputable def Przc56 : P3Z :=
  (MvPolynomial.C (-3557400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 8) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-14229600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))

def Irzc56 (s q t : ℤ) : ℤ :=
  ((-3557400 : ℤ) * Int.pow s 107 * Int.pow t 13 + (-14229600 : ℤ) * Int.pow s 81 * Int.pow t 39)

noncomputable def rzc57 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-18218200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc57 : P3Z :=
  (MvPolynomial.C (-10672200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-18218200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))

def Irzc57 (s q t : ℤ) : ℤ :=
  ((-10672200 : ℤ) * Int.pow s 55 * Int.pow t 65 + (-18218200 : ℤ) * Int.pow s 29 * Int.pow q 52 * Int.pow t 39)

noncomputable def rzc58 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-28628600 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-9937200 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc58 : P3Z :=
  (MvPolynomial.C (-28628600 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1) + MvPolynomial.C (-9937200 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1))

def Irzc58 (s q t : ℤ) : ℤ :=
  ((-28628600 : ℤ) * Int.pow s 42 * Int.pow q 52 * Int.pow t 14 + (-9937200 : ℤ) * Int.pow s 55 * Int.pow q 40 * Int.pow t 13)

noncomputable def rzc59 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-22122100 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-10224500 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc59 : P3Z :=
  (MvPolynomial.C (-22122100 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-10224500 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 2)

def Irzc59 (s q t : ℤ) : ℤ :=
  ((-22122100 : ℤ) * Int.pow s 29 * Int.pow q 40 * Int.pow t 27 + (-10224500 : ℤ) * Int.pow s 42 * Int.pow q 40 * Int.pow t 2)

noncomputable def rzc60 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-8281000 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-20820800 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc60 : P3Z :=
  (MvPolynomial.C (-8281000 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-20820800 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def Irzc60 (s q t : ℤ) : ℤ :=
  ((-8281000 : ℤ) * Int.pow s 55 * Int.pow q 16 * Int.pow t 13 + (-20820800 : ℤ) * Int.pow s 29 * Int.pow q 16 * Int.pow t 27)

noncomputable def rzc61 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-12269400 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-14314300 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)

noncomputable def Przc61 : P3Z :=
  (MvPolynomial.C (-12269400 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (-14314300 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc61 (s q t : ℤ) : ℤ :=
  ((-12269400 : ℤ) * Int.pow s 42 * Int.pow q 16 * Int.pow t 2 + (-14314300 : ℤ) * Int.pow s 55 * Int.pow q 4 * Int.pow t 1)

noncomputable def rzc62 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-22493900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-10685675 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc62 : P3Z :=
  (MvPolynomial.C (-22493900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1) + MvPolynomial.C (-10685675 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2))

def Irzc62 (s q t : ℤ) : ℤ :=
  ((-22493900 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 15 + (-10685675 : ℤ) * Int.pow s 69 * Int.pow q 13 * Int.pow t 26)

noncomputable def rzc63 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-18043025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-5780775 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6)

noncomputable def Przc63 : P3Z :=
  (MvPolynomial.C (-18043025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-5780775 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 1)

def Irzc63 (s q t : ℤ) : ℤ :=
  ((-18043025 : ℤ) * Int.pow s 43 * Int.pow q 13 * Int.pow t 52 + (-5780775 : ℤ) * Int.pow s 82 * Int.pow q 13 * Int.pow t 1)

noncomputable def rzc64 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-17342325 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-3678675 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 7)

noncomputable def Przc64 : P3Z :=
  (MvPolynomial.C (-17342325 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (-3678675 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ 1)

def Irzc64 (s q t : ℤ) : ℤ :=
  ((-17342325 : ℤ) * Int.pow s 56 * Int.pow q 13 * Int.pow t 27 + (-3678675 : ℤ) * Int.pow s 95 * Int.pow q 1)

noncomputable def rzc65 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-11036025 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-11286275 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5)

noncomputable def Przc65 : P3Z :=
  (MvPolynomial.C (-11036025 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 2) + MvPolynomial.C (-11286275 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def Irzc65 (s q t : ℤ) : ℤ :=
  ((-11036025 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 26 + (-11286275 : ℤ) * Int.pow s 69 * Int.pow q 1 * Int.pow t 14)

noncomputable def rzc66 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-22847825 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc66 : P3Z :=
  (MvPolynomial.C (-22847825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (216432216 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))

def Irzc66 (s q t : ℤ) : ℤ :=
  ((-22847825 : ℤ) * Int.pow s 43 * Int.pow q 1 * Int.pow t 40 + (216432216 : ℤ) * Int.pow s 31 * Int.pow t 65)

noncomputable def rzc67 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-11711700 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc67 : P3Z :=
  (MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-11711700 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 1))

def Irzc67 (s q t : ℤ) : ℤ :=
  ((-7452900 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 39 + (-11711700 : ℤ) * Int.pow s 44 * Int.pow q 26 * Int.pow t 14)

noncomputable def rzc68 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc68 : P3Z :=
  (MvPolynomial.C (41621580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2) + MvPolynomial.C (13873860 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 3)

def Irzc68 (s q t : ℤ) : ℤ :=
  ((41621580 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 27 + (13873860 : ℤ) * Int.pow s 31 * Int.pow q 26 * Int.pow t 3)

noncomputable def rzc69 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-17567550 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc69 : P3Z :=
  (MvPolynomial.C (-7452900 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 1) + MvPolynomial.C (-17567550 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 2))

def Irzc69 (s q t : ℤ) : ℤ :=
  ((-7452900 : ℤ) * Int.pow s 57 * Int.pow q 14 * Int.pow t 13 + (-17567550 : ℤ) * Int.pow s 31 * Int.pow q 14 * Int.pow t 27)

noncomputable def rzc70 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)

noncomputable def Przc70 : P3Z :=
  (MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 2 + MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3))

def Irzc70 (s q t : ℤ) : ℤ :=
  ((-9202050 : ℤ) * Int.pow s 44 * Int.pow q 14 * Int.pow t 2 + (25765740 : ℤ) * Int.pow s 44 * Int.pow q 40)

noncomputable def rzc71 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)

noncomputable def Przc71 : P3Z :=
  (MvPolynomial.C (-5855850 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 1 + MvPolynomial.C (-9202050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 1))

def Irzc71 (s q t : ℤ) : ℤ :=
  ((-5855850 : ℤ) * Int.pow s 57 * Int.pow q 2 * Int.pow t 1 + (-9202050 : ℤ) * Int.pow s 31 * Int.pow q 2 * Int.pow t 15)

noncomputable def rzc72 : MvPolynomial (Fin 6) ℤ :=
  MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3

noncomputable def Przc72 : P3Z :=
  MvPolynomial.C (25765740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1)

def Irzc72 (s q t : ℤ) : ℤ :=
  (25765740 : ℤ) * Int.pow s 44 * Int.pow q 16

noncomputable def rzg0 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc0 + rzc1) + rzc2) + rzc3) + rzc4) + rzc5) + rzc6) + rzc7)

noncomputable def Przg0 : P3Z :=
  (((((((Przc0 + Przc1) + Przc2) + Przc3) + Przc4) + Przc5) + Przc6) + Przc7)

def Irzg0 (s q t : ℤ) : ℤ :=
  (((((((Irzc0 s q t + Irzc1 s q t) + Irzc2 s q t) + Irzc3 s q t) + Irzc4 s q t) + Irzc5 s q t) + Irzc6 s q t) + Irzc7 s q t)

def Mrzg0 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((27327300 * (1 ^ 104)) * (Qmax ^ 39)) * (Tmax ^ 13)) + (((24594570 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 91))) + ((((4294290 * (1 ^ 39)) * (Qmax ^ 39)) * (Tmax ^ 66)) + (((27327300 * (1 ^ 26)) * (Qmax ^ 39)) * (Tmax ^ 19)))) + ((((9984975 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 53)) + (((825825 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 28)))) + ((((10335325 * (1 ^ 26)) * (Qmax ^ 65)) * (Tmax ^ 29)) + (((275275 * (1 ^ 39)) * (Qmax ^ 65)) * (Tmax ^ 4)))) + ((((27327300 * (1 ^ 26)) * (Qmax ^ 117)) * (Tmax ^ 13)) + (((19194175 * (1 ^ 39)) * (Qmax ^ 79)) * (Tmax ^ 26)))) + ((((511225 * (1 ^ 52)) * (Qmax ^ 79)) * (Tmax ^ 1)) + (((12421500 * (1 ^ 26)) * (Qmax ^ 79)) * (Tmax ^ 15)))) + ((((10510500 * (1 ^ 65)) * (Qmax ^ 41)) * (Tmax ^ 14)) + (((10510500 * (1 ^ 39)) * (Qmax ^ 41)) * (Tmax ^ 16)))) + ((((2732730 * (1 ^ 52)) * (Qmax ^ 3)) * (Tmax ^ 65)) + (((21471450 * (1 ^ 104)) * (Qmax ^ 3)) * (Tmax ^ 1))))

noncomputable def rzg1 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc8 + rzc9) + rzc10) + rzc11) + rzc12) + rzc13) + rzc14) + rzc15)

noncomputable def Przg1 : P3Z :=
  (((((((Przc8 + Przc9) + Przc10) + Przc11) + Przc12) + Przc13) + Przc14) + Przc15)

def Irzg1 (s q t : ℤ) : ℤ :=
  (((((((Irzc8 s q t + Irzc9 s q t) + Irzc10 s q t) + Irzc11 s q t) + Irzc12 s q t) + Irzc13 s q t) + Irzc14 s q t) + Irzc15 s q t)

def Mrzg1 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((17177160 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 79)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 3)) * (Tmax ^ 7))) + ((((525525 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 27)) + (((7432425 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 41)))) + ((((175175 * (1 ^ 52)) * (Qmax ^ 29)) * (Tmax ^ 3)) + (((7982975 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)))) + ((((19194175 * (1 ^ 39)) * (Qmax ^ 55)) * (Tmax ^ 26)) + (((511225 * (1 ^ 52)) * (Qmax ^ 55)) * (Tmax ^ 1)))) + ((((12421500 * (1 ^ 26)) * (Qmax ^ 55)) * (Tmax ^ 15)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 81)) * (Tmax ^ 1)))) + (((325325 * (1 ^ 65)) * (Qmax ^ 43)) + (((14825525 * (1 ^ 39)) * (Qmax ^ 43)) * (Tmax ^ 14)))) + ((((9759750 * (1 ^ 26)) * (Qmax ^ 43)) * (Tmax ^ 3)) + (((8258250 * (1 ^ 65)) * (Qmax ^ 5)) * (Tmax ^ 2)))) + ((((8258250 * (1 ^ 39)) * (Qmax ^ 5)) * (Tmax ^ 4)) + ((325325 * (1 ^ 65)) * (Qmax ^ 19))))

noncomputable def rzg2 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc16 + rzc17) + rzc18) + rzc19) + rzc20) + rzc21) + rzc22) + rzc23)

noncomputable def Przg2 : P3Z :=
  (((((((Przc16 + Przc17) + Przc18) + Przc19) + Przc20) + Przc21) + Przc22) + Przc23)

def Irzg2 (s q t : ℤ) : ℤ :=
  (((((((Irzc16 s q t + Irzc17 s q t) + Irzc18 s q t) + Irzc19 s q t) + Irzc20 s q t) + Irzc21 s q t) + Irzc22 s q t) + Irzc23 s q t)

def Mrzg2 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((14825525 * (1 ^ 39)) * (Qmax ^ 19)) * (Tmax ^ 14)) + (((9759750 * (1 ^ 26)) * (Qmax ^ 19)) * (Tmax ^ 3))) + ((((27327300 * (1 ^ 26)) * (Qmax ^ 45)) * (Tmax ^ 13)) + (((21471450 * (1 ^ 26)) * (Qmax ^ 9)) * (Tmax ^ 1)))) + ((9249240 * (1 ^ 144)) + ((27747720 * (1 ^ 118)) * (Tmax ^ 26)))) + (((18498480 * (1 ^ 40)) * (Tmax ^ 104)) + ((9249240 * (1 ^ 66)) * (Tmax ^ 6)))) + (((27747720 * (1 ^ 40)) * (Tmax ^ 32)) + (((1778700 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 40)))) + ((((8893500 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 66)) + (((2964500 * (1 ^ 66)) * (Qmax ^ 26)) * (Tmax ^ 16)))) + ((((10079300 * (1 ^ 40)) * (Qmax ^ 26)) * (Tmax ^ 42)) + ((9249240 * (1 ^ 66)) * (Qmax ^ 78)))) + ((((27747720 * (1 ^ 40)) * (Qmax ^ 78)) * (Tmax ^ 26)) + (((12421500 * (1 ^ 27)) * (Qmax ^ 78)) * (Tmax ^ 39))))

noncomputable def rzg3 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc24 + rzc25) + rzc26) + rzc27) + rzc28) + rzc29) + rzc30) + rzc31)

noncomputable def Przg3 : P3Z :=
  (((((((Przc24 + Przc25) + Przc26) + Przc27) + Przc28) + Przc29) + Przc30) + Przc31)

def Irzg3 (s q t : ℤ) : ℤ :=
  (((((((Irzc24 s q t + Irzc25 s q t) + Irzc26 s q t) + Irzc27 s q t) + Irzc28 s q t) + Irzc29 s q t) + Irzc30 s q t) + Irzc31 s q t)

def Mrzg3 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((19519500 * (1 ^ 40)) * (Qmax ^ 78)) * (Tmax ^ 14)) + (((5505500 * (1 ^ 79)) * (Qmax ^ 40)) * (Tmax ^ 13))) + ((((18718700 * (1 ^ 53)) * (Qmax ^ 40)) * (Tmax ^ 39)) + (((4204200 * (1 ^ 66)) * (Qmax ^ 40)) * (Tmax ^ 2)))) + ((((12612600 * (1 ^ 40)) * (Qmax ^ 40)) * (Tmax ^ 28)) + (((3557400 * (1 ^ 105)) * (Qmax ^ 2)) * (Tmax ^ 1)))) + ((((10672200 * (1 ^ 79)) * (Qmax ^ 2)) * (Tmax ^ 27)) + (((3557400 * (1 ^ 79)) * (Qmax ^ 2)) * (Tmax ^ 3)))) + ((((10672200 * (1 ^ 53)) * (Qmax ^ 2)) * (Tmax ^ 29)) + (((5505500 * (1 ^ 79)) * (Qmax ^ 16)) * (Tmax ^ 13)))) + ((((18718700 * (1 ^ 53)) * (Qmax ^ 16)) * (Tmax ^ 39)) + (((4204200 * (1 ^ 66)) * (Qmax ^ 16)) * (Tmax ^ 2)))) + ((((12612600 * (1 ^ 40)) * (Qmax ^ 16)) * (Tmax ^ 28)) + (((12421500 * (1 ^ 53)) * (Qmax ^ 42)) * (Tmax ^ 13)))) + ((((29279250 * (1 ^ 27)) * (Qmax ^ 42)) * (Tmax ^ 27)) + (((15336750 * (1 ^ 40)) * (Qmax ^ 42)) * (Tmax ^ 2))))

noncomputable def rzg4 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc32 + rzc33) + rzc34) + rzc35) + rzc36) + rzc37) + rzc38) + rzc39)

noncomputable def Przg4 : P3Z :=
  (((((((Przc32 + Przc33) + Przc34) + Przc35) + Przc36) + Przc37) + Przc38) + Przc39)

def Irzg4 (s q t : ℤ) : ℤ :=
  (((((((Irzc32 s q t + Irzc33 s q t) + Irzc34 s q t) + Irzc35 s q t) + Irzc36 s q t) + Irzc37 s q t) + Irzc38 s q t) + Irzc39 s q t)

def Mrzg4 (Qmax Tmax : ℕ) : ℕ :=
  ((((((((((9249240 * (1 ^ 66)) * (Qmax ^ 6)) + (((27747720 * (1 ^ 40)) * (Qmax ^ 6)) * (Tmax ^ 26))) + ((((9759750 * (1 ^ 53)) * (Qmax ^ 6)) * (Tmax ^ 1)) + (((15336750 * (1 ^ 27)) * (Qmax ^ 6)) * (Tmax ^ 15)))) + ((((16396380 * (1 ^ 106)) * (Qmax ^ 13)) * (Tmax ^ 13)) + (((8198190 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 91)))) + ((((38648610 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 66)) + (((16396380 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 19)))) + ((((14189175 * (1 ^ 67)) * (Qmax ^ 39)) * (Tmax ^ 26)) + (((22947925 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 52)))) + ((((6881875 * (1 ^ 80)) * (Qmax ^ 39)) * (Tmax ^ 1)) + (((20645625 * (1 ^ 54)) * (Qmax ^ 39)) * (Tmax ^ 27)))) + ((((1576575 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 53)) + (((7432425 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 28)))) + ((((4729725 * (1 ^ 28)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((2477475 * (1 ^ 41)) * (Qmax ^ 39)) * (Tmax ^ 4))))

noncomputable def rzg5 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc40 + rzc41) + rzc42) + rzc43) + rzc44) + rzc45) + rzc46) + rzc47)

noncomputable def Przg5 : P3Z :=
  (((((((Przc40 + Przc41) + Przc42) + Przc43) + Przc44) + Przc45) + Przc46) + Przc47)

def Irzg5 (s q t : ℤ) : ℤ :=
  (((((((Irzc40 s q t + Irzc41 s q t) + Irzc42 s q t) + Irzc43 s q t) + Irzc44 s q t) + Irzc45 s q t) + Irzc46 s q t) + Irzc47 s q t)

def Mrzg5 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((16396380 * (1 ^ 28)) * (Qmax ^ 91)) * (Tmax ^ 13)) + (((24594570 * (1 ^ 54)) * (Qmax ^ 1)) * (Tmax ^ 65))) + ((((12882870 * (1 ^ 106)) * (Qmax ^ 1)) * (Tmax ^ 1)) + (((25765740 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 79)))) + ((((12882870 * (1 ^ 28)) * (Qmax ^ 1)) * (Tmax ^ 7)) + (((4729725 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 27)))) + ((((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 41)) + (((1576575 * (1 ^ 54)) * (Qmax ^ 27)) * (Tmax ^ 3)))) + ((((2477475 * (1 ^ 28)) * (Qmax ^ 27)) * (Tmax ^ 17)) + (((8783775 * (1 ^ 41)) * (Qmax ^ 53)) * (Tmax ^ 26)))) + ((((4601025 * (1 ^ 54)) * (Qmax ^ 53)) * (Tmax ^ 1)) + (((7452900 * (1 ^ 28)) * (Qmax ^ 53)) * (Tmax ^ 15)))) + ((((12882870 * (1 ^ 28)) * (Qmax ^ 79)) * (Tmax ^ 1)) + (((6306300 * (1 ^ 67)) * (Qmax ^ 15)) * (Tmax ^ 14)))) + ((((6306300 * (1 ^ 41)) * (Qmax ^ 15)) * (Tmax ^ 16)) + ((2927925 * (1 ^ 67)) * (Qmax ^ 41))))

noncomputable def rzg6 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc48 + rzc49) + rzc50) + rzc51) + rzc52) + rzc53) + rzc54) + rzc55)

noncomputable def Przg6 : P3Z :=
  (((((((Przc48 + Przc49) + Przc50) + Przc51) + Przc52) + Przc53) + Przc54) + Przc55)

def Irzg6 (s q t : ℤ) : ℤ :=
  (((((((Irzc48 s q t + Irzc49 s q t) + Irzc50 s q t) + Irzc51 s q t) + Irzc52 s q t) + Irzc53 s q t) + Irzc54 s q t) + Irzc55 s q t)

def Mrzg6 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((4601025 * (1 ^ 41)) * (Qmax ^ 41)) * (Tmax ^ 14)) + (((5855850 * (1 ^ 28)) * (Qmax ^ 41)) * (Tmax ^ 3))) + (((4379375 * (1 ^ 93)) * (Qmax ^ 3)) + (((13138125 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 26)))) + ((((14589575 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 14)) + (((28353325 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 40)))) + ((((4954950 * (1 ^ 67)) * (Qmax ^ 3)) * (Tmax ^ 2)) + (((4954950 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 4)))) + ((((8783775 * (1 ^ 41)) * (Qmax ^ 29)) * (Tmax ^ 26)) + (((4601025 * (1 ^ 54)) * (Qmax ^ 29)) * (Tmax ^ 1)))) + ((((7452900 * (1 ^ 28)) * (Qmax ^ 29)) * (Tmax ^ 15)) + ((2927925 * (1 ^ 67)) * (Qmax ^ 17)))) + ((((4601025 * (1 ^ 41)) * (Qmax ^ 17)) * (Tmax ^ 14)) + (((5855850 * (1 ^ 28)) * (Qmax ^ 17)) * (Tmax ^ 3)))) + ((((16396380 * (1 ^ 28)) * (Qmax ^ 19)) * (Tmax ^ 13)) + (((12882870 * (1 ^ 28)) * (Qmax ^ 7)) * (Tmax ^ 1))))

noncomputable def rzg7 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc56 + rzc57) + rzc58) + rzc59) + rzc60) + rzc61) + rzc62) + rzc63)

noncomputable def Przg7 : P3Z :=
  (((((((Przc56 + Przc57) + Przc58) + Przc59) + Przc60) + Przc61) + Przc62) + Przc63)

def Irzg7 (s q t : ℤ) : ℤ :=
  (((((((Irzc56 s q t + Irzc57 s q t) + Irzc58 s q t) + Irzc59 s q t) + Irzc60 s q t) + Irzc61 s q t) + Irzc62 s q t) + Irzc63 s q t)

def Mrzg7 (Qmax Tmax : ℕ) : ℕ :=
  ((((((((((3557400 * (1 ^ 107)) * (Tmax ^ 13)) + ((14229600 * (1 ^ 81)) * (Tmax ^ 39))) + (((10672200 * (1 ^ 55)) * (Tmax ^ 65)) + (((18218200 * (1 ^ 29)) * (Qmax ^ 52)) * (Tmax ^ 39)))) + ((((28628600 * (1 ^ 42)) * (Qmax ^ 52)) * (Tmax ^ 14)) + (((9937200 * (1 ^ 55)) * (Qmax ^ 40)) * (Tmax ^ 13)))) + ((((22122100 * (1 ^ 29)) * (Qmax ^ 40)) * (Tmax ^ 27)) + (((10224500 * (1 ^ 42)) * (Qmax ^ 40)) * (Tmax ^ 2)))) + ((((8281000 * (1 ^ 55)) * (Qmax ^ 16)) * (Tmax ^ 13)) + (((20820800 * (1 ^ 29)) * (Qmax ^ 16)) * (Tmax ^ 27)))) + ((((12269400 * (1 ^ 42)) * (Qmax ^ 16)) * (Tmax ^ 2)) + (((14314300 * (1 ^ 55)) * (Qmax ^ 4)) * (Tmax ^ 1)))) + ((((22493900 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 15)) + (((10685675 * (1 ^ 69)) * (Qmax ^ 13)) * (Tmax ^ 26)))) + ((((18043025 * (1 ^ 43)) * (Qmax ^ 13)) * (Tmax ^ 52)) + (((5780775 * (1 ^ 82)) * (Qmax ^ 13)) * (Tmax ^ 1))))

noncomputable def rzg8 : MvPolynomial (Fin 6) ℤ :=
  (((((((rzc64 + rzc65) + rzc66) + rzc67) + rzc68) + rzc69) + rzc70) + rzc71)

noncomputable def Przg8 : P3Z :=
  (((((((Przc64 + Przc65) + Przc66) + Przc67) + Przc68) + Przc69) + Przc70) + Przc71)

def Irzg8 (s q t : ℤ) : ℤ :=
  (((((((Irzc64 s q t + Irzc65 s q t) + Irzc66 s q t) + Irzc67 s q t) + Irzc68 s q t) + Irzc69 s q t) + Irzc70 s q t) + Irzc71 s q t)

def Mrzg8 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((17342325 * (1 ^ 56)) * (Qmax ^ 13)) * (Tmax ^ 27)) + ((3678675 * (1 ^ 95)) * (Qmax ^ 1))) + ((((11036025 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 26)) + (((11286275 * (1 ^ 69)) * (Qmax ^ 1)) * (Tmax ^ 14)))) + ((((22847825 * (1 ^ 43)) * (Qmax ^ 1)) * (Tmax ^ 40)) + ((216432216 * (1 ^ 31)) * (Tmax ^ 65)))) + ((((7452900 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 39)) + (((11711700 * (1 ^ 44)) * (Qmax ^ 26)) * (Tmax ^ 14)))) + ((((41621580 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 27)) + (((13873860 * (1 ^ 31)) * (Qmax ^ 26)) * (Tmax ^ 3)))) + ((((7452900 * (1 ^ 57)) * (Qmax ^ 14)) * (Tmax ^ 13)) + (((17567550 * (1 ^ 31)) * (Qmax ^ 14)) * (Tmax ^ 27)))) + ((((9202050 * (1 ^ 44)) * (Qmax ^ 14)) * (Tmax ^ 2)) + ((25765740 * (1 ^ 44)) * (Qmax ^ 40)))) + ((((5855850 * (1 ^ 57)) * (Qmax ^ 2)) * (Tmax ^ 1)) + (((9202050 * (1 ^ 31)) * (Qmax ^ 2)) * (Tmax ^ 15))))

noncomputable def rzg9 : MvPolynomial (Fin 6) ℤ :=
  rzc72

noncomputable def Przg9 : P3Z :=
  Przc72

def Irzg9 (s q t : ℤ) : ℤ :=
  Irzc72 s q t

def Mrzg9 (Qmax Tmax : ℕ) : ℕ :=
  ((25765740 * (1 ^ 44)) * (Qmax ^ 16))

noncomputable def rz : MvPolynomial (Fin 6) ℤ :=
  (((((((((rzg0 + rzg1) + rzg2) + rzg3) + rzg4) + rzg5) + rzg6) + rzg7) + rzg8) + rzg9)

noncomputable def Prz : P3Z :=
  (((((((((Przg0 + Przg1) + Przg2) + Przg3) + Przg4) + Przg5) + Przg6) + Przg7) + Przg8) + Przg9)

def Irz (s q t : ℤ) : ℤ :=
  (((((((((Irzg0 s q t + Irzg1 s q t) + Irzg2 s q t) + Irzg3 s q t) + Irzg4 s q t) + Irzg5 s q t) + Irzg6 s q t) + Irzg7 s q t) + Irzg8 s q t) + Irzg9 s q t)

def Mrz (Qmax Tmax : ℕ) : ℕ :=
  (((((((((Mrzg0 Qmax Tmax + Mrzg1 Qmax Tmax) + Mrzg2 Qmax Tmax) + Mrzg3 Qmax Tmax) + Mrzg4 Qmax Tmax) + Mrzg5 Qmax Tmax) + Mrzg6 Qmax Tmax) + Mrzg7 Qmax Tmax) + Mrzg8 Qmax Tmax) + Mrzg9 Qmax Tmax)

noncomputable def V000002 : MvPolynomial (Fin 6) ℤ :=
  ((Lz - (Fz * qz)) - rz)

noncomputable def PV000002 : P3Z :=
  ((PLz - (PFz * Pqz)) - Prz)

def IV000002 (s q t : ℤ) : ℤ :=
  ((ILz s q t - (IFz s q t * Iqz s q t)) - Irz s q t)

def MV000002 (Qmax Tmax : ℕ) : ℕ :=
  ((MLz Qmax Tmax + (MFz Qmax Tmax * Mqz Qmax Tmax)) + Mrz Qmax Tmax)

def V000002B : ℕ := 1719405992162335231491762133989376840191230817536641503767211996414874785715729959285879213371586223364405107010521094398517612585135344445126727566799150121261897041216260092441566135393450008802317819735071981093932279906226707798665275

def Lexpr_c0 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C (30 / 11 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 7) * (MvPolynomial.X (5 : Fin 6)) ^ 2)) + MvPolynomial.C (30 / 7 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (75 / 143 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (75 / 91 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 143 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (25 / 91 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 77 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 49 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (30 / 11 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (30 / 7 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (75 / 143 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (75 / 91 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (25 / 143 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (25 / 91 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (25 / 77 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 49 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4)))

def Lexpr_c1 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C (25 / 77 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 5)) + MvPolynomial.C (25 / 49 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 77 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (25 / 49 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (120 / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (4 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (120 / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (4 : Fin 6)) ^ 8) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (300 / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (300 / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (100 / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (100 / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (100 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C (100 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (100 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C (100 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (270 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 7) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (270 / 7 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 3)))

def Lexpr_c2 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C (75 / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5)) + MvPolynomial.C (25 / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-25) / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-75) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (675 / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (675 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (225 / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (270 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (270 / 7 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (675 / 143 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (675 / 91 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (225 / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (225 / 91 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (225 / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4)))

def Lexpr_c3 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C (225 / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 5)) + MvPolynomial.C (225 / 49 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-25) / 143 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 7))) + MvPolynomial.C ((-75) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (25 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-25) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (225 / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (225 / 49 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (200 / 121 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (200 / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (300 / 121 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (250 / 77 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-50) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-100) / 121 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4)))

def Lexpr_c4 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C (50 / 77 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2)) + MvPolynomial.C (150 / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (100 / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (100 / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-25) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (125 / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (75 / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C (225 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (75 / 143 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 7))) + MvPolynomial.C (225 / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (25 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (25 / 13 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (216 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (540 / 13 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (180 / 13 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (180 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3)))

def Lexpr_c5 : MvPolynomial (Fin 6) ℂ := ((((((MvPolynomial.C (180 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3)) + MvPolynomial.C (300 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (150 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (120 / 13 : ℂ) * (((MvPolynomial.X (0 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (360 / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 7 * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (180 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 8 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (90 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 8 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2)))

def Lexpr : MvPolynomial (Fin 6) ℂ := Lexpr_c0 + Lexpr_c1 + Lexpr_c2 + Lexpr_c3 + Lexpr_c4 + Lexpr_c5

def qexpr : MvPolynomial (Fin 6) ℂ := (((((MvPolynomial.C (300 / 11 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2)) + MvPolynomial.C (150 / 7 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (120 / 13 : ℂ) * (((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C (360 / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (180 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (90 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2)))

def rexpr_c0 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-300) / 11 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 8)) + MvPolynomial.C ((-270) / 11 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 7) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (30 / 7 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-300) / 11 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-1425) / 143 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (75 / 91 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-1475) / 143 : ℂ) * (((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (25 / 91 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-300) / 11 : ℂ) * ((((MvPolynomial.X (2 : Fin 6)) ^ 9 * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-1475) / 77 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 49 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-1500) / 121 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-1500) / 143 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1500) / 143 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (30 / 11 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-150) / 7 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 8)))

def rexpr_c1 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-120) / 7 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 2)) + MvPolynomial.C ((-150) / 7 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 7) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (75 / 143 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-675) / 91 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (25 / 143 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-725) / 91 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-1475) / 77 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 49 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-1500) / 121 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-150) / 7 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (25 / 77 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-725) / 49 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-750) / 77 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-750) / 91 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-750) / 91 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (25 / 77 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5)))

def rexpr_c2 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-725) / 49 : ℂ) * ((((((MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3)) + MvPolynomial.C ((-750) / 77 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-300) / 11 : ℂ) * (((((MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-150) / 7 : ℂ) * ((((MvPolynomial.X (1 : Fin 6)) ^ 9 * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-120) / 13 : ℂ) * (((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (5 : Fin 6)) ^ 11))) + MvPolynomial.C ((-360) / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 9))) + MvPolynomial.C ((-240) / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (4 : Fin 6)) ^ 8) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-120) / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (3 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-360) / 13 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (3 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-300) / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1500) / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-500) / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1700) / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-120) / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-360) / 13 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-1500) / 121 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2)))

def rexpr_c3 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-1500) / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3)) + MvPolynomial.C ((-500) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-1700) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-600) / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1800) / 143 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-600) / 169 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 8))) + MvPolynomial.C ((-1800) / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-600) / 169 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-1800) / 169 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-500) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-1700) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-600) / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1800) / 143 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-1500) / 121 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-2250) / 77 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-750) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3)))

def rexpr_c4 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-120) / 13 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 5)) + MvPolynomial.C ((-360) / 13 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-750) / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-750) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) * (MvPolynomial.X (1 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-180) / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 8))) + MvPolynomial.C (90 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 7) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (270 / 7 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-180) / 11 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 6) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-2025) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-3275) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-625) / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-1875) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-225) / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (675 / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-675) / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (225 / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3)))

def rexpr_c5 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-180) / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 7) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2)) + MvPolynomial.C (270 / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-90) / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 8))) + MvPolynomial.C (180 / 7 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 6) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-90) / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 7) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (675 / 143 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C (225 / 91 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (225 / 143 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-225) / 91 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-675) / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-900) / 121 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-90) / 7 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 6) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-900) / 143 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-900) / 143 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 5)))

def rexpr_c6 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-225) / 49 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3)) + MvPolynomial.C ((-450) / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-625) / 143 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 7))) + MvPolynomial.C ((-1875) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1325) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-2575) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-450) / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-450) / 91 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-675) / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (225 / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-900) / 121 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (225 / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-225) / 49 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-450) / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-180) / 11 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 6) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-90) / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 7) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2)))

def rexpr_c7 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-600) / 169 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 8)) + MvPolynomial.C ((-2400) / 169 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 6))) + MvPolynomial.C ((-1800) / 169 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-200) / 11 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-200) / 7 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-1200) / 121 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-1700) / 77 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-500) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-1000) / 121 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-1600) / 77 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-600) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-100) / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-1100) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-1525) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-2575) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 4) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-75) / 13 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 6)))

def rexpr_c8 : MvPolynomial (Fin 6) ℂ := (((((((((((((((MvPolynomial.C ((-225) / 13 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 4)) + MvPolynomial.C ((-525) / 143 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 7))) + MvPolynomial.C ((-1575) / 143 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-1025) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 5))) + MvPolynomial.C ((-2075) / 91 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (216 : ℂ) * ((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 5) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-900) / 121 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-900) / 77 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (540 / 13 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C (180 / 13 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (2 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-900) / 121 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-1350) / 77 : ℂ) * (((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (4 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 2))) + MvPolynomial.C ((-450) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C (180 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6))) * (MvPolynomial.X (2 : Fin 6)) ^ 3) * (MvPolynomial.X (5 : Fin 6)) ^ 3))) + MvPolynomial.C ((-450) / 77 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 4))) + MvPolynomial.C ((-450) / 49 : ℂ) * ((((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 2) * (MvPolynomial.X (3 : Fin 6)) ^ 2) * (MvPolynomial.X (4 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 2)))

def rexpr_c9 : MvPolynomial (Fin 6) ℂ := MvPolynomial.C (180 / 7 : ℂ) * (((((MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (1 : Fin 6)) ^ 3) * (MvPolynomial.X (2 : Fin 6))) * (MvPolynomial.X (5 : Fin 6)) ^ 3))

def rexpr : MvPolynomial (Fin 6) ℂ := rexpr_c0 + rexpr_c1 + rexpr_c2 + rexpr_c3 + rexpr_c4 + rexpr_c5 + rexpr_c6 + rexpr_c7 + rexpr_c8 + rexpr_c9

end VanishJ3Mu000002


