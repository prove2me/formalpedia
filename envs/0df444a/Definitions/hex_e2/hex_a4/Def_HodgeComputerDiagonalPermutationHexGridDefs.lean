-- Prove2me | Definitions.hex_e2.hex_a4.Def_HodgeComputerDiagonalPermutationHexGridDefs
-- name    : HodgeComputerDiagonalPermutationHexGridDefs
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-08T01:01:39.936413+00:00
-- url     : https://prove2.me/theorems/e2a4e8b0-7a42-5ef8-a8c3-93755ac306f4
-- title:
--   Diagonal-permutation hex grid: polynomial data (D6, PD6, and chunks)
-- statement:
--   The polynomial data layer for the Kronecker-grid proof that D6 = 0, the integer identity behind the hex identity R = F * q + r for the DiagonalPermutation Hodge certificate. It defines D6 = (Rz - Fz * Qz) - Rzr in MvPolynomial (Fin 6) Z, its packed image PD6 in P3Z under the 6-to-3 exponent packing, the integer evaluation function ID6, the bound function MD6, and the base D6B, together with all chunk definitions (Rz/Fz/Qz/Rzr and their packed, integer-evaluation, and bound forms) and the packing map packHom. The downstream theorems (the RespectsBound statement, the per-q grid evaluations, and the assembly D6 = 0) are stated against these definitions.
-- source:
--   Prove2Me DiagonalPermutation mission (HodgeComputer.DiagonalPermutation.certificate); Engine A Kronecker-grid discharge of the hex identity R = F * q + r

import Definitions.hex_b0.hex_c4.Def_HodgeComputerFormal_PolyEncoding
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.CommRing

set_option autoImplicit false

noncomputable section

open MvPolynomial PolynomialEncoding.KroneckerCheck

namespace KronGrid

/-- The exponent packing: (a0..a5) ↦ (a0 + 13 a5, a1 + 13 a2, a3 + 13 a4).
Base-13 digits make it injective on the box {a : ∀ i, a i ≤ 12}. -/
def packExp (a : Fin 6 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (a 0 + 13 * a 5) + Finsupp.single 1 (a 1 + 13 * a 2) +
    Finsupp.single 2 (a 3 + 13 * a 4)

/-- The packing algebra hom: X0 ↦ S, X5 ↦ S^13, X1 ↦ Q, X2 ↦ Q^13,
X3 ↦ T, X4 ↦ T^13. -/
noncomputable def packHom : MvPolynomial (Fin 6) ℤ →ₐ[ℤ] P3Z :=
  MvPolynomial.aeval (fun i : Fin 6 =>
    match i with
    | 0 => MvPolynomial.X 0
    | 1 => MvPolynomial.X 1
    | 2 => (MvPolynomial.X 1) ^ 13
    | 3 => MvPolynomial.X 2
    | 4 => (MvPolynomial.X 2) ^ 13
    | _ => (MvPolynomial.X 0) ^ 13)

end KronGrid


open KronGrid
noncomputable def Rzc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (59290 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (59290 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzc0 : P3Z :=
  (MvPolynomial.C (59290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (59290 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6))
def IRzc0 (s q t : ℤ) : ℤ :=
  ((59290 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 52 + (59290 : ℤ) * Int.pow s 15 * Int.pow q 3 * Int.pow t 78)
noncomputable def Rzc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (210210 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5 + MvPolynomial.C (330330 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzc1 : P3Z :=
  (MvPolynomial.C (210210 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (330330 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))
def IRzc1 (s q t : ℤ) : ℤ :=
  ((210210 : ℤ) * Int.pow s 3 * Int.pow q 16 * Int.pow t 65 + (330330 : ℤ) * Int.pow s 16 * Int.pow q 16 * Int.pow t 40)
noncomputable def Rzc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (210210 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (330330 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4)
noncomputable def PRzc2 : P3Z :=
  (MvPolynomial.C (210210 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (330330 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4))
def IRzc2 (s q t : ℤ) : ℤ :=
  ((210210 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 39 + (330330 : ℤ) * Int.pow s 3 * Int.pow q 4 * Int.pow t 53)
noncomputable def Rzc3 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzc3 : P3Z :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzc3 (s q t : ℤ) : ℤ :=
  ((105105 : ℤ) * Int.pow s 4 * Int.pow q 39 * Int.pow t 29 + (165165 : ℤ) * Int.pow s 17 * Int.pow q 39 * Int.pow t 4)
noncomputable def Rzc4 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzc4 : P3Z :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzc4 (s q t : ℤ) : ℤ :=
  ((105105 : ℤ) * Int.pow s 30 * Int.pow q 3 * Int.pow t 3 + (165165 : ℤ) * Int.pow s 4 * Int.pow q 3 * Int.pow t 17)
noncomputable def Rzc5 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (118580 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (118580 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzc5 : P3Z :=
  (MvPolynomial.C (118580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (118580 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))
def IRzc5 (s q t : ℤ) : ℤ :=
  ((118580 : ℤ) * Int.pow s 44 * Int.pow t 16 + (118580 : ℤ) * Int.pow s 18 * Int.pow t 42)
noncomputable def Rzc6 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzc6 : P3Z :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzc6 (s q t : ℤ) : ℤ :=
  ((105105 : ℤ) * Int.pow s 6 * Int.pow q 13 * Int.pow t 29 + (165165 : ℤ) * Int.pow s 19 * Int.pow q 13 * Int.pow t 4)
noncomputable def Rzc7 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzc7 : P3Z :=
  (MvPolynomial.C (105105 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (6 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (165165 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6 * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzc7 (s q t : ℤ) : ℤ :=
  ((105105 : ℤ) * Int.pow s 32 * Int.pow q 1 * Int.pow t 3 + (165165 : ℤ) * Int.pow s 6 * Int.pow q 1 * Int.pow t 17)
noncomputable def Rzc8 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2312310 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 6 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-924924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 9 * (MvPolynomial.X (3 : Fin 6)) ^ 3)
noncomputable def PRzc8 : P3Z :=
  (MvPolynomial.C (2312310 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 6 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ 3)
def IRzc8 (s q t : ℤ) : ℤ :=
  ((2312310 : ℤ) * Int.pow s 6 * Int.pow q 3 * Int.pow t 39 + (-924924 : ℤ) * Int.pow s 9 * Int.pow t 3)
noncomputable def Rzg0 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzc0 + Rzc1) + Rzc2) + Rzc3) + Rzc4) + Rzc5) + Rzc6) + Rzc7)
noncomputable def PRzg0 : P3Z :=
  (((((((PRzc0 + PRzc1) + PRzc2) + PRzc3) + PRzc4) + PRzc5) + PRzc6) + PRzc7)
def IRzg0 (s q t : ℤ) : ℤ :=
  (((((((IRzc0 s q t + IRzc1 s q t) + IRzc2 s q t) + IRzc3 s q t) + IRzc4 s q t) + IRzc5 s q t) + IRzc6 s q t) + IRzc7 s q t)
def MRzg0 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((59290 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 52)) + (((59290 * (1 ^ 15)) * (Qmax ^ 3)) * (Tmax ^ 78))) + ((((210210 * (1 ^ 3)) * (Qmax ^ 16)) * (Tmax ^ 65)) + (((330330 * (1 ^ 16)) * (Qmax ^ 16)) * (Tmax ^ 40)))) + ((((210210 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 39)) + (((330330 * (1 ^ 3)) * (Qmax ^ 4)) * (Tmax ^ 53)))) + ((((105105 * (1 ^ 4)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((165165 * (1 ^ 17)) * (Qmax ^ 39)) * (Tmax ^ 4)))) + ((((105105 * (1 ^ 30)) * (Qmax ^ 3)) * (Tmax ^ 3)) + (((165165 * (1 ^ 4)) * (Qmax ^ 3)) * (Tmax ^ 17)))) + (((118580 * (1 ^ 44)) * (Tmax ^ 16)) + ((118580 * (1 ^ 18)) * (Tmax ^ 42)))) + ((((105105 * (1 ^ 6)) * (Qmax ^ 13)) * (Tmax ^ 29)) + (((165165 * (1 ^ 19)) * (Qmax ^ 13)) * (Tmax ^ 4)))) + ((((105105 * (1 ^ 32)) * (Qmax ^ 1)) * (Tmax ^ 3)) + (((165165 * (1 ^ 6)) * (Qmax ^ 1)) * (Tmax ^ 17))))
noncomputable def Rzg1 : MvPolynomial (Fin 6) ℤ :=
  Rzc8
noncomputable def PRzg1 : P3Z :=
  PRzc8
def IRzg1 (s q t : ℤ) : ℤ :=
  IRzc8 s q t
def MRzg1 (Qmax Tmax : ℕ) : ℕ :=
  ((((2312310 * (1 ^ 6)) * (Qmax ^ 3)) * (Tmax ^ 39)) + ((924924 * (1 ^ 9)) * (Tmax ^ 3)))
noncomputable def Rz : MvPolynomial (Fin 6) ℤ :=
  (Rzg0 + Rzg1)
noncomputable def PRz : P3Z :=
  (PRzg0 + PRzg1)
def IRz (s q t : ℤ) : ℤ :=
  (IRzg0 s q t + IRzg1 s q t)
def MRz (Qmax Tmax : ℕ) : ℕ :=
  (MRzg0 Qmax Tmax + MRzg1 Qmax Tmax)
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
noncomputable def Qzc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PQzc0 : P3Z :=
  (MvPolynomial.C (525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IQzc0 (s q t : ℤ) : ℤ :=
  ((525 : ℤ) * Int.pow q 13 * Int.pow t 29 + (825 : ℤ) * Int.pow s 13 * Int.pow q 13 * Int.pow t 4)
noncomputable def Qzc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PQzc1 : P3Z :=
  (MvPolynomial.C (525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IQzc1 (s q t : ℤ) : ℤ :=
  ((525 : ℤ) * Int.pow s 26 * Int.pow q 1 * Int.pow t 3 + (825 : ℤ) * Int.pow q 1 * Int.pow t 17)
noncomputable def Qzc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (2310 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3)
noncomputable def PQzc2 : P3Z :=
  (MvPolynomial.C (2310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 3)
def IQzc2 (s q t : ℤ) : ℤ :=
  ((2310 : ℤ) * Int.pow q 3 * Int.pow t 39 + (-924 : ℤ) * Int.pow s 3 * Int.pow t 3)
noncomputable def Qzg0 : MvPolynomial (Fin 6) ℤ :=
  ((Qzc0 + Qzc1) + Qzc2)
noncomputable def PQzg0 : P3Z :=
  ((PQzc0 + PQzc1) + PQzc2)
def IQzg0 (s q t : ℤ) : ℤ :=
  ((IQzc0 s q t + IQzc1 s q t) + IQzc2 s q t)
def MQzg0 (Qmax Tmax : ℕ) : ℕ :=
  (((((525 * (Qmax ^ 13)) * (Tmax ^ 29)) + (((825 * (1 ^ 13)) * (Qmax ^ 13)) * (Tmax ^ 4))) + ((((525 * (1 ^ 26)) * (Qmax ^ 1)) * (Tmax ^ 3)) + ((825 * (Qmax ^ 1)) * (Tmax ^ 17)))) + (((2310 * (Qmax ^ 3)) * (Tmax ^ 39)) + ((924 * (1 ^ 3)) * (Tmax ^ 3))))
noncomputable def Qz : MvPolynomial (Fin 6) ℤ :=
  Qzg0
noncomputable def PQz : P3Z :=
  PQzg0
def IQz (s q t : ℤ) : ℤ :=
  IQzg0 s q t
def MQz (Qmax Tmax : ℕ) : ℕ :=
  MQzg0 Qmax Tmax
noncomputable def Rzrc0 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 8)
noncomputable def PRzrc0 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 8))
def IRzrc0 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow s 78 * Int.pow q 13 * Int.pow t 29 + (-525525 : ℤ) * Int.pow q 13 * Int.pow t 107)
noncomputable def Rzrc1 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 7 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc1 : P3Z :=
  (MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 6))
def IRzrc1 (s q t : ℤ) : ℤ :=
  ((-825825 : ℤ) * Int.pow s 91 * Int.pow q 13 * Int.pow t 4 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 13 * Int.pow t 82)
noncomputable def Rzrc2 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 9 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 10 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc2 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (9 + 13 * 2) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 10)
def IRzrc2 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow q 13 * Int.pow t 35 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 13 * Int.pow t 10)
noncomputable def Rzrc3 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 5 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc3 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 5) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 3))
def IRzrc3 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow q 39 * Int.pow t 69 + (-317625 : ℤ) * Int.pow s 13 * Int.pow q 39 * Int.pow t 44)
noncomputable def Rzrc4 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 7 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc4 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 3) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (7 + 13 * 1))
def IRzrc4 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow q 39 * Int.pow t 45 + (-317625 : ℤ) * Int.pow s 13 * Int.pow q 39 * Int.pow t 20)
noncomputable def Rzrc5 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 7 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (2 : Fin 6)) ^ 7 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc5 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 7) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc5 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow q 91 * Int.pow t 29 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 91 * Int.pow t 4)
noncomputable def Rzrc6 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 8 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc6 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 8) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 6))
def IRzrc6 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow s 104 * Int.pow q 1 * Int.pow t 3 + (-525525 : ℤ) * Int.pow s 26 * Int.pow q 1 * Int.pow t 81)
noncomputable def Rzrc7 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 7)
noncomputable def PRzrc7 : P3Z :=
  (MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 7))
def IRzrc7 (s q t : ℤ) : ℤ :=
  ((-825825 : ℤ) * Int.pow s 78 * Int.pow q 1 * Int.pow t 17 + (-825825 : ℤ) * Int.pow q 1 * Int.pow t 95)
noncomputable def Rzrc8 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 9 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 10 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzrc8 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ 9 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (10 + 13 * 1))
def IRzrc8 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow s 26 * Int.pow q 1 * Int.pow t 9 + (-825825 : ℤ) * Int.pow q 1 * Int.pow t 23)
noncomputable def Rzrc9 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 4)
noncomputable def PRzrc9 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 4))
def IRzrc9 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 26 * Int.pow q 27 * Int.pow t 43 + (-317625 : ℤ) * Int.pow q 27 * Int.pow t 57)
noncomputable def Rzrc10 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 7 * (MvPolynomial.X (4 : Fin 6)) ^ 2)
noncomputable def PRzrc10 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (7 + 13 * 2))
def IRzrc10 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 26 * Int.pow q 27 * Int.pow t 19 + (-317625 : ℤ) * Int.pow q 27 * Int.pow t 33)
noncomputable def Rzrc11 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc11 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzrc11 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 13 * Int.pow q 53 * Int.pow t 42 + (-589875 : ℤ) * Int.pow s 26 * Int.pow q 53 * Int.pow t 17)
noncomputable def Rzrc12 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc12 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2) + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 6)
def IRzrc12 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow q 53 * Int.pow t 31 + (-375375 : ℤ) * Int.pow s 13 * Int.pow q 53 * Int.pow t 6)
noncomputable def Rzrc13 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzrc13 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzrc13 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow s 26 * Int.pow q 79 * Int.pow t 3 + (-825825 : ℤ) * Int.pow q 79 * Int.pow t 17)
noncomputable def Rzrc14 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 4)
noncomputable def PRzrc14 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 5)
def IRzrc14 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 39 * Int.pow q 15 * Int.pow t 30 + (-317625 : ℤ) * Int.pow s 52 * Int.pow q 15 * Int.pow t 5)
noncomputable def Rzrc15 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 7 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc15 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 2) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 7)
def IRzrc15 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 13 * Int.pow q 15 * Int.pow t 32 + (-317625 : ℤ) * Int.pow s 26 * Int.pow q 15 * Int.pow t 7)
noncomputable def Rzrc16 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc16 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))
def IRzrc16 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 39 * Int.pow q 41 * Int.pow t 16 + (-589875 : ℤ) * Int.pow s 13 * Int.pow q 41 * Int.pow t 30)
noncomputable def Rzrc17 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzrc17 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 5 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))
def IRzrc17 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 26 * Int.pow q 41 * Int.pow t 5 + (-375375 : ℤ) * Int.pow q 41 * Int.pow t 19)
noncomputable def Rzrc18 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 6 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 9)
noncomputable def PRzrc18 : P3Z :=
  (MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 9))
def IRzrc18 (s q t : ℤ) : ℤ :=
  ((-2312310 : ℤ) * Int.pow s 78 * Int.pow q 3 * Int.pow t 39 + (-2312310 : ℤ) * Int.pow q 3 * Int.pow t 117)
noncomputable def Rzrc19 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 5 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc19 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 4 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))
def IRzrc19 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 65 * Int.pow q 3 * Int.pow t 4 + (-317625 : ℤ) * Int.pow s 39 * Int.pow q 3 * Int.pow t 18)
noncomputable def Rzrc20 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 3)
noncomputable def PRzrc20 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 3))
def IRzrc20 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 39 * Int.pow q 3 * Int.pow t 6 + (-2312310 : ℤ) * Int.pow q 3 * Int.pow t 45)
noncomputable def Rzrc21 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 7 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 6)
noncomputable def PRzrc21 : P3Z :=
  (MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (7 + 13 * 1) + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 6))
def IRzrc21 (s q t : ℤ) : ℤ :=
  ((-317625 : ℤ) * Int.pow s 13 * Int.pow q 3 * Int.pow t 20 + (-889350 : ℤ) * Int.pow q 29 * Int.pow t 79)
noncomputable def Rzrc22 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4)
noncomputable def PRzrc22 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 4))
def IRzrc22 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 13 * Int.pow q 29 * Int.pow t 42 + (-889350 : ℤ) * Int.pow q 29 * Int.pow t 55)
noncomputable def Rzrc23 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 2)
noncomputable def PRzrc23 : P3Z :=
  (MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2))
def IRzrc23 (s q t : ℤ) : ℤ :=
  ((-589875 : ℤ) * Int.pow s 26 * Int.pow q 29 * Int.pow t 17 + (-238875 : ℤ) * Int.pow q 29 * Int.pow t 31)
noncomputable def Rzrc24 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 3)
noncomputable def PRzrc24 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))
def IRzrc24 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 13 * Int.pow q 29 * Int.pow t 6 + (-2312310 : ℤ) * Int.pow q 81 * Int.pow t 39)
noncomputable def Rzrc25 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc25 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))
def IRzrc25 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 39 * Int.pow q 17 * Int.pow t 16 + (-589875 : ℤ) * Int.pow s 13 * Int.pow q 17 * Int.pow t 30)
noncomputable def Rzrc26 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzrc26 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 5 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1))
def IRzrc26 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 26 * Int.pow q 17 * Int.pow t 5 + (-375375 : ℤ) * Int.pow q 17 * Int.pow t 19)
noncomputable def Rzrc27 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3)
noncomputable def PRzrc27 : P3Z :=
  (MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (4 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))
def IRzrc27 (s q t : ℤ) : ℤ :=
  ((-1651650 : ℤ) * Int.pow s 13 * Int.pow q 43 * Int.pow t 52 + (-1051050 : ℤ) * Int.pow q 43 * Int.pow t 41)
noncomputable def Rzrc28 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc28 : P3Z :=
  (MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (-889350 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 5 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))
def IRzrc28 (s q t : ℤ) : ℤ :=
  ((-889350 : ℤ) * Int.pow s 39 * Int.pow q 5 * Int.pow t 40 + (-889350 : ℤ) * Int.pow s 13 * Int.pow q 5 * Int.pow t 42)
noncomputable def Rzrc29 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 2 * (MvPolynomial.X (4 : Fin 6)) ^ 3)
noncomputable def PRzrc29 : P3Z :=
  (MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4) + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (2 + 13 * 3))
def IRzrc29 (s q t : ℤ) : ℤ :=
  ((-1651650 : ℤ) * Int.pow s 13 * Int.pow q 19 * Int.pow t 52 + (-1051050 : ℤ) * Int.pow q 19 * Int.pow t 41)
noncomputable def Rzrc30 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc30 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (6 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc30 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow q 19 * Int.pow t 29 + (-825825 : ℤ) * Int.pow s 13 * Int.pow q 19 * Int.pow t 4)
noncomputable def Rzrc31 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 7 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 7 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzrc31 : P3Z :=
  (MvPolynomial.C (-525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-825825 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 7 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzrc31 (s q t : ℤ) : ℤ :=
  ((-525525 : ℤ) * Int.pow s 26 * Int.pow q 7 * Int.pow t 3 + (-825825 : ℤ) * Int.pow q 7 * Int.pow t 17)
noncomputable def Rzrc32 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 6)) ^ 9 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4)
noncomputable def PRzrc32 : P3Z :=
  (MvPolynomial.C (-2312310 : ℤ) * (MvPolynomial.X (1 : Fin 3)) ^ 9 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3) + MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 4))
def IRzrc32 (s q t : ℤ) : ℤ :=
  ((-2312310 : ℤ) * Int.pow q 9 * Int.pow t 39 + (-238875 : ℤ) * Int.pow s 1 * Int.pow q 52 * Int.pow t 55)
noncomputable def Rzrc33 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc33 : P3Z :=
  (MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 4) * (MvPolynomial.X (2 : Fin 3)) ^ 5)
def IRzrc33 (s q t : ℤ) : ℤ :=
  ((-750750 : ℤ) * Int.pow s 14 * Int.pow q 52 * Int.pow t 30 + (-589875 : ℤ) * Int.pow s 27 * Int.pow q 52 * Int.pow t 5)
noncomputable def Rzrc34 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc34 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc34 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 27 * Int.pow q 40 * Int.pow t 29 + (-375375 : ℤ) * Int.pow s 40 * Int.pow q 40 * Int.pow t 4)
noncomputable def Rzrc35 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc35 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))
def IRzrc35 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 1 * Int.pow q 40 * Int.pow t 43 + (-589875 : ℤ) * Int.pow s 14 * Int.pow q 40 * Int.pow t 18)
noncomputable def Rzrc36 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc36 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc36 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 27 * Int.pow q 16 * Int.pow t 29 + (-375375 : ℤ) * Int.pow s 40 * Int.pow q 16 * Int.pow t 4)
noncomputable def Rzrc37 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc37 : P3Z :=
  (MvPolynomial.C (-375375 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))
def IRzrc37 (s q t : ℤ) : ℤ :=
  ((-375375 : ℤ) * Int.pow s 1 * Int.pow q 16 * Int.pow t 43 + (-589875 : ℤ) * Int.pow s 14 * Int.pow q 16 * Int.pow t 18)
noncomputable def Rzrc38 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5 + MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc38 : P3Z :=
  (MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5) + MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3))
def IRzrc38 (s q t : ℤ) : ℤ :=
  ((-1051050 : ℤ) * Int.pow s 1 * Int.pow q 42 * Int.pow t 65 + (-1651650 : ℤ) * Int.pow s 14 * Int.pow q 42 * Int.pow t 40)
noncomputable def Rzrc39 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc39 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzrc39 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 53 * Int.pow q 4 * Int.pow t 3 + (-750750 : ℤ) * Int.pow s 27 * Int.pow q 4 * Int.pow t 17)
noncomputable def Rzrc40 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc40 : P3Z :=
  (MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2) + MvPolynomial.C (-1051050 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (1 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))
def IRzrc40 (s q t : ℤ) : ℤ :=
  ((-589875 : ℤ) * Int.pow s 1 * Int.pow q 4 * Int.pow t 31 + (-1051050 : ℤ) * Int.pow s 27 * Int.pow q 6 * Int.pow t 39)
noncomputable def Rzrc41 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 1 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 + MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc41 : P3Z :=
  (MvPolynomial.C (-1651650 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 1 * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))
def IRzrc41 (s q t : ℤ) : ℤ :=
  ((-1651650 : ℤ) * Int.pow s 1 * Int.pow q 6 * Int.pow t 53 + (-202125 : ℤ) * Int.pow s 41 * Int.pow q 13 * Int.pow t 42)
noncomputable def Rzrc42 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 4)
noncomputable def PRzrc42 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 5) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzrc42 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 15 * Int.pow q 13 * Int.pow t 68 + (-317625 : ℤ) * Int.pow s 54 * Int.pow q 13 * Int.pow t 17)
noncomputable def Rzrc43 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 5)
noncomputable def PRzrc43 : P3Z :=
  (MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 5) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))
def IRzrc43 (s q t : ℤ) : ℤ :=
  ((-317625 : ℤ) * Int.pow s 28 * Int.pow q 13 * Int.pow t 43 + (-202125 : ℤ) * Int.pow s 67 * Int.pow q 1 * Int.pow t 16)
noncomputable def Rzrc44 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc44 : P3Z :=
  (MvPolynomial.C (-202125 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3) + MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))
def IRzrc44 (s q t : ℤ) : ℤ :=
  ((-202125 : ℤ) * Int.pow s 41 * Int.pow q 1 * Int.pow t 42 + (-317625 : ℤ) * Int.pow s 41 * Int.pow q 1 * Int.pow t 30)
noncomputable def Rzrc45 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-830060 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc45 : P3Z :=
  (MvPolynomial.C (-317625 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 1 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 4) + MvPolynomial.C (-830060 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 4))
def IRzrc45 (s q t : ℤ) : ℤ :=
  ((-317625 : ℤ) * Int.pow s 15 * Int.pow q 1 * Int.pow t 56 + (-830060 : ℤ) * Int.pow s 41 * Int.pow q 3 * Int.pow t 52)
noncomputable def Rzrc46 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-830060 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 2 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 6)
noncomputable def PRzrc46 : P3Z :=
  (MvPolynomial.C (-830060 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (2 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 6) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 3)
def IRzrc46 (s q t : ℤ) : ℤ :=
  ((-830060 : ℤ) * Int.pow s 15 * Int.pow q 3 * Int.pow t 78 + (924924 : ℤ) * Int.pow s 81 * Int.pow t 3)
noncomputable def Rzrc47 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 6 + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 9)
noncomputable def PRzrc47 : P3Z :=
  (MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 6) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 9)
def IRzrc47 (s q t : ℤ) : ℤ :=
  ((924924 : ℤ) * Int.pow s 3 * Int.pow t 81 + (924924 : ℤ) * Int.pow s 3 * Int.pow t 9)
noncomputable def Rzrc48 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 4 + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc48 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 4) + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 2))
def IRzrc48 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 3 * Int.pow q 26 * Int.pow t 55 + (-750750 : ℤ) * Int.pow s 16 * Int.pow q 26 * Int.pow t 30)
noncomputable def Rzrc49 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc49 : P3Z :=
  (MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ 5)
def IRzrc49 (s q t : ℤ) : ℤ :=
  ((355740 : ℤ) * Int.pow s 3 * Int.pow q 26 * Int.pow t 43 + (-589875 : ℤ) * Int.pow s 29 * Int.pow q 26 * Int.pow t 5)
noncomputable def Rzrc50 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (4 : Fin 6)) ^ 1 + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 3)
noncomputable def PRzrc50 : P3Z :=
  (MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 2) * (MvPolynomial.X (2 : Fin 3)) ^ (6 + 13 * 1) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 6) * (MvPolynomial.X (2 : Fin 3)) ^ 3)
def IRzrc50 (s q t : ℤ) : ℤ :=
  ((355740 : ℤ) * Int.pow s 3 * Int.pow q 26 * Int.pow t 19 + (924924 : ℤ) * Int.pow s 3 * Int.pow q 78 * Int.pow t 3)
noncomputable def Rzrc51 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-477750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc51 : P3Z :=
  (MvPolynomial.C (-477750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc51 (s q t : ℤ) : ℤ :=
  ((-477750 : ℤ) * Int.pow s 29 * Int.pow q 14 * Int.pow t 29 + (-750750 : ℤ) * Int.pow s 42 * Int.pow q 14 * Int.pow t 4)
noncomputable def Rzrc52 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 + MvPolynomial.C (-1179750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc52 : P3Z :=
  (MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 3) + MvPolynomial.C (-1179750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 1))
def IRzrc52 (s q t : ℤ) : ℤ :=
  ((-750750 : ℤ) * Int.pow s 3 * Int.pow q 14 * Int.pow t 43 + (-1179750 : ℤ) * Int.pow s 16 * Int.pow q 14 * Int.pow t 18)
noncomputable def Rzrc53 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (660660 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (420420 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 1 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 5)
noncomputable def PRzrc53 : P3Z :=
  (MvPolynomial.C (660660 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (420420 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (1 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 5)
def IRzrc53 (s q t : ℤ) : ℤ :=
  ((660660 : ℤ) * Int.pow s 16 * Int.pow q 40 * Int.pow t 16 + (420420 : ℤ) * Int.pow s 3 * Int.pow q 40 * Int.pow t 5)
noncomputable def Rzrc54 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 4 + MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 3)
noncomputable def PRzrc54 : P3Z :=
  (MvPolynomial.C (-238875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 4) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 3) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc54 (s q t : ℤ) : ℤ :=
  ((-238875 : ℤ) * Int.pow s 55 * Int.pow q 2 * Int.pow t 3 + (355740 : ℤ) * Int.pow s 42 * Int.pow q 2 * Int.pow t 4)
noncomputable def Rzrc55 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 5 * (MvPolynomial.X (4 : Fin 6)) ^ 2)
noncomputable def PRzrc55 : P3Z :=
  (MvPolynomial.C (-750750 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1) + MvPolynomial.C (-589875 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ (5 + 13 * 2))
def IRzrc55 (s q t : ℤ) : ℤ :=
  ((-750750 : ℤ) * Int.pow s 29 * Int.pow q 2 * Int.pow t 17 + (-589875 : ℤ) * Int.pow s 3 * Int.pow q 2 * Int.pow t 31)
noncomputable def Rzrc56 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 2 * (MvPolynomial.X (3 : Fin 6)) ^ 6 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (-840840 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 5)
noncomputable def PRzrc56 : P3Z :=
  (MvPolynomial.C (355740 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ 2 * (MvPolynomial.X (2 : Fin 3)) ^ 6 + MvPolynomial.C (-840840 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 5))
def IRzrc56 (s q t : ℤ) : ℤ :=
  ((355740 : ℤ) * Int.pow s 16 * Int.pow q 2 * Int.pow t 6 + (-840840 : ℤ) * Int.pow s 3 * Int.pow q 16 * Int.pow t 65)
noncomputable def Rzrc57 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1321320 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1 + MvPolynomial.C (660660 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc57 : P3Z :=
  (MvPolynomial.C (-1321320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 3) + MvPolynomial.C (660660 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1))
def IRzrc57 (s q t : ℤ) : ℤ :=
  ((-1321320 : ℤ) * Int.pow s 16 * Int.pow q 16 * Int.pow t 40 + (660660 : ℤ) * Int.pow s 16 * Int.pow q 16 * Int.pow t 16)
noncomputable def Rzrc58 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (420420 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (2 : Fin 6)) ^ 1 * (MvPolynomial.X (3 : Fin 6)) ^ 5 + MvPolynomial.C (-840840 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2)
noncomputable def PRzrc58 : P3Z :=
  (MvPolynomial.C (420420 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ (3 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ 5 + MvPolynomial.C (-840840 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (3 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (13 * 3))
def IRzrc58 (s q t : ℤ) : ℤ :=
  ((420420 : ℤ) * Int.pow s 3 * Int.pow q 16 * Int.pow t 5 + (-840840 : ℤ) * Int.pow s 29 * Int.pow q 4 * Int.pow t 39)
noncomputable def Rzrc59 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (-1321320 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 4 * (MvPolynomial.X (3 : Fin 6)) ^ 1 * (MvPolynomial.X (4 : Fin 6)) ^ 4 + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 3 * (MvPolynomial.X (1 : Fin 6)) ^ 6 * (MvPolynomial.X (3 : Fin 6)) ^ 3)
noncomputable def PRzrc59 : P3Z :=
  (MvPolynomial.C (-1321320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 4 * (MvPolynomial.X (2 : Fin 3)) ^ (1 + 13 * 4) + MvPolynomial.C (924924 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 3 * (MvPolynomial.X (1 : Fin 3)) ^ 6 * (MvPolynomial.X (2 : Fin 3)) ^ 3)
def IRzrc59 (s q t : ℤ) : ℤ :=
  ((-1321320 : ℤ) * Int.pow s 3 * Int.pow q 4 * Int.pow t 53 + (924924 : ℤ) * Int.pow s 3 * Int.pow q 6 * Int.pow t 3)
noncomputable def Rzrc60 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 2 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (2 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc60 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 2) + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 1) * (MvPolynomial.X (1 : Fin 3)) ^ (13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ 4)
def IRzrc60 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 4 * Int.pow q 39 * Int.pow t 29 + (825825 : ℤ) * Int.pow s 17 * Int.pow q 39 * Int.pow t 4)
noncomputable def Rzrc61 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 2 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 4 * (MvPolynomial.X (1 : Fin 6)) ^ 3 * (MvPolynomial.X (3 : Fin 6)) ^ 4 * (MvPolynomial.X (4 : Fin 6)) ^ 1)
noncomputable def PRzrc61 : P3Z :=
  (MvPolynomial.C (525525 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (4 + 13 * 2) * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ 3 + MvPolynomial.C (825825 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ 4 * (MvPolynomial.X (1 : Fin 3)) ^ 3 * (MvPolynomial.X (2 : Fin 3)) ^ (4 + 13 * 1))
def IRzrc61 (s q t : ℤ) : ℤ :=
  ((525525 : ℤ) * Int.pow s 30 * Int.pow q 3 * Int.pow t 3 + (825825 : ℤ) * Int.pow s 4 * Int.pow q 3 * Int.pow t 17)
noncomputable def Rzrc62 : MvPolynomial (Fin 6) ℤ :=
  (MvPolynomial.C (474320 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 1 * (MvPolynomial.X (5 : Fin 6)) ^ 3 + MvPolynomial.C (474320 : ℤ) * (MvPolynomial.X (0 : Fin 6)) ^ 5 * (MvPolynomial.X (3 : Fin 6)) ^ 3 * (MvPolynomial.X (4 : Fin 6)) ^ 3 * (MvPolynomial.X (5 : Fin 6)) ^ 1)
noncomputable def PRzrc62 : P3Z :=
  (MvPolynomial.C (474320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 3) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 1) + MvPolynomial.C (474320 : ℤ) * (MvPolynomial.X (0 : Fin 3)) ^ (5 + 13 * 1) * (MvPolynomial.X (2 : Fin 3)) ^ (3 + 13 * 3))
def IRzrc62 (s q t : ℤ) : ℤ :=
  ((474320 : ℤ) * Int.pow s 44 * Int.pow t 16 + (474320 : ℤ) * Int.pow s 18 * Int.pow t 42)
noncomputable def Rzrg0 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc0 + Rzrc1) + Rzrc2) + Rzrc3) + Rzrc4) + Rzrc5) + Rzrc6) + Rzrc7)
noncomputable def PRzrg0 : P3Z :=
  (((((((PRzrc0 + PRzrc1) + PRzrc2) + PRzrc3) + PRzrc4) + PRzrc5) + PRzrc6) + PRzrc7)
def IRzrg0 (s q t : ℤ) : ℤ :=
  (((((((IRzrc0 s q t + IRzrc1 s q t) + IRzrc2 s q t) + IRzrc3 s q t) + IRzrc4 s q t) + IRzrc5 s q t) + IRzrc6 s q t) + IRzrc7 s q t)
def MRzrg0 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((525525 * (1 ^ 78)) * (Qmax ^ 13)) * (Tmax ^ 29)) + ((525525 * (Qmax ^ 13)) * (Tmax ^ 107))) + ((((825825 * (1 ^ 91)) * (Qmax ^ 13)) * (Tmax ^ 4)) + (((825825 * (1 ^ 13)) * (Qmax ^ 13)) * (Tmax ^ 82)))) + (((525525 * (Qmax ^ 13)) * (Tmax ^ 35)) + (((825825 * (1 ^ 13)) * (Qmax ^ 13)) * (Tmax ^ 10)))) + (((202125 * (Qmax ^ 39)) * (Tmax ^ 69)) + (((317625 * (1 ^ 13)) * (Qmax ^ 39)) * (Tmax ^ 44)))) + (((202125 * (Qmax ^ 39)) * (Tmax ^ 45)) + (((317625 * (1 ^ 13)) * (Qmax ^ 39)) * (Tmax ^ 20)))) + (((525525 * (Qmax ^ 91)) * (Tmax ^ 29)) + (((825825 * (1 ^ 13)) * (Qmax ^ 91)) * (Tmax ^ 4)))) + ((((525525 * (1 ^ 104)) * (Qmax ^ 1)) * (Tmax ^ 3)) + (((525525 * (1 ^ 26)) * (Qmax ^ 1)) * (Tmax ^ 81)))) + ((((825825 * (1 ^ 78)) * (Qmax ^ 1)) * (Tmax ^ 17)) + ((825825 * (Qmax ^ 1)) * (Tmax ^ 95))))
noncomputable def Rzrg1 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc8 + Rzrc9) + Rzrc10) + Rzrc11) + Rzrc12) + Rzrc13) + Rzrc14) + Rzrc15)
noncomputable def PRzrg1 : P3Z :=
  (((((((PRzrc8 + PRzrc9) + PRzrc10) + PRzrc11) + PRzrc12) + PRzrc13) + PRzrc14) + PRzrc15)
def IRzrg1 (s q t : ℤ) : ℤ :=
  (((((((IRzrc8 s q t + IRzrc9 s q t) + IRzrc10 s q t) + IRzrc11 s q t) + IRzrc12 s q t) + IRzrc13 s q t) + IRzrc14 s q t) + IRzrc15 s q t)
def MRzrg1 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((525525 * (1 ^ 26)) * (Qmax ^ 1)) * (Tmax ^ 9)) + ((825825 * (Qmax ^ 1)) * (Tmax ^ 23))) + ((((202125 * (1 ^ 26)) * (Qmax ^ 27)) * (Tmax ^ 43)) + ((317625 * (Qmax ^ 27)) * (Tmax ^ 57)))) + ((((202125 * (1 ^ 26)) * (Qmax ^ 27)) * (Tmax ^ 19)) + ((317625 * (Qmax ^ 27)) * (Tmax ^ 33)))) + ((((375375 * (1 ^ 13)) * (Qmax ^ 53)) * (Tmax ^ 42)) + (((589875 * (1 ^ 26)) * (Qmax ^ 53)) * (Tmax ^ 17)))) + (((238875 * (Qmax ^ 53)) * (Tmax ^ 31)) + (((375375 * (1 ^ 13)) * (Qmax ^ 53)) * (Tmax ^ 6)))) + ((((525525 * (1 ^ 26)) * (Qmax ^ 79)) * (Tmax ^ 3)) + ((825825 * (Qmax ^ 79)) * (Tmax ^ 17)))) + ((((202125 * (1 ^ 39)) * (Qmax ^ 15)) * (Tmax ^ 30)) + (((317625 * (1 ^ 52)) * (Qmax ^ 15)) * (Tmax ^ 5)))) + ((((202125 * (1 ^ 13)) * (Qmax ^ 15)) * (Tmax ^ 32)) + (((317625 * (1 ^ 26)) * (Qmax ^ 15)) * (Tmax ^ 7))))
noncomputable def Rzrg2 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc16 + Rzrc17) + Rzrc18) + Rzrc19) + Rzrc20) + Rzrc21) + Rzrc22) + Rzrc23)
noncomputable def PRzrg2 : P3Z :=
  (((((((PRzrc16 + PRzrc17) + PRzrc18) + PRzrc19) + PRzrc20) + PRzrc21) + PRzrc22) + PRzrc23)
def IRzrg2 (s q t : ℤ) : ℤ :=
  (((((((IRzrc16 s q t + IRzrc17 s q t) + IRzrc18 s q t) + IRzrc19 s q t) + IRzrc20 s q t) + IRzrc21 s q t) + IRzrc22 s q t) + IRzrc23 s q t)
def MRzrg2 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((375375 * (1 ^ 39)) * (Qmax ^ 41)) * (Tmax ^ 16)) + (((589875 * (1 ^ 13)) * (Qmax ^ 41)) * (Tmax ^ 30))) + ((((238875 * (1 ^ 26)) * (Qmax ^ 41)) * (Tmax ^ 5)) + ((375375 * (Qmax ^ 41)) * (Tmax ^ 19)))) + ((((2312310 * (1 ^ 78)) * (Qmax ^ 3)) * (Tmax ^ 39)) + ((2312310 * (Qmax ^ 3)) * (Tmax ^ 117)))) + ((((202125 * (1 ^ 65)) * (Qmax ^ 3)) * (Tmax ^ 4)) + (((317625 * (1 ^ 39)) * (Qmax ^ 3)) * (Tmax ^ 18)))) + ((((202125 * (1 ^ 39)) * (Qmax ^ 3)) * (Tmax ^ 6)) + ((2312310 * (Qmax ^ 3)) * (Tmax ^ 45)))) + ((((317625 * (1 ^ 13)) * (Qmax ^ 3)) * (Tmax ^ 20)) + ((889350 * (Qmax ^ 29)) * (Tmax ^ 79)))) + ((((375375 * (1 ^ 13)) * (Qmax ^ 29)) * (Tmax ^ 42)) + ((889350 * (Qmax ^ 29)) * (Tmax ^ 55)))) + ((((589875 * (1 ^ 26)) * (Qmax ^ 29)) * (Tmax ^ 17)) + ((238875 * (Qmax ^ 29)) * (Tmax ^ 31))))
noncomputable def Rzrg3 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc24 + Rzrc25) + Rzrc26) + Rzrc27) + Rzrc28) + Rzrc29) + Rzrc30) + Rzrc31)
noncomputable def PRzrg3 : P3Z :=
  (((((((PRzrc24 + PRzrc25) + PRzrc26) + PRzrc27) + PRzrc28) + PRzrc29) + PRzrc30) + PRzrc31)
def IRzrg3 (s q t : ℤ) : ℤ :=
  (((((((IRzrc24 s q t + IRzrc25 s q t) + IRzrc26 s q t) + IRzrc27 s q t) + IRzrc28 s q t) + IRzrc29 s q t) + IRzrc30 s q t) + IRzrc31 s q t)
def MRzrg3 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((375375 * (1 ^ 13)) * (Qmax ^ 29)) * (Tmax ^ 6)) + ((2312310 * (Qmax ^ 81)) * (Tmax ^ 39))) + ((((375375 * (1 ^ 39)) * (Qmax ^ 17)) * (Tmax ^ 16)) + (((589875 * (1 ^ 13)) * (Qmax ^ 17)) * (Tmax ^ 30)))) + ((((238875 * (1 ^ 26)) * (Qmax ^ 17)) * (Tmax ^ 5)) + ((375375 * (Qmax ^ 17)) * (Tmax ^ 19)))) + ((((1651650 * (1 ^ 13)) * (Qmax ^ 43)) * (Tmax ^ 52)) + ((1051050 * (Qmax ^ 43)) * (Tmax ^ 41)))) + ((((889350 * (1 ^ 39)) * (Qmax ^ 5)) * (Tmax ^ 40)) + (((889350 * (1 ^ 13)) * (Qmax ^ 5)) * (Tmax ^ 42)))) + ((((1651650 * (1 ^ 13)) * (Qmax ^ 19)) * (Tmax ^ 52)) + ((1051050 * (Qmax ^ 19)) * (Tmax ^ 41)))) + (((525525 * (Qmax ^ 19)) * (Tmax ^ 29)) + (((825825 * (1 ^ 13)) * (Qmax ^ 19)) * (Tmax ^ 4)))) + ((((525525 * (1 ^ 26)) * (Qmax ^ 7)) * (Tmax ^ 3)) + ((825825 * (Qmax ^ 7)) * (Tmax ^ 17))))
noncomputable def Rzrg4 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc32 + Rzrc33) + Rzrc34) + Rzrc35) + Rzrc36) + Rzrc37) + Rzrc38) + Rzrc39)
noncomputable def PRzrg4 : P3Z :=
  (((((((PRzrc32 + PRzrc33) + PRzrc34) + PRzrc35) + PRzrc36) + PRzrc37) + PRzrc38) + PRzrc39)
def IRzrg4 (s q t : ℤ) : ℤ :=
  (((((((IRzrc32 s q t + IRzrc33 s q t) + IRzrc34 s q t) + IRzrc35 s q t) + IRzrc36 s q t) + IRzrc37 s q t) + IRzrc38 s q t) + IRzrc39 s q t)
def MRzrg4 (Qmax Tmax : ℕ) : ℕ :=
  ((((((((((2312310 * (Qmax ^ 9)) * (Tmax ^ 39)) + (((238875 * (1 ^ 1)) * (Qmax ^ 52)) * (Tmax ^ 55))) + ((((750750 * (1 ^ 14)) * (Qmax ^ 52)) * (Tmax ^ 30)) + (((589875 * (1 ^ 27)) * (Qmax ^ 52)) * (Tmax ^ 5)))) + ((((238875 * (1 ^ 27)) * (Qmax ^ 40)) * (Tmax ^ 29)) + (((375375 * (1 ^ 40)) * (Qmax ^ 40)) * (Tmax ^ 4)))) + ((((375375 * (1 ^ 1)) * (Qmax ^ 40)) * (Tmax ^ 43)) + (((589875 * (1 ^ 14)) * (Qmax ^ 40)) * (Tmax ^ 18)))) + ((((238875 * (1 ^ 27)) * (Qmax ^ 16)) * (Tmax ^ 29)) + (((375375 * (1 ^ 40)) * (Qmax ^ 16)) * (Tmax ^ 4)))) + ((((375375 * (1 ^ 1)) * (Qmax ^ 16)) * (Tmax ^ 43)) + (((589875 * (1 ^ 14)) * (Qmax ^ 16)) * (Tmax ^ 18)))) + ((((1051050 * (1 ^ 1)) * (Qmax ^ 42)) * (Tmax ^ 65)) + (((1651650 * (1 ^ 14)) * (Qmax ^ 42)) * (Tmax ^ 40)))) + ((((238875 * (1 ^ 53)) * (Qmax ^ 4)) * (Tmax ^ 3)) + (((750750 * (1 ^ 27)) * (Qmax ^ 4)) * (Tmax ^ 17))))
noncomputable def Rzrg5 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc40 + Rzrc41) + Rzrc42) + Rzrc43) + Rzrc44) + Rzrc45) + Rzrc46) + Rzrc47)
noncomputable def PRzrg5 : P3Z :=
  (((((((PRzrc40 + PRzrc41) + PRzrc42) + PRzrc43) + PRzrc44) + PRzrc45) + PRzrc46) + PRzrc47)
def IRzrg5 (s q t : ℤ) : ℤ :=
  (((((((IRzrc40 s q t + IRzrc41 s q t) + IRzrc42 s q t) + IRzrc43 s q t) + IRzrc44 s q t) + IRzrc45 s q t) + IRzrc46 s q t) + IRzrc47 s q t)
def MRzrg5 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((589875 * (1 ^ 1)) * (Qmax ^ 4)) * (Tmax ^ 31)) + (((1051050 * (1 ^ 27)) * (Qmax ^ 6)) * (Tmax ^ 39))) + ((((1651650 * (1 ^ 1)) * (Qmax ^ 6)) * (Tmax ^ 53)) + (((202125 * (1 ^ 41)) * (Qmax ^ 13)) * (Tmax ^ 42)))) + ((((202125 * (1 ^ 15)) * (Qmax ^ 13)) * (Tmax ^ 68)) + (((317625 * (1 ^ 54)) * (Qmax ^ 13)) * (Tmax ^ 17)))) + ((((317625 * (1 ^ 28)) * (Qmax ^ 13)) * (Tmax ^ 43)) + (((202125 * (1 ^ 67)) * (Qmax ^ 1)) * (Tmax ^ 16)))) + ((((202125 * (1 ^ 41)) * (Qmax ^ 1)) * (Tmax ^ 42)) + (((317625 * (1 ^ 41)) * (Qmax ^ 1)) * (Tmax ^ 30)))) + ((((317625 * (1 ^ 15)) * (Qmax ^ 1)) * (Tmax ^ 56)) + (((830060 * (1 ^ 41)) * (Qmax ^ 3)) * (Tmax ^ 52)))) + ((((830060 * (1 ^ 15)) * (Qmax ^ 3)) * (Tmax ^ 78)) + ((924924 * (1 ^ 81)) * (Tmax ^ 3)))) + (((924924 * (1 ^ 3)) * (Tmax ^ 81)) + ((924924 * (1 ^ 3)) * (Tmax ^ 9))))
noncomputable def Rzrg6 : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrc48 + Rzrc49) + Rzrc50) + Rzrc51) + Rzrc52) + Rzrc53) + Rzrc54) + Rzrc55)
noncomputable def PRzrg6 : P3Z :=
  (((((((PRzrc48 + PRzrc49) + PRzrc50) + PRzrc51) + PRzrc52) + PRzrc53) + PRzrc54) + PRzrc55)
def IRzrg6 (s q t : ℤ) : ℤ :=
  (((((((IRzrc48 s q t + IRzrc49 s q t) + IRzrc50 s q t) + IRzrc51 s q t) + IRzrc52 s q t) + IRzrc53 s q t) + IRzrc54 s q t) + IRzrc55 s q t)
def MRzrg6 (Qmax Tmax : ℕ) : ℕ :=
  (((((((((((238875 * (1 ^ 3)) * (Qmax ^ 26)) * (Tmax ^ 55)) + (((750750 * (1 ^ 16)) * (Qmax ^ 26)) * (Tmax ^ 30))) + ((((355740 * (1 ^ 3)) * (Qmax ^ 26)) * (Tmax ^ 43)) + (((589875 * (1 ^ 29)) * (Qmax ^ 26)) * (Tmax ^ 5)))) + ((((355740 * (1 ^ 3)) * (Qmax ^ 26)) * (Tmax ^ 19)) + (((924924 * (1 ^ 3)) * (Qmax ^ 78)) * (Tmax ^ 3)))) + ((((477750 * (1 ^ 29)) * (Qmax ^ 14)) * (Tmax ^ 29)) + (((750750 * (1 ^ 42)) * (Qmax ^ 14)) * (Tmax ^ 4)))) + ((((750750 * (1 ^ 3)) * (Qmax ^ 14)) * (Tmax ^ 43)) + (((1179750 * (1 ^ 16)) * (Qmax ^ 14)) * (Tmax ^ 18)))) + ((((660660 * (1 ^ 16)) * (Qmax ^ 40)) * (Tmax ^ 16)) + (((420420 * (1 ^ 3)) * (Qmax ^ 40)) * (Tmax ^ 5)))) + ((((238875 * (1 ^ 55)) * (Qmax ^ 2)) * (Tmax ^ 3)) + (((355740 * (1 ^ 42)) * (Qmax ^ 2)) * (Tmax ^ 4)))) + ((((750750 * (1 ^ 29)) * (Qmax ^ 2)) * (Tmax ^ 17)) + (((589875 * (1 ^ 3)) * (Qmax ^ 2)) * (Tmax ^ 31))))
noncomputable def Rzrg7 : MvPolynomial (Fin 6) ℤ :=
  ((((((Rzrc56 + Rzrc57) + Rzrc58) + Rzrc59) + Rzrc60) + Rzrc61) + Rzrc62)
noncomputable def PRzrg7 : P3Z :=
  ((((((PRzrc56 + PRzrc57) + PRzrc58) + PRzrc59) + PRzrc60) + PRzrc61) + PRzrc62)
def IRzrg7 (s q t : ℤ) : ℤ :=
  ((((((IRzrc56 s q t + IRzrc57 s q t) + IRzrc58 s q t) + IRzrc59 s q t) + IRzrc60 s q t) + IRzrc61 s q t) + IRzrc62 s q t)
def MRzrg7 (Qmax Tmax : ℕ) : ℕ :=
  ((((((((((355740 * (1 ^ 16)) * (Qmax ^ 2)) * (Tmax ^ 6)) + (((840840 * (1 ^ 3)) * (Qmax ^ 16)) * (Tmax ^ 65))) + ((((1321320 * (1 ^ 16)) * (Qmax ^ 16)) * (Tmax ^ 40)) + (((660660 * (1 ^ 16)) * (Qmax ^ 16)) * (Tmax ^ 16)))) + ((((420420 * (1 ^ 3)) * (Qmax ^ 16)) * (Tmax ^ 5)) + (((840840 * (1 ^ 29)) * (Qmax ^ 4)) * (Tmax ^ 39)))) + ((((1321320 * (1 ^ 3)) * (Qmax ^ 4)) * (Tmax ^ 53)) + (((924924 * (1 ^ 3)) * (Qmax ^ 6)) * (Tmax ^ 3)))) + ((((525525 * (1 ^ 4)) * (Qmax ^ 39)) * (Tmax ^ 29)) + (((825825 * (1 ^ 17)) * (Qmax ^ 39)) * (Tmax ^ 4)))) + ((((525525 * (1 ^ 30)) * (Qmax ^ 3)) * (Tmax ^ 3)) + (((825825 * (1 ^ 4)) * (Qmax ^ 3)) * (Tmax ^ 17)))) + (((474320 * (1 ^ 44)) * (Tmax ^ 16)) + ((474320 * (1 ^ 18)) * (Tmax ^ 42))))
noncomputable def Rzr : MvPolynomial (Fin 6) ℤ :=
  (((((((Rzrg0 + Rzrg1) + Rzrg2) + Rzrg3) + Rzrg4) + Rzrg5) + Rzrg6) + Rzrg7)
noncomputable def PRzr : P3Z :=
  (((((((PRzrg0 + PRzrg1) + PRzrg2) + PRzrg3) + PRzrg4) + PRzrg5) + PRzrg6) + PRzrg7)
def IRzr (s q t : ℤ) : ℤ :=
  (((((((IRzrg0 s q t + IRzrg1 s q t) + IRzrg2 s q t) + IRzrg3 s q t) + IRzrg4 s q t) + IRzrg5 s q t) + IRzrg6 s q t) + IRzrg7 s q t)
def MRzr (Qmax Tmax : ℕ) : ℕ :=
  (((((((MRzrg0 Qmax Tmax + MRzrg1 Qmax Tmax) + MRzrg2 Qmax Tmax) + MRzrg3 Qmax Tmax) + MRzrg4 Qmax Tmax) + MRzrg5 Qmax Tmax) + MRzrg6 Qmax Tmax) + MRzrg7 Qmax Tmax)
noncomputable def D6 : MvPolynomial (Fin 6) ℤ :=
  ((Rz - (Fz * Qz)) - Rzr)
noncomputable def PD6 : P3Z :=
  ((PRz - (PFz * PQz)) - PRzr)
def ID6 (s q t : ℤ) : ℤ :=
  ((IRz s q t - (IFz s q t * IQz s q t)) - IRzr s q t)
def MD6 (Qmax Tmax : ℕ) : ℕ :=
  ((MRz Qmax Tmax + (MFz Qmax Tmax * MQz Qmax Tmax)) + MRzr Qmax Tmax)
def D6B : ℕ := 709823880103057991202175583649077686825292204412431349094089049796471755751984922459332601009463262814168103142005890495138388076219246078714015636784259626664802880153553785532285974835217653109137603107988842638172753


