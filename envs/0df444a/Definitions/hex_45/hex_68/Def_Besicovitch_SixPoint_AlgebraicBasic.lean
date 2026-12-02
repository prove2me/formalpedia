-- Prove2me | Definitions.hex_45.hex_68.Def_Besicovitch_SixPoint_AlgebraicBasic
-- name    : Besicovitch_SixPoint_AlgebraicBasic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:55:32.359836+00:00
-- url     : https://prove2.me/theorems/45687cce-3a47-5b3f-8791-1113957bc221
-- title:
--   Algebraic Basic
-- statement:
--   Definitions and structural lemmas for Algebraic Basic, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/AlgebraicBasic.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
def endpointBalanceResidual (c B : ℝ) : ℝ :=
  let D := 4 * c ^ 2 - 2 * c - B
  let b := (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - c ^ 2
  let R := 3 * c * b + c ^ 2 - 1
  (R ^ 2 - A2 - C2) ^ 2 - 4 * A2 * C2
def endpointGramResidual (c B : ℝ) : ℝ :=
  let D := 4 * c ^ 2 - 2 * c - B
  let b := (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
  let x := (5 - B ^ 2) / 4
  let z := (1 + 4 * b ^ 2 - D ^ 2) / 4
  let k := (1 + b ^ 2 - c ^ 2) / 2
  (k - x * z) ^ 2 - (1 - x ^ 2) * (b ^ 2 - z ^ 2)
def IsEndpointPolynomialPair (c B : ℝ) : Prop :=
  let D := 4 * c ^ 2 - 2 * c - B
  let b := (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
  let A2 := (B ^ 2 - 1) / 2
  let C2 := (B ^ 2 + D ^ 2) / 2 - c ^ 2
  let R := 3 * c * b + c ^ 2 - 1
  let x := (5 - B ^ 2) / 4
  let z := (1 + 4 * b ^ 2 - D ^ 2) / 4
  let k := (1 + b ^ 2 - c ^ 2) / 2
  13866128436518096 / 10 ^ 16 < c ∧ c < 13866128436518100 / 10 ^ 16 ∧
    2873744161801659 / 10 ^ 15 < B ∧ B < 2873744161801662 / 10 ^ 15 ∧
    0 < A2 ∧ 0 < C2 ∧ 0 < R ∧ 0 < R ^ 2 - A2 - C2 ∧
    endpointBalanceResidual c B = 0 ∧ endpointGramResidual c B = 0 ∧
    x < 0 ∧ z < 0 ∧ k - x * z < 0
end Besicovitch


