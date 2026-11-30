-- Prove2me | Definitions.hex_66.hex_7b.Def_FD1D_V5_QuantileSquared
-- name    : FD1D_V5_QuantileSquared
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T11:06:03.728859+00:00
-- url     : https://prove2.me/theorems/667b605f-9443-55ad-b8bc-281abf0e231c
-- title:
--   Quantile Squared
-- statement:
--   Definitions and structural lemmas for Quantile Squared, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/QuantileSquared.lean

import Definitions.hex_64.hex_39.Def_FD1D_V5_Transport
set_option autoImplicit true
namespace FD1D
noncomputable section
open Set MeasureTheory intervalIntegral
namespace DyadicMass
def quantileEnergyAt {L : ℕ}
    (A P C : ℝ) (q : DyadicMass L) : ℝ :=
  ∫ u in C..C + q.total,
    (A + P * q.quantile (u - C) - u) ^ 2
def spatialEnergyAt :
    {L : ℕ} → ℝ → ℝ → ℝ → DyadicMass L → ℝ
  | 0, A, P, C, .leaf s =>
      ∫ z in A..A + P,
        (C + s * ((z - A) / P) - z) ^ 2
  | _ + 1, A, P, C, .branch l r =>
      spatialEnergyAt A (P / 2) C l +
        spatialEnergyAt (A + P / 2) (P / 2) (C + l.total) r
end DyadicMass
end
end FD1D


