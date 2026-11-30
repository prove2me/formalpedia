-- Prove2me | Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
-- name    : FD1D_Bellman
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T12:44:35.292926+00:00
-- url     : https://prove2.me/theorems/c6bf2ecb-d77b-4be8-962e-83888965b876
-- title:
--   Bellman
-- statement:
--   Definitions and structural lemmas for Bellman, from Yash Kanoria (ykanoria/FD1d-Lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Tight upper bound for fully dynamic matching on the line development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bellman.lean

import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
set_option autoImplicit true
namespace FD1D
noncomputable section
def d (y : ℝ) : ℝ :=
  (1 + 7 * y ^ 3) / 12
def B (h t y : ℝ) : ℝ :=
  d y * (t - y * h) * (2 * h - t - (3 / 2 : ℝ) * y * h)
def normalizedW (s v : ℝ) : ℝ :=
  s * (1 + v) * v / (s + 2)
def normalizedResidual (s r v : ℝ) : ℝ :=
  let A := 1 + v
  let W := normalizedW s v
  let y := (s + r) / (s + 1)
  let Y := (s + r) / (s + 2 + 2 * v)
  Y * (r * A / 2 + W) +
    d Y *
      (-(r ^ 2 / 4 + W) +
        (2 - Y / 2) * (r * A / 2 + W) +
        ((3 / 2 : ℝ) * Y ^ 2 - 2 * Y) * (A ^ 2 + W)) -
    d y * (r - y) * (2 - r - (3 / 2 : ℝ) * y) -
    (1 / 100 : ℝ) * (A ^ 2 + W - 1)
abbrev R (s r v : ℝ) : ℝ := normalizedResidual s r v
def bellmanPolynomial (s r v : ℝ) : ℝ :=
  let A := 1 + v
  let S := s + 2
  let BB := s + 1
  let C := s + r
  let M := s + 2 + 2 * v
  let W0 := s * A * v
  let dB := BB ^ 3 + 7 * C ^ 3
  let dM := M ^ 3 + 7 * C ^ 3
  let bp :=
    -2 * BB ^ 2 * r ^ 2 + (4 * BB ^ 2 - BB * C) * r +
      3 * C ^ 2 - 4 * BB * C
  let bc :=
    -M ^ 2 * (r ^ 2 * S + 4 * W0) +
      M * (4 * M - C) * (r * A * S + 2 * W0) +
      2 * C * (3 * C - 4 * M) * (A ^ 2 * S + W0)
  600 * BB ^ 5 * M ^ 4 * C * (r * A * S + 2 * W0) +
    25 * BB ^ 5 * dM * bc -
    50 * S * M ^ 5 * dB * bp -
    12 * BB ^ 5 * M ^ 5 * (S * (A ^ 2 - 1) + W0)
abbrev P (s r v : ℝ) : ℝ := bellmanPolynomial s r v
def bellmanDenominator (s v : ℝ) : ℝ :=
  1200 * (s + 1) ^ 5 * (s + 2) * (s + 2 + 2 * v) ^ 5
def chartPlus (u v z : ℝ) : ℝ :=
  (2 * (1 + u)) ^ 5 *
    bellmanPolynomial (2 * v + z) (u / (2 * (1 + u))) v
def chartOne (u v z : ℝ) : ℝ :=
  bellmanPolynomial (2 * u + 2 * v + z) (-u) (u + v)
def chartTwo (u v z : ℝ) : ℝ :=
  bellmanPolynomial (2 * u + 2 * v + z) (-2 * u - v) (u + v)
def chartThree (u v z : ℝ) : ℝ :=
  bellmanPolynomial (u + 2 * v + z) (-u - 2 * v) v
def localBellmanGap (h s r v w : ℝ) : ℝ :=
  let A := 1 + v
  let y := (s + r) / (s + 1)
  let Y := (s + r) / (s + 2 + 2 * v)
  let hL := h * (A + w)
  let hR := h * (A - w)
  let tL := h * (r / 2 + w)
  let tR := h * (r / 2 - w)
  let ZL := Y * hL
  let ZR := Y * hR
  (tL * ZL + tR * ZR) / 2 +
      (B hL tL Y + B hR tR Y) / 2 -
      B h (h * r) y -
    (1 / 100 : ℝ) * ((hL ^ 2 + hR ^ 2) / 2 - h ^ 2)
end
end FD1D


