-- Prove2me | Definitions.hex_c2.hex_12.Def_GRH_UniformTransportRetuning
-- name    : GRH_UniformTransportRetuning
-- status  : Definition
-- author  : @scuba8684
-- created : 2026-11-27T19:18:20.414196+00:00
-- url     : https://prove2.me/theorems/c21260dc-211b-40fc-9827-b8ea5b08756a
-- title:
--   An explicit retuning of the LW56e2 transport geometry
-- statement:
--   Geometry for the Dirichlet zero-free boundary trial at 0.8749570697994, including the row exponents and each of the 17 side conditions. The Gram parameter, cushion and buffer are those of the previous verified record.
-- source:
--   LW56e2, Quasi-Riemann boundary refinement in Lean, pinned commit b83dbbd914c5751acf9bc3389cde58970437278f, based on the OpenAI family-003 argument. https://github.com/LW56e2/quasi-riemann-improved/tree/b83dbbd914c5751acf9bc3389cde58970437278f/lean/Transport . The p value is new. The parameter and side-condition formulas are from TunedCandidate.lean and TunedCertificate.lean.

import Definitions.hex_03.hex_77.Def_Transport_Certificate
import Definitions.hex_06.hex_f6.Def_Transport_TunedEndpoint
import Definitions.hex_c1.hex_8d.Def_Transport_TunedCandidate

-- Parameter formulas follow LW56e2/quasi-riemann-improved, commit
-- b83dbbd914c5751acf9bc3389cde58970437278f, Transport/TunedCandidate.lean
-- and Transport/TunedCertificate.lean (Apache-2.0).
namespace GRH.TransportRetuning

open RH.Transport
noncomputable section

def p : ℝ := 214651003 / 1250000000000
abbrev b := TunedCandidate.b
abbrev cushion := TunedCandidate.cushion
abbrev buffer := TunedCandidate.zeta

def ell : ℝ := Geometry.ell p
def lx : ℝ := TunedCandidate.lxAt ell b
def ly : ℝ := TunedCandidate.lyAt ell b
def h : ℝ := TunedCandidate.hAt ell b
def boundary : ℝ := TunedCandidate.boundaryAt ell

abbrev rowSlope := Certificate.rowSlope

def highExponent (d δ x : ℝ) : ℝ :=
  (1 + δ) / 2 - boundary + h * (17 / 50 - 1 / 6) -
    ((1 + δ) / 2) * ly - ell / 2 + δ * x * ell + d * rowSlope δ x

def intermediateExponent (δ x : ℝ) : ℝ :=
  let a := (1 + δ) / 2
  let R := 76 / 75 - 2 * δ / 3
  a - boundary + h * (17 / 50 - 1 / 6) - a * ly - ell / 2 + δ * x * ell +
    (1 / 2) * (R + δ / 2 - 17 / 50)

def sideMargin (term : TunedCandidate.SideCondition) : ℝ :=
  match term with
  | .gramScale => b
  | .lowSubset => 1 / 5 - ell
  | .minimumWidth => 1 - 3 * ell
  | .minimumLx => lx - ell
  | .minimumLy => ly - ell
  | .gram => ly - ell - 11 * b / 6
  | .floor => 7 / 1200 - (32 / 25) * p - (b - 1 / 8) / 6
  | .intermediate => -intermediateExponent (3 / 4) (1 / 2)
  | .small => ly / 2 - h * (17 / 50 - 1 / 6) - 1 / 50
  | .selectedSupply => ell / (h + buffer) - 7 / 37
  | .strongSupply => 5 * ell - h - buffer
  | .bufferedUpperScale => 1 - h - buffer
  | .principalW => ly / 20
  | .principalZ => h / 600
  | .goodTail => LocalBounds.goodTailDecay p - 4 / 5
  | .principalMixed => 4 * boundary - 301 / 100
  | .smallFirstRegion => boundary - 1 / 2

end
end GRH.TransportRetuning


