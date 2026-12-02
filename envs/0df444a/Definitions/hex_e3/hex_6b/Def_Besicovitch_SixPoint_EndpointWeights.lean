-- Prove2me | Definitions.hex_e3.hex_6b.Def_Besicovitch_SixPoint_EndpointWeights
-- name    : Besicovitch_SixPoint_EndpointWeights
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T11:20:43.066213+00:00
-- url     : https://prove2.me/theorems/e36bc60a-b74a-5349-b22e-edf995e06870
-- title:
--   Endpoint Weights
-- statement:
--   Definitions and structural lemmas for Endpoint Weights, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/EndpointWeights.lean

module
public import Definitions.hex_eb.hex_ff.Def_Besicovitch_Certificates_EndpointBridge
public import Definitions.hex_3f.hex_18.Def_Besicovitch_Certificates_RadicalInterval
public import Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
def endpointOuterRadius (c B : ℝ) : ℝ :=
  (2 * B - 3 * c ^ 2 + 2 * c - 1) / (c + 1)
def endpointSecondDistance (c B : ℝ) : ℝ :=
  4 * c ^ 2 - 2 * c - B
def endpointFirstAuxiliaryDistance (B : ℝ) : ℝ :=
  Real.sqrt ((B ^ 2 - 1) / 2)
def endpointMixedAuxiliaryDistance (c B : ℝ) : ℝ :=
  Real.sqrt ((B ^ 2 + endpointSecondDistance c B ^ 2) / 2 - c ^ 2)
def endpointUnitAbscissa (B : ℝ) : ℝ :=
  (5 - B ^ 2) / 4
def endpointOuterAbscissa (c B : ℝ) : ℝ :=
  (1 + 4 * endpointOuterRadius c B ^ 2 - endpointSecondDistance c B ^ 2) / 4
def endpointUnitOrdinate (B : ℝ) : ℝ :=
  Real.sqrt (1 - endpointUnitAbscissa B ^ 2)
def endpointOuterOrdinate (c B : ℝ) : ℝ :=
  -Real.sqrt (endpointOuterRadius c B ^ 2 - endpointOuterAbscissa c B ^ 2)
def endpointChordAbscissa (c B : ℝ) : ℝ :=
  (1 + endpointOuterRadius c B ^ 2 - c ^ 2) / 2
def endpointChordOrdinate (c B : ℝ) : ℝ :=
  Real.sqrt (endpointOuterRadius c B ^ 2 - endpointChordAbscissa c B ^ 2)
def endpointAngularRate (c B : ℝ) : ℝ :=
  endpointOuterRadius c B * (1 - endpointChordAbscissa c B) /
    endpointChordOrdinate c B
def endpointOuterAbscissaDerivative (c B : ℝ) : ℝ :=
  endpointOuterRadius c B * endpointUnitAbscissa B -
    endpointAngularRate c B * endpointUnitOrdinate B
def endpointSecondDistanceDerivative (c B : ℝ) : ℝ :=
  (4 * endpointOuterRadius c B - 2 * endpointOuterAbscissaDerivative c B) /
    endpointSecondDistance c B
def endpointMixedDistanceDerivative (c B : ℝ) : ℝ :=
  (2 * endpointOuterRadius c B - endpointOuterAbscissaDerivative c B) /
    endpointMixedAuxiliaryDistance c B
def endpointBaseAngularCoefficient (c B : ℝ) : ℝ :=
  2 * endpointUnitOrdinate B / B +
    2 * endpointOuterOrdinate c B / endpointSecondDistance c B
def endpointLambdaAngularCoefficient (B : ℝ) : ℝ :=
  2 * endpointUnitOrdinate B / B
def endpointMuAngularCoefficient (c B : ℝ) : ℝ :=
  endpointUnitOrdinate B / endpointFirstAuxiliaryDistance B +
    (endpointUnitOrdinate B + endpointOuterOrdinate c B) /
      endpointMixedAuxiliaryDistance c B
def endpointLambdaRadialCoefficient (c : ℝ) : ℝ :=
  -(c + 1) / 2
def endpointMuRadialCoefficient (c B : ℝ) : ℝ :=
  endpointMixedDistanceDerivative c B - 3 * c
def endpointStationarityDeterminant (c B : ℝ) : ℝ :=
  endpointLambdaAngularCoefficient B * endpointMuRadialCoefficient c B -
    endpointMuAngularCoefficient c B * endpointLambdaRadialCoefficient c
def endpointCramerLambda (c B : ℝ) : ℝ :=
  (-endpointBaseAngularCoefficient c B * endpointMuRadialCoefficient c B +
      endpointMuAngularCoefficient c B * endpointSecondDistanceDerivative c B) /
    endpointStationarityDeterminant c B
def endpointCramerMu (c B : ℝ) : ℝ :=
  (-endpointLambdaAngularCoefficient B * endpointSecondDistanceDerivative c B +
      endpointBaseAngularCoefficient c B * endpointLambdaRadialCoefficient c) /
    endpointStationarityDeterminant c B
def endpointLambda : ℝ :=
  endpointCramerLambda cStar certifiedEndpointPair.2
def endpointMu : ℝ :=
  endpointCramerMu cStar certifiedEndpointPair.2
def endpointInput : Fin 2 → ℝ
  | 0 => cStar
  | 1 => certifiedEndpointPair.2
def endpointInputBox : Fin 2 → RationalInterval
  | 0 => ⟨13866128436518096 / 10 ^ 16, 13866128436518100 / 10 ^ 16, by norm_num⟩
  | 1 => ⟨2873744161801659 / 10 ^ 15, 2873744161801662 / 10 ^ 15, by norm_num⟩
section
set_option maxRecDepth 10000
set_option maxHeartbeats 500000
end
end Besicovitch


