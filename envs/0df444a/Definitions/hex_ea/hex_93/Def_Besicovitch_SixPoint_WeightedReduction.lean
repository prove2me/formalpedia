-- Prove2me | Definitions.hex_ea.hex_93.Def_Besicovitch_SixPoint_WeightedReduction
-- name    : Besicovitch_SixPoint_WeightedReduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:53:21.084937+00:00
-- url     : https://prove2.me/theorems/ea93d601-7dd4-5ed9-b50d-b5014cad7aa2
-- title:
--   Weighted Reduction
-- statement:
--   Definitions and structural lemmas for Weighted Reduction, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/WeightedReduction.lean

module
public import Definitions.hex_b0.hex_75.Def_Besicovitch_SixPoint_EndpointGeometry
public import Mathlib.Topology.Order.IntermediateValue
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open Set
namespace Besicovitch
def weightedFirstPenalty (c lambda mu : ℝ) : ℝ :=
  (c - 1) * (lambda / 2 + mu)
def weightedSecondPenalty (c lambda mu : ℝ) : ℝ :=
  (c + 1) * lambda / 2 + 3 * c * mu
def weightedConstantTerm (c lambda mu : ℝ) : ℝ :=
  2 * c * (2 * c - 1) + lambda * (3 * c ^ 2 - 3 * c + 2) / 2 +
    mu * (c ^ 2 - c)
def weightedPairScore {E : Type*} [NormedAddCommGroup E]
    (e : E) (c lambda mu : ℝ) (p₁ p₂ w₁ w₂ : E) : ℝ :=
  (1 + lambda) * ‖e - p₁ - w₁‖ + ‖e - p₂ - w₂‖ +
    mu / 2 * (‖e - p₁‖ + ‖e - w₁‖ + ‖e - p₁ - w₂‖ + ‖e - w₁ - p₂‖) -
    weightedFirstPenalty c lambda mu / 2 * (‖p₁‖ + ‖w₁‖) -
    weightedSecondPenalty c lambda mu / 2 * (‖p₂‖ + ‖w₂‖) -
    weightedConstantTerm c lambda mu
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
end Besicovitch


