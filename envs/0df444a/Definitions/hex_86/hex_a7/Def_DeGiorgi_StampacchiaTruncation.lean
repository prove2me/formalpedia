-- Prove2me | Definitions.hex_86.hex_a7.Def_DeGiorgi_StampacchiaTruncation
-- name    : DeGiorgi_StampacchiaTruncation
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:55:48.723166+00:00
-- url     : https://prove2.me/theorems/86a7ed6f-96cc-5f5b-84bc-aa944deca1e0
-- title:
--   Stampacchia Truncation
-- statement:
--   Definitions and structural lemmas for Stampacchia Truncation, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/StampacchiaTruncation.lean

import Definitions.hex_ff.hex_2f.Def_DeGiorgi_Common
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function intervalIntegral
open scoped ENNReal NNReal
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
end DeGiorgi


