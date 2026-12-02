-- Prove2me | Definitions.hex_91.hex_dd.Def_DeGiorgi_DeGiorgiIteration_PreIteration
-- name    : DeGiorgi_DeGiorgiIteration_PreIteration
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T18:14:28.768205+00:00
-- url     : https://prove2.me/theorems/91ddd6e3-9c77-592d-89ad-459fab9b01be
-- title:
--   Pre Iteration
-- statement:
--   Definitions and structural lemmas for Pre Iteration, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/DeGiorgiIteration/PreIteration.lean

import Definitions.hex_4f.hex_c3.Def_DeGiorgi_DeGiorgiIteration_Energy
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal
namespace DeGiorgi
section PreiterationPDE
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
end PreiterationPDE
end DeGiorgi


