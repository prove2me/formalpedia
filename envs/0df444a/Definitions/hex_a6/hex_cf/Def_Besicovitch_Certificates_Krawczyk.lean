-- Prove2me | Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
-- name    : Besicovitch_Certificates_Krawczyk
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T08:52:56.76824+00:00
-- url     : https://prove2.me/theorems/a6cf4d86-d724-5858-84c1-3687739cd1b7
-- title:
--   Krawczyk
-- statement:
--   Definitions and structural lemmas for Krawczyk, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/Krawczyk.lean

module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
set_option autoImplicit false
@[expose] public section
@[expose] public section
open Function NNReal Set
namespace Besicovitch
section FixedPoint
variable {E : Type*} [MetricSpace E] {K : ℝ≥0} {T : E → E} {box : Set E}
end FixedPoint
section PreconditionedZero
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : ℝ≥0} {F T : E → E} {R : E →ₗ[ℝ] E} {box : Set E}
end PreconditionedZero
end Besicovitch


