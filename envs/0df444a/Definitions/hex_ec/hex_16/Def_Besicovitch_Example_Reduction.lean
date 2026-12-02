-- Prove2me | Definitions.hex_ec.hex_16.Def_Besicovitch_Example_Reduction
-- name    : Besicovitch_Example_Reduction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:01:09.822937+00:00
-- url     : https://prove2.me/theorems/ec16c619-6dc5-52d6-877a-f0b35b21bf17
-- title:
--   Reduction
-- statement:
--   Definitions and structural lemmas for Reduction, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Example/Reduction.lean

module
public import Definitions.hex_7d.hex_66.Def_Besicovitch_Example_Hull
public import Definitions.hex_f2.hex_f9.Def_Besicovitch_Example_Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.MeasureTheory.Function.Jacobian
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Besicovitch.Example
end Besicovitch.Example


