-- Prove2me | Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
-- name    : Lean_Code_UnitIntervalRealization
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:14:12.690342+00:00
-- url     : https://prove2.me/theorems/d4a20b89-02d2-5920-b0d6-8fc07fcbcc94
-- title:
--   Unit Interval Realization
-- statement:
--   Definitions and structural lemmas for Unit Interval Realization, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/UnitIntervalRealization.lean

import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Mathlib.Probability.Kernel.Representation
set_option autoImplicit true
noncomputable section
open MeasureTheory
open scoped BigOperators ComplexConjugate ENNReal unitInterval
namespace GrothendieckBessel
def unitIntervalRealizedCoordinate
    {J : Type*} [Countable J]
    (g : I → ClosedComplexUnitDiskProduct J) (j : J) : ℝ → ℂ :=
  Function.extend ((↑) : I → ℝ)
    (fun x : I => ((g x j : ClosedComplexUnitDisk) : ℂ))
    (fun _ : ℝ => 0)
end GrothendieckBessel


