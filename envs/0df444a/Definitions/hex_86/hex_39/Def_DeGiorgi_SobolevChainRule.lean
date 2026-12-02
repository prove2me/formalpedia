-- Prove2me | Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
-- name    : DeGiorgi_SobolevChainRule
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:53:03.071892+00:00
-- url     : https://prove2.me/theorems/86399325-4b75-5a39-a448-45f94fb73e9e
-- title:
--   Sobolev Chain Rule
-- statement:
--   Definitions and structural lemmas for Sobolev Chain Rule, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/SobolevChainRule.lean

import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function
open scoped ENNReal NNReal Manifold
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
noncomputable def MemW1p.toWitness
    {p : ℝ≥0∞} {f : E → ℝ} {Ω : Set E} (hu : MemW1p (d := d) p f Ω) :
    MemW1pWitness p f Ω where
  memLp := hu.1
  weakGrad := fun x => (WithLp.toLp 2 fun j => (hu.2 j).choose x : E)
  weakGrad_component_memLp := fun j => by
    show MemLp (fun x => (WithLp.toLp 2 fun j' => (hu.2 j').choose x : E) j) p _
    simpa using (hu.2 j).choose_spec.1
  isWeakGrad := fun j => by
    show HasWeakPartialDeriv (d := d) j
      (fun x => (WithLp.toLp 2 fun j' => (hu.2 j').choose x : E) j) f Ω
    simpa using (hu.2 j).choose_spec.2
end DeGiorgi


