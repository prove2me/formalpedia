-- Prove2me | Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
-- name    : DeGiorgi_WeakFormulation_ExistenceTheory
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T16:03:12.514152+00:00
-- url     : https://prove2.me/theorems/03a70efd-8a2c-5086-8142-f80bb64802f8
-- title:
--   Existence Theory
-- statement:
--   Definitions and structural lemmas for Existence Theory, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/ExistenceTheory.lean

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
def IsDirichletWeakSolutionOfDivergenceData
    {Ω : Set E}
    (A : EllipticCoeff d Ω)
    (u₀ : E → ℝ)
    (F : E → E)
    (u : E → ℝ) : Prop :=
  MemW1p 2 u Ω ∧
  MemW01p 2 (fun x => u x - u₀ x) Ω ∧
  ∀ (hu : MemW1pWitness 2 u Ω) (v : E → ℝ), MemH01 v Ω →
    ∀ (hv : MemW1pWitness 2 v Ω),
      bilinFormOfCoeff A hu hv = divergenceRHSOfField F hv
end DeGiorgi


