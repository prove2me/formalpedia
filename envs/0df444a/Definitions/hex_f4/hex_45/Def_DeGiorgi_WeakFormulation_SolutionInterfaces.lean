-- Prove2me | Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
-- name    : DeGiorgi_WeakFormulation_SolutionInterfaces
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-01T15:50:37.902167+00:00
-- url     : https://prove2.me/theorems/f445d3fd-3625-562c-854e-6b9b245ebc3e
-- title:
--   Solution Interfaces
-- statement:
--   Definitions and structural lemmas for Solution Interfaces, from Scott Armstrong and Julia Kempe (scottnarmstrong/DeGiorgi; see pinned Apache-2.0 LICENSE and README.md)'s pinned De Giorgi-Nash-Moser Hölder Regularity and Harnack Inequality for Elliptic PDEs development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SolutionInterfaces.lean

import Definitions.hex_18.hex_7b.Def_DeGiorgi_WeakFormulation_BilinearForm
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
namespace DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
structure WeakProblem where
  Ω : Set E
  hΩ : IsOpen Ω
  hΩ_bdd : Bornology.IsBounded Ω
  coeff : EllipticCoeff d Ω
  rhs : (E → ℝ) → ℝ
def IsWeakSolution (P : WeakProblem (d := d)) (u : E → ℝ) : Prop :=
  MemH01 u P.Ω ∧
  ∀ (hwu : MemW1pWitness 2 u P.Ω) (v : E → ℝ), MemH01 v P.Ω →
    ∀ (hwv : MemW1pWitness 2 v P.Ω),
      bilinFormOfCoeff P.coeff hwu hwv = P.rhs v
def IsSubsolution {Ω : Set E} (A : EllipticCoeff d Ω) (u : E → ℝ) : Prop :=
  MemW1p 2 u Ω ∧
  ∀ (hu : MemW1pWitness 2 u Ω)
    (φ : E → ℝ), MemH01 φ Ω →
    ∀ (hφ : MemW1pWitness 2 φ Ω),
      (∀ x, 0 ≤ φ x) → bilinFormOfCoeff A hu hφ ≤ 0
def IsSupersolution {Ω : Set E} (A : EllipticCoeff d Ω) (u : E → ℝ) : Prop :=
  MemW1p 2 u Ω ∧
  ∀ (hu : MemW1pWitness 2 u Ω)
    (φ : E → ℝ), MemH01 φ Ω →
    ∀ (hφ : MemW1pWitness 2 φ Ω),
      (∀ x, 0 ≤ φ x) → 0 ≤ bilinFormOfCoeff A hu hφ
def IsSolution {Ω : Set E} (A : EllipticCoeff d Ω) (u : E → ℝ) : Prop :=
  IsSubsolution A u ∧ IsSupersolution A u
def IsHomogeneousWeakSolution {Ω : Set E}
    (A : EllipticCoeff d Ω) (u : E → ℝ) : Prop :=
  MemW1p 2 u Ω ∧
  ∀ (hu : MemW1pWitness 2 u Ω)
    (φ : E → ℝ), MemH01 φ Ω →
    ∀ (hφ : MemW1pWitness 2 φ Ω),
      bilinFormOfCoeff A hu hφ = 0
end DeGiorgi


