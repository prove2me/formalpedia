-- Prove2me | Definitions.hex_67.hex_b6.Def_PlanksLean_Annulus
-- name    : PlanksLean_Annulus
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:01:29.395626+00:00
-- url     : https://prove2.me/theorems/67b6512d-b9be-5a6d-afdd-f7eb6c380ca7
-- title:
--   Annulus
-- statement:
--   Definitions and structural lemmas for Annulus, from Arseniy Akopyan (egor-bakaev/planks-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Area stability of planar plank covers and Bezdek's annulus theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/egor-bakaev/planks-lean/blob/b2fab1d9af2fe6ca3ef93a167fea9ba6a83b671a/RequestProject/Annulus.lean

module
public import Mathlib
set_option autoImplicit true
@[expose] public section
@[expose] public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
namespace Annulus
abbrev Plane := EuclideanSpace ℝ (Fin 2)
structure Plank where
  n : Plane
  norm_n : ‖n‖ = 1
  a : ℝ
  b : ℝ
  a_le_b : a ≤ b
namespace Plank
def carrier (P : Plank) : Set Plane := {x | P.a ≤ inner ℝ x P.n ∧ inner ℝ x P.n ≤ P.b}
def width (P : Plank) : ℝ := P.b - P.a
end Plank
def unitDisk : Set Plane := closedBall 0 1
def hole (F : Finset Plank) : Set Plane := unitDisk \ ⋃ P ∈ F, P.carrier
open Classical in
/-- The counting function `M_𝒫(x) = #{P ∈ 𝒫 : x ∈ P}`. -/
def count (F : Finset Plank) (x : Plane) : ℕ := (F.filter (fun P => x ∈ P.carrier)).card
def excess (F : Finset Plank) : ℝ≥0∞ := ∫⁻ x in unitDisk, ((count F x : ℝ≥0∞) - 1)
def relDensity (x : Plane) : ℝ≥0∞ := ENNReal.ofReal (1 / (2 * π * √(1 - ‖x‖ ^ 2)))
def relWidthMeasure : Measure Plane := volume.withDensity relDensity
def OverlapTheoremWith (c : ℝ) : Prop :=
  ∃ rOv > 0, ∀ (F : Finset Plank) (r : ℝ), 0 < r → r < rOv → hole F ⊆ closedBall 0 r →
    ENNReal.ofReal (c / r) * volume (hole F) ≤ excess F
def cOv : ℝ := (1e-4 * 1e-14 * (1 / 12) ^ 2) / 41600
end Annulus
end


