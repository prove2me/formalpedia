-- Prove2me | Definitions.hex_8e.hex_2c.Def_Sublemma_Rem_mo_117659
-- name    : Sublemma_Rem_mo_117659
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:34.054258+00:00
-- url     : https://prove2.me/theorems/8e2c648b-4afd-51d1-b049-81e313a5ba0c
-- title:
--   Helpers for mo:117659
-- statement:
--   Lean definitions for A conjecture on Möbius transformations.
--
--   Source: https://mathoverflow.net/questions/117659
-- source:
--   https://mathoverflow.net/questions/117659

import Mathlib

set_option autoImplicit false

namespace Problem

/-- The unit sphere Sⁿ in ℝⁿ⁺¹. -/
abbrev Sph (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- `C` is a round sphere in Sⁿ cut out by an affine subspace of dimension `d`
(d = 2 gives circles, d = n gives (n-1)-spheres). -/
def IsRoundSphere (n d : ℕ) (C : Set (EuclideanSpace ℝ (Fin (n + 1)))) : Prop :=
  ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))),
    Module.finrank ℝ P.direction = d ∧ C = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Sph n ∧
      C.Nontrivial

/-- Generators of the Möbius group of Sⁿ: restrictions of linear isometries of ℝⁿ⁺¹ and of
inversions in spheres orthogonal to Sⁿ. -/
def MobiusGen (n : ℕ) : Set (Function.End (Sph n)) :=
  {g | (∃ A : EuclideanSpace ℝ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (n + 1)),
          ∀ x : Sph n, ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) = A x) ∨
       (∃ c : EuclideanSpace ℝ (Fin (n + 1)), 1 < ‖c‖ ∧
          ∀ x : Sph n, ((g x : Sph n) : EuclideanSpace ℝ (Fin (n + 1))) =
            c + ((‖c‖ ^ 2 - 1) / ‖(x : EuclideanSpace ℝ (Fin (n + 1))) - c‖ ^ 2) •
              ((x : EuclideanSpace ℝ (Fin (n + 1))) - c))}

/-- `f` is a Möbius transformation of Sⁿ. -/
def IsMobius (n : ℕ) (f : Sph n → Sph n) : Prop :=
  (f : Function.End (Sph n)) ∈ Submonoid.closure (MobiusGen n)

end Problem


