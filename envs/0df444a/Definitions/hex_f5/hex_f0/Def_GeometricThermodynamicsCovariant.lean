-- Prove2me | Definitions.hex_f5.hex_f0.Def_GeometricThermodynamicsCovariant
-- name    : GeometricThermodynamicsCovariant
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-11T23:06:02.197577+00:00
-- url     : https://prove2.me/theorems/f5f05ec1-de4e-55d7-8367-922fc6085ddc
-- title:
--   Covariant completion: action, field equation, conservation, entropy, stability
-- statement:
--   Abstract definitions for the covariant completion: action functional, field equation (first variation), conservation (vanishing divergence of stress-energy), entropy S = -F/T, and phase stability (non-negative second variation).

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib

@[expose] public section

namespace GeneralRelativity

/-- An abstract action functional on a real field. -/
def Action (L : ℝ → ℝ) (φ : ℝ) : ℝ := L φ

/-- A field configuration satisfies the field equation when the first variation
vanishes. -/
def FieldEquation (firstVariation : ℝ) : Prop := firstVariation = 0

/-- Conservation: the divergence of the stress-energy vanishes. -/
def Conservation (divergenceT : ℝ) : Prop := divergenceT = 0

/-- Entropy associated to a free energy `F` at temperature `T`. -/
noncomputable def Entropy (F T : ℝ) : ℝ := -F / T

/-- A phase is stable when the second variation of the action is non-negative. -/
def StablePhase (secondVariation : ℝ) : Prop := secondVariation ≥ 0

end GeneralRelativity


