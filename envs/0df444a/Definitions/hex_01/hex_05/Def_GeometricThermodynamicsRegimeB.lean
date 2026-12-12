-- Prove2me | Definitions.hex_01.hex_05.Def_GeometricThermodynamicsRegimeB
-- name    : GeometricThermodynamicsRegimeB
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-11T22:54:03.085228+00:00
-- url     : https://prove2.me/theorems/0105559c-7c66-5049-8fd8-4dc9926016ba
-- title:
--   Regime B: spatial collapse, 4D degeneracy, compression phases
-- statement:
--   Spatial-volume collapse (J = 0), 4D metric degeneracy (det g = 0), diagonal 4D metrics, and compression phases (stationary and convex in compression).

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib
import Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics

@[expose] public section

namespace GeneralRelativity

/-- Spatial-volume collapse: the compression parameter vanishes. -/
def spatialVolumeCollapse (J : ℝ) : Prop := J = 0

/-- A 4D metric is degenerate when its determinant vanishes. -/
def fourDimensionalDegenerate (g : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  g.det = 0

/-- A diagonal 4D metric diag(d0,d1,d2,d3). -/
def diagMatrix4 (d0 d1 d2 d3 : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![d0, d1, d2, d3]

/-- A compression-stationary and compression-convex state is a stable phase in
the compression direction. -/
def isCompressionPhase (K gamma q J J0 : ℝ) : Prop :=
  (K * (J - J0) + gamma * q ^ 2 = 0) ∧ K ≥ 0

/-- The Hessian determinant formula. -/
lemma hessian_det_formula (a b c K gamma q J J0 : ℝ) :
    (hessian a b c K gamma q J J0).det =
      K * (2 * a + 12 * b * q ^ 2 + 30 * c * q ^ 4 + 2 * gamma * (J - J0))
        - (2 * gamma * q) ^ 2 := by
  simp [hessian, Matrix.det_fin_two]
  ring

end GeneralRelativity


