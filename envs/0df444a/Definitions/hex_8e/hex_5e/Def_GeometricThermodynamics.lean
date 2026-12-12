-- Prove2me | Definitions.hex_8e.hex_5e.Def_GeometricThermodynamics
-- name    : GeometricThermodynamics
-- status  : Definition
-- author  : @BishopWolf
-- created : 2026-12-11T22:47:27.891619+00:00
-- url     : https://prove2.me/theorems/8e5e8549-e6d7-5c02-befd-c8e40cef90a8
-- title:
--   Geometric thermodynamics: Landau free energy, Hessian, spinodal, phases
-- statement:
--   The Landau free energy F(q,J) = a q^2 + b q^4 + c q^6 + (K/2)(J-J0)^2 + gamma q^2 (J-J0), with spinodal where the Hessian determinant vanishes and phases where the shape-derivative is zero and the shape-curvature non-negative.

/-
Copyright (c) 2026 Alex Vergara Gil. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Vergara Gil
-/

import Mathlib

@[expose] public section

namespace GeneralRelativity

/-- The two independent control parameters. -/
structure ControlParameters where
  thetaG : ℝ
  epsilon : ℝ

/-- A geometric state: control parameters with shape `q` and compression `J`. -/
structure GeometricState where
  params : ControlParameters
  q : ℝ
  J : ℝ
  J0 : ℝ

/-- The Landau free-energy functional (constant omitted). -/
noncomputable def landauFreeEnergy (a b c K gamma : ℝ) (q J J0 : ℝ) : ℝ :=
  a * q ^ 2 + b * q ^ 4 + c * q ^ 6
    + (K / 2) * (J - J0) ^ 2 + gamma * q ^ 2 * (J - J0)

/-- Partial derivative w.r.t. shape `q`. -/
def dF_dq (a b c K gamma : ℝ) (q J J0 : ℝ) : ℝ :=
  2 * a * q + 4 * b * q ^ 3 + 6 * c * q ^ 5 + 2 * gamma * q * (J - J0)

/-- Partial derivative w.r.t. compression `J`. -/
def dF_dJ (a b c K gamma : ℝ) (q J J0 : ℝ) : ℝ :=
  K * (J - J0) + gamma * q ^ 2

/-- Shape-stationary. -/
def stationary_q (a b c K gamma : ℝ) (q J J0 : ℝ) : Prop :=
  dF_dq a b c K gamma q J J0 = 0

/-- Compression-stationary. -/
def stationary_J (a b c K gamma : ℝ) (q J J0 : ℝ) : Prop :=
  dF_dJ a b c K gamma q J J0 = 0

/-- Hessian of the free energy w.r.t. `(q, J)`. -/
noncomputable def hessian (a b c K gamma : ℝ) (q J J0 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![ 2 * a + 12 * b * q ^ 2 + 30 * c * q ^ 4 + 2 * gamma * (J - J0),
      2 * gamma * q ;
      2 * gamma * q,
      K ]

/-- Spinodal: Hessian determinant vanishes. -/
def spinodal (a b c K gamma q J J0 : ℝ) : Prop :=
  (hessian a b c K gamma q J J0).det = 0

/-- A phase: shape-stationary and locally convex in `q`. -/
def isPhase (a b c K gamma J J0 q : ℝ) : Prop :=
  stationary_q a b c K gamma q J J0 ∧
  (2 * a + 12 * b * q ^ 2 + 30 * c * q ^ 4 + 2 * gamma * (J - J0) ≥ 0)

/-- Global-label geometric temperature. -/
noncomputable def geometricTemperatureGlobal (M c Estar : ℝ) : ℝ := M * c ^ 2 / Estar

/-- Local-field geometric temperature. -/
noncomputable def geometricTemperatureLocal (rho c Estar : ℝ) : ℝ := rho * c ^ 2 / Estar

end GeneralRelativity


