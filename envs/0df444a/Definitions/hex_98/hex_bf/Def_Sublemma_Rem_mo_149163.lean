-- Prove2me | Definitions.hex_98.hex_bf.Def_Sublemma_Rem_mo_149163
-- name    : Sublemma_Rem_mo_149163
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:38.834538+00:00
-- url     : https://prove2.me/theorems/98bf8998-b86a-5bf8-8028-9f1028ef90ed
-- title:
--   Helpers for mo:149163
-- statement:
--   Lean definitions for Sublemma.MO.mo_149163.
--
--   Source: https://mathoverflow.net/questions/149163
-- source:
--   https://mathoverflow.net/questions/149163

import Mathlib

set_option autoImplicit false

namespace Problem

open scoped Matrix

/-- Spatial modes of the unnormalized spatial covariance. -/
def spatialModes {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) :
    Submodule ℝ (Fin n → ℝ) :=
  Module.End.eigenspace (X * Xᵀ).mulVecLin μ

/-- Temporal modes of the unnormalized temporal covariance. -/
def temporalModes {n T : ℕ} (X : Matrix (Fin n) (Fin T) ℝ) (μ : ℝ) :
    Submodule ℝ (Fin T → ℝ) :=
  Module.End.eigenspace (Xᵀ * X).mulVecLin μ

end Problem


