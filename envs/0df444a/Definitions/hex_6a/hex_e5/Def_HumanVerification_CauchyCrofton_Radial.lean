-- Prove2me | Definitions.hex_6a.hex_e5.Def_HumanVerification_CauchyCrofton_Radial
-- name    : HumanVerification_CauchyCrofton_Radial
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:23:07.27018+00:00
-- url     : https://prove2.me/theorems/6ae57640-866c-5d86-9079-1eefdda2b7d2
-- title:
--   Radial
-- statement:
--   Definitions and structural lemmas for Radial, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/HumanVerification/CauchyCrofton/Radial.lean

import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
set_option autoImplicit true
open Set MeasureTheory NRR.Geometry
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
def cross (x y : Point2) : ℝ := x 0 * y 1 - x 1 * y 0
def rot (x : Point2) : Point2 := !₂[-x 1, x 0]
def radSet (K : Body) (θ : ℝ) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ t • circleVec θ ∈ (K : Set Point2)}
def rad (K : Body) (θ : ℝ) : ℝ := sSup (radSet K θ)
def radPt (K : Body) (θ : ℝ) : Point2 := rad K θ • circleVec θ
variable {K : Body}
end HumanVerification.CauchyCrofton


