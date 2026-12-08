-- Prove2me | Definitions.hex_23.hex_67.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_NodalFamily
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_NodalFamily
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:17.009483+00:00
-- url     : https://prove2.me/theorems/23677e84-d9f8-5048-812b-a486a6c63461
-- title:
--   Family of nodal curves
-- statement:
--   A structure of a proper integral scheme over a base with a nonzero relative differential form and a local choice of nodal charts, together with a proper map to the rationals.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:502

import Mathlib
import Definitions.hex_a5.hex_e6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsNodalChart
import Definitions.hex_33.hex_6c.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsUnitAt

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain

structure NodalFamily : Type 1 where
  X : Scheme.{0}
  T : Scheme.{0}
  π : X ⟶ T
  b : T ⟶ Spec (.of ℚ)
  [integral : IsIntegral X]
  [proper : IsProper π]
  [properBase : IsProper b]
  [connected : GeometricallyConnected π]
  θ : Ω[X.functionField⁄Base π]
  ne : θ ≠ 0
  c : X → X.functionField
  chart : ∀ y, ∃ U e, y ∈ U ∧ IsNodalChart π U (e • θ) ∧ ∀ z ∈ U, IsUnitAt z (e / c z)
attribute [instance] _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.integral _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.proper _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.properBase _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.connected


