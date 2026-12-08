-- Prove2me | Definitions.hex_a5.hex_e6.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsNodalChart
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_IsNodalChart
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:15.273619+00:00
-- url     : https://prove2.me/theorems/a5e687c9-0f64-5a47-bfb8-0f853ff8b9b0
-- title:
--   Nodal chart
-- statement:
--   A predicate that an open set with a differential form admits a derivation that is dualising and nodal and that represents the form on the function field.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:495

import Mathlib
import Definitions.hex_56.hex_bc.Def_Common_Arithmetic_SmoothCurve_IsDualising
import Definitions.hex_19.hex_82.Def_Common_Arithmetic_SmoothCurve_IsNodal
import Definitions.hex_fe.hex_0b.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_instAlgebraBaseCarrierFunctionField

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField MvPolynomial KaehlerDifferential Height IsDedekindDomain
section
variable {X T : Scheme.{0}} [IsIntegral X]

def IsNodalChart (π : X ⟶ T) (U : X.Opens) (θ : Ω[X.functionField⁄Base π]) : Prop := ∃ (V : T.Opens)
  (h : U ≤ π ⁻¹ᵁ V) (g : genericPoint X ∈ U), IsAffineOpen U ∧ IsAffineOpen V ∧ letI := (π.appLE V U h).hom.toAlgebra
    ∃ δ : Derivation Γ(T, V) Γ(X, U) Γ(X, U), Common.Arithmetic.SmoothCurve.IsDualising δ ∧ Common.Arithmetic.SmoothCurve.IsNodal δ ∧ ∀ a, D (Base π) X.functionField
      (X.presheaf.germ U _ g a) = (X.presheaf.germ U _ g (δ a) : X.functionField) • θ


