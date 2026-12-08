-- Prove2me | Definitions.hex_04.hex_de.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HeightAt
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HeightAt
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:36.576489+00:00
-- url     : https://prove2.me/theorems/04deb48d-d852-5497-8723-05b18d0953b2
-- title:
--   Height bound on a pointed family
-- statement:
--   A predicate bounding the difference of logarithmic heights of two tuples of function values, per degree, over split pairs, by a bound with constants $1+\epsilon$ and $B$.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:567

import Mathlib
import Definitions.hex_23.hex_85.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_ForSplits
import Definitions.hex_0e.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsImage
import Definitions.hex_9a.hex_bd.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_log
import Definitions.hex_3d.hex_78.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_bound

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height
namespace PointedFamily
variable (Φ : PointedFamily)

def HeightAt {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField) (r : Fin ν' → Φ.X.functionField) (k g n d : ℕ) (ε B : ℝ) :
    Prop := ForSplits g n d fun {F E} _ _ _ _ _ {P} σ S => ∀ (t : Spec (.of E) ⟶ Φ.T) (i : σ.C.X ⟶ Φ.X) a b,
    IsPullback i σ.C.hom Φ.π t → i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ → IsImage (σ.x.1 ≫ i) s a → IsImage (σ.x.1 ≫ i) r b →
      logHeight a - logHeight b ≤ k * finrank F E * bound S (1 + ε) (1 + ε) B


