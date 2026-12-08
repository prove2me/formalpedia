-- Prove2me | Definitions.hex_18.hex_ac.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HasHeight
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_HasHeight
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:58:22.971428+00:00
-- url     : https://prove2.me/theorems/18ac5c1f-6569-51c0-b9f1-8e08e97a5fb1
-- title:
--   Pointed family has a given height
-- statement:
--   A predicate that a real number is the normalized difference of logarithmic heights of the function values in some field extension, over a split of the pair.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:604

import Mathlib
import Definitions.hex_0e.hex_66.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsImage
import Definitions.hex_1e.hex_f4.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_Split
import Definitions.hex_9a.hex_bd.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PointedFamily_log

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def PointedFamily.HasHeight (Φ : PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : Pair F) (w : ℝ) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra F E) (σ : P.Split E n) (t : Spec (.of E) ⟶ Φ.T)
    (i : σ.C.X ⟶ Φ.X) (a : Fin ν → E) (b : Fin ν' → E), IsPullback i σ.C.hom Φ.π t ∧
      i ⁻¹' Set.range Φ.z = σ.p ⁻¹' P.Δ ∧ IsImage (σ.x.1 ≫ i) s a ∧ IsImage (σ.x.1 ≫ i) r b ∧
        w = (logHeight a - logHeight b) / (k * finrank ℚ E)


