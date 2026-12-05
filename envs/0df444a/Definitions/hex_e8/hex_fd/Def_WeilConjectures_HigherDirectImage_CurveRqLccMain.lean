-- Prove2me | Definitions.hex_e8.hex_fd.Def_WeilConjectures_HigherDirectImage_CurveRqLccMain
-- name    : WeilConjectures_HigherDirectImage_CurveRqLccMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:29:17.937837+00:00
-- url     : https://prove2.me/theorems/e8fd8d92-c0e6-5503-89ff-2868de8fbcd1
-- title:
--   Geometrically integral morphisms are geometrically connected
-- statement:
--   The file registers the instance: the structure morphism of a geometrically integral elementary fibration is geometrically connected.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_17.hex_c1.Def_WeilConjectures_HigherDirectImage_CurveGeomSec
import Definitions.hex_fc.hex_25.Def_WeilConjectures_HigherDirectImage_CurveLccDevissage
import Definitions.hex_34.hex_29.Def_WeilConjectures_HigherDirectImage_CurveR2Data

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometrically integral morphisms are geometrically connected -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Curve

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim WeilConjectures.P1Proper.ElemFib

variable {A : Type} [CommRing A] (D : ElemFibData A)
  [SmoothOfRelativeDimension 1 D.f] [GeometricallyIntegral D.f]
  (K : Type) [Field K] [PerfectField K] [Algebra K A] [Algebra.FiniteType K A]

omit [SmoothOfRelativeDimension 1 D.f] in

/-- A geometrically integral elementary fibration is geometrically connected. Registered as an instance. -/
instance geometricallyConnected_f : GeometricallyConnected D.f :=
  ⟨fun _ _ y _ fst snd h ↦
    have := GeometricallyIrreducible.geometrically_irreducibleSpace (f := D.f) y fst snd h
    inferInstance⟩

end WeilConjectures.HigherDirectImage.Curve


