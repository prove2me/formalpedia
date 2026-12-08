-- Prove2me | Definitions.hex_c8.hex_c5.Def_Common_Arithmetic_SmoothCurve_constants
-- name    : Common_Arithmetic_SmoothCurve_constants
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:45.592138+00:00
-- url     : https://prove2.me/theorems/c8c5862c-9661-593c-af1a-8395eb287479
-- title:
--   Constants of an integral scheme over a ring
-- statement:
--   The ring map from $R$ into the function field of an integral scheme, induced by a morphism to $\mathrm{Spec}\,R$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:18 (identical copy shared by BogomolovMiyaokaYau.lean, EffectiveMordell.lean, EffectiveShafarevich.lean, SharpMordellConjecture.lean, UniformMordellCount.lean, UniformMordellCountSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.constants {R : Type} [CommRing R] {X : Scheme.{0}} [IsIntegral X] (t : X ⟶ Spec (.of R)) :
    R →+* X.functionField :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ t.appTop ≫ X.presheaf.germ ⊤ (genericPoint X) trivial).hom


