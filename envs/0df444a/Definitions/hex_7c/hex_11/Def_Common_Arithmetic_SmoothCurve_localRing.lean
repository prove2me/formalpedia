-- Prove2me | Definitions.hex_7c.hex_11.Def_Common_Arithmetic_SmoothCurve_localRing
-- name    : Common_Arithmetic_SmoothCurve_localRing
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:45.676285+00:00
-- url     : https://prove2.me/theorems/7c1185a0-c794-5cc3-83ba-c46490298739
-- title:
--   Local ring inside a function field
-- statement:
--   The subring of the function field given by the image of the stalk at a point of an integral scheme.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:22 (identical copy shared by BogomolovMiyaokaYau.lean, EffectiveMordell.lean, EffectiveShafarevich.lean, SharpMordellConjecture.lean, UniformMordellCount.lean, UniformMordellCountSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.localRing {X : Scheme.{0}} [IsIntegral X] (x : X) : Subring X.functionField :=
  (algebraMap (X.presheaf.stalk x) X.functionField).range


