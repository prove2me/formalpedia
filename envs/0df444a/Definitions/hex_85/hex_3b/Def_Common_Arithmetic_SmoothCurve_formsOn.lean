-- Prove2me | Definitions.hex_85.hex_3b.Def_Common_Arithmetic_SmoothCurve_formsOn
-- name    : Common_Arithmetic_SmoothCurve_formsOn
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:40.474689+00:00
-- url     : https://prove2.me/theorems/853b3bb3-bf06-5c68-9a3a-ac1558fd2567
-- title:
--   Span of differentials of a set
-- statement:
--   The $k$-span of elements $c\,du$ in the Kahler differentials of $K$ over $k$ with $c, u$ in a given set.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:15 (identical copy shared by BogomolovMiyaokaYau.lean, EffectiveMordell.lean, EffectiveShafarevich.lean, SharpMordellConjecture.lean, UniformMordellCount.lean, UniformMordellCountSharp.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
noncomputable section
namespace Arithmetic
open CategoryTheory AlgebraicGeometry Module

def SmoothCurve.formsOn (k : Type) {K : Type} [Field k] [Field K] [Algebra k K] (A : Set K) : Submodule k Ω[K⁄k] :=
  Submodule.span k {s | ∃ c ∈ A, ∃ u ∈ A, s = c • KaehlerDifferential.D k K u}


