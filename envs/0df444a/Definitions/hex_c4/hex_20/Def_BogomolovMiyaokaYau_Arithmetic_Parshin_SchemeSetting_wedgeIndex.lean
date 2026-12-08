-- Prove2me | Definitions.hex_c4.hex_20.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_wedgeIndex
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_wedgeIndex
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:50.06672+00:00
-- url     : https://prove2.me/theorems/c420d477-596a-583a-9f7a-747f93f31d84
-- title:
--   Index of a wedge in an exterior power
-- statement:
--   The cardinality of the quotient of the top exterior power by the span of the wedge of a family of vectors.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:182

import Mathlib
import Definitions.hex_bc.hex_8d.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct

def wedgeIndex (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M] {n : ℕ} (ξ : Fin n → M) : ℕ :=
  Nat.card (⋀[R]^n M ⧸ Submodule.span R {exteriorPower.ιMulti R n ξ})


