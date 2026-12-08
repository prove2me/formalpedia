-- Prove2me | Definitions.hex_53.hex_37.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_nodeSum
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_nodeSum
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:12.942658+00:00
-- url     : https://prove2.me/theorems/533775a0-d23a-5495-b800-7a21c50cf661
-- title:
--   Weighted node sum
-- statement:
--   The sum over primes of the sum over nodes of the multiplicity times the log norm of the prime.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:250

import Mathlib
import Definitions.hex_98.hex_26.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Node

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
section
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

def nodeSum {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of (𝓞 F))) : ℝ := ∑ᶠ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
  ∑ᶠ q : Node f P.asIdeal, q.1.2 * Real.log (Ideal.absNorm P.asIdeal)


