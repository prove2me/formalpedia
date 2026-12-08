-- Prove2me | Definitions.hex_3b.hex_5b.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsThick
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsThick
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:47:40.9903+00:00
-- url     : https://prove2.me/theorems/3b5b0c61-1972-5612-9b0f-333eff1c52a1
-- title:
--   Thick node of multiplicity m
-- statement:
--   Holds at a point when some element $\pi$ of the prime $P$ outside $P^2$ makes the point a node with parameter $\pi^m$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:222

import Mathlib
import Definitions.hex_f8.hex_46.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsNode

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
section
variable {A : Type} [CommRing A] {𝒳 : Scheme.{0}} (f : 𝒳 ⟶ Spec (.of A)) (P : Ideal A)

def IsThick (y : 𝒳) (m : ℕ) : Prop := ∃ π ∈ P, π ∉ P ^ 2 ∧ IsNode f y (π ^ m)


