-- Prove2me | Definitions.hex_a5.hex_d6.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_nu
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_nu
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:52:04.638156+00:00
-- url     : https://prove2.me/theorems/a5d64709-14a2-547a-b906-99f5a819832a
-- title:
--   Number of nodes over a local ring
-- statement:
--   The infimum, over models over the local ring, of the number of nodes in the special fibre.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:242

import Mathlib
import Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
import Definitions.hex_70.hex_16.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Local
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

def nu : ℕ∞ := ⨅ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l))) (i : C.X ⟶ 𝒳) (_ : IsModel C f i),
  ENat.card (Node f (IsLocalRing.maximalIdeal _))


