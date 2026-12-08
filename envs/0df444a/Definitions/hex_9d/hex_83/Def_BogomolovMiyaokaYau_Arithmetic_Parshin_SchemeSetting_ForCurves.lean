-- Prove2me | Definitions.hex_9d.hex_83.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForCurves
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForCurves
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:31.840933+00:00
-- url     : https://prove2.me/theorems/9d83a57d-bad4-5f3a-a91b-c41844f9ffe2
-- title:
--   Properties for pairs of curves
-- statement:
--   Quantifies a property over number fields $F \subseteq E$, curves over each related by base change, and models over the ring of integers of $E$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:265

import Mathlib
import Definitions.hex_01.hex_d0.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_IsBaseChange

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

def ForCurves (P : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (_ : SmoothCurve F)
    (C' : SmoothCurve E) {𝒳 : Scheme.{0}} (_ : 𝒳 ⟶ Spec (.of (𝓞 E))) (_ : C'.X ⟶ 𝒳), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (C : SmoothCurve F)
    (C' : SmoothCurve E) (p : C'.X ⟶ C.X) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 E))) (i : C'.X ⟶ 𝒳),
    IsBaseChange p → P C C' f i


