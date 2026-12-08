-- Prove2me | Definitions.hex_70.hex_16.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Local
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_Local
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:46.637496+00:00
-- url     : https://prove2.me/theorems/7016b515-ff50-5068-b88a-0b40f0fab0cb
-- title:
--   Local ring at a prime of a number field
-- statement:
--   The valuation ring of the valuation attached to a prime of a number field.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:240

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
section
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

abbrev Local : Type := (l.valuation F).valuationSubring


