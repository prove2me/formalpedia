-- Prove2me | Definitions.hex_0b.hex_26.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_RankEq
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_RankEq
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:15.553005+00:00
-- url     : https://prove2.me/theorems/0b264df6-44fd-5c68-a73d-5263c4561b3f
-- title:
--   Rank equalities for global sections
-- statement:
--   Asserts that for a model of a curve of genus at least 2, the rank of global sections of the first power equals the genus, and of higher powers equals $(2m-1)(g-1)$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:271

import Mathlib
import Definitions.hex_9d.hex_83.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_ForCurves
import Definitions.hex_39.hex_91.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalSections
import Definitions.hex_72.hex_bb.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsModel
import Definitions.hex_22.hex_8a.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField IsDedekindDomain SmoothCurve IsLocalRing

def RankEq : Prop := ForCurves fun {_ E} _ _ _ _ _ C C' _ f i => IsModel C' f i → 2 ≤ C.genus →
  finrank (𝓞 E) (GlobalSections C' f i 1) = C.genus ∧ ∀ m ≥ 2, finrank (𝓞 E) (GlobalSections C' f i m) = (2 * m - 1) * (C.genus - 1)


