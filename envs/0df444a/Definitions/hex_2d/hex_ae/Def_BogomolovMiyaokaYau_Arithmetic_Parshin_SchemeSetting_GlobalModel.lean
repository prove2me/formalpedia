-- Prove2me | Definitions.hex_2d.hex_ae.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalModel
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_GlobalModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:57:16.979913+00:00
-- url     : https://prove2.me/theorems/2dae39e9-2af2-59cc-b067-a68dacae1de0
-- title:
--   Existence of a global model
-- statement:
--   Asserts there is a curve of genus at least 2 over $\mathbb{Q}$ with a stable model over the integers.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:300

import Mathlib
import Definitions.hex_61.hex_3a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_IsStable
import Definitions.hex_22.hex_8a.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open AlgebraicGeometry NumberField

def GlobalModel : Prop := ∃ (C : SmoothCurve ℚ) (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (𝓞 ℚ))) (i : C.X ⟶ 𝒳),
  2 ≤ C.genus ∧ IsStable C f i


