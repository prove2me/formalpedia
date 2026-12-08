-- Prove2me | Definitions.hex_33.hex_3c.Def_Common_Arithmetic_PlaneModel_AlgebraicNumbers
-- name    : Common_Arithmetic_PlaneModel_AlgebraicNumbers
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:14.411589+00:00
-- url     : https://prove2.me/theorems/333c5371-c022-58eb-9d22-fed55ce00d33
-- title:
--   Algebraic numbers
-- statement:
--   An abbreviation for the algebraic closure of the rationals.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:44 (identical copy shared by EffectiveMordell.lean, EffectiveMordellSharp.lean, MordellPlaneCurves.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace Common
namespace Arithmetic.PlaneModel
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev AlgebraicNumbers := AlgebraicClosure ℚ


