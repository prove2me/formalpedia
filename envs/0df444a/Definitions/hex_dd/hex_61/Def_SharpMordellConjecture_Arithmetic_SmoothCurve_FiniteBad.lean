-- Prove2me | Definitions.hex_dd.hex_61.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_FiniteBad
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_FiniteBad
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:46.554161+00:00
-- url     : https://prove2.me/theorems/dd612991-925a-5141-9df6-37998f6524af
-- title:
--   Finitely many bad primes
-- statement:
--   The statement that every pointed curve pair over a number field has only finitely many bad primes.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:622

import Mathlib
import Definitions.hex_f1.hex_47.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_Pair_bad

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def FiniteBad : Prop := ∀ (F : Type) [Field F] [NumberField F] (P : Pair F), P.bad.Finite


