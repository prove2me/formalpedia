-- Prove2me | Definitions.hex_28.hex_ed.Def_EffectiveMordellSharp_Arithmetic_CurveHeights_Superelliptic
-- name    : EffectiveMordellSharp_Arithmetic_CurveHeights_Superelliptic
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:35.92857+00:00
-- url     : https://prove2.me/theorems/28ed2cb8-8ea8-5b48-8c3e-30900c82e780
-- title:
--   Superelliptic height bound
-- statement:
--   A statement that points $(s,t)$ on $s^N=f(t)$ over a number field have $t$ of bounded height. The bound depends on the degree, $f$ and the field discriminant.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:73

import Mathlib
import Definitions.hex_40.hex_0b.Def_EffectiveMordellSharp_Arithmetic_D_SuperellipticCondition
import Definitions.hex_9a.hex_19.Def_EffectiveMordellSharp_Arithmetic_D_hU

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.CurveHeights
open NumberField Polynomial D

def Superelliptic : Prop := ∀ N m d : ℕ, SuperellipticCondition N m →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ f : F[X], Squarefree f → f.natDegree = m → ∀ s t : F, s ^ N = f.eval t →
      Common.AbcStatement.absoluteLogHeight t ≤ (15 * (m + 1) * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hU f + Real.log |(discr F : ℝ)|) +
        (15 * (m + 1) * d : ℝ) ^ (4 * 10 ^ 15 * d)


