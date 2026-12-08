-- Prove2me | Definitions.hex_b4.hex_53.Def_EffectiveMordellSharp_Arithmetic_CurveHeights_SmoothPlane
-- name    : EffectiveMordellSharp_Arithmetic_CurveHeights_SmoothPlane
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:43:55.867172+00:00
-- url     : https://prove2.me/theorems/b4534a36-a5e5-5794-94c1-c1df22b82ed6
-- title:
--   Smooth plane curve height bound
-- statement:
--   A statement that points on a smooth plane curve of degree $N\ge 4$ over a number field have bounded height ratios. The bound depends on the degree, the curve and the discriminant.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:79

import Mathlib
import Definitions.hex_28.hex_ed.Def_EffectiveMordellSharp_Arithmetic_CurveHeights_Superelliptic
import Definitions.hex_7e.hex_b3.Def_EffectiveMordellSharp_Arithmetic_D_Smooth
import Definitions.hex_83.hex_07.Def_EffectiveMordellSharp_Arithmetic_D_hP

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.CurveHeights
open NumberField Polynomial D

def SmoothPlane : Prop := ∀ N d : ℕ, 4 ≤ N →
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
    ∀ G : MvPolynomial (Fin 3) F, Smooth N G → ∀ P : Fin 3 → F, MvPolynomial.eval P G = 0 → ∀ i j, P i ≠ 0 →
      Common.AbcStatement.absoluteLogHeight (P j / P i) ≤ (15 * N * d : ℝ) ^ (2 * 10 ^ 8 * d) * (1 + hP G + Real.log |(discr F : ℝ)|) +
        (15 * N * d : ℝ) ^ (4 * 10 ^ 15 * d)


