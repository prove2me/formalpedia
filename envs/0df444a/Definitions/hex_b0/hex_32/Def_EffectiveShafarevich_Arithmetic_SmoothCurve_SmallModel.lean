-- Prove2me | Definitions.hex_b0.hex_32.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_SmallModel
-- name    : EffectiveShafarevich_Arithmetic_SmoothCurve_SmallModel
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:08.113513+00:00
-- url     : https://prove2.me/theorems/b0329810-61f0-55ab-ab95-a85fc51d4899
-- title:
--   Small plane models for smooth curves
-- statement:
--   A predicate saying that every smooth curve of genus at least 2 with good reduction outside $S$ has a plane model of degree $8g-8$ with height bounded by a function $A$ times the conductor size.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:93

import Mathlib
import Definitions.hex_1a.hex_b1.Def_EffectiveShafarevich_Arithmetic_CurveReduction_HasPlaneModel_v2
import Definitions.hex_46.hex_6d.Def_EffectiveShafarevich_Arithmetic_CurveReduction_conductorSize_v2
import Definitions.hex_51.hex_60.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_IsGoodOutside_v2
import Definitions.hex_8b.hex_a4.Def_EffectiveShafarevich_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
namespace Arithmetic.SmoothCurve
open CurveReduction Module NumberField IsDedekindDomain IntermediateField Filter

def SmallModel (A : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (C : SmoothCurve F)
  (S : Finset (HeightOneSpectrum (𝓞 F))), 2 ≤ C.genus → C.IsGoodOutside S →
    HasPlaneModel F C.field (8 * C.genus - 8) (A (C.genus + finrank ℚ F) * conductorSize F S)


