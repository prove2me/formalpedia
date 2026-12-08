-- Prove2me | Definitions.hex_c8.hex_02.Def_EffectiveMordell_Arithmetic_SmoothCurve_PlaneGenus
-- name    : EffectiveMordell_Arithmetic_SmoothCurve_PlaneGenus
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:55:58.338483+00:00
-- url     : https://prove2.me/theorems/c802c6af-d453-5340-9485-8aca343b4c00
-- title:
--   Plane model genus equivalence
-- statement:
--   States that a plane curve polynomial has large genus exactly when it is irreducible and defines a function field of a smooth curve of genus at least 2.
-- source:
--   alpo.ge/statements_only, EffectiveMordell.lean:101

import Mathlib
import Definitions.hex_19.hex_70.Def_Common_Arithmetic_PlaneModel_HasLargeHeight
import Definitions.hex_53.hex_ed.Def_EffectiveMordell_Arithmetic_SmoothCurve_genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveMordell
namespace Arithmetic.SmoothCurve
open MvPolynomial IntermediateField

def PlaneGenus : Prop := ∀ G : MvPolynomial (Fin 2) Common.Arithmetic.PlaneModel.AlgebraicNumbers, Common.Arithmetic.PlaneModel.HasLargeHeight G ↔ Irreducible G ∧
  ∃ (C : SmoothCurve Common.Arithmetic.PlaneModel.AlgebraicNumbers) (x y : C.field), Transcendental Common.Arithmetic.PlaneModel.AlgebraicNumbers x ∧ Common.Arithmetic.PlaneModel.AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ C.genus


