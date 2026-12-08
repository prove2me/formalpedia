-- Prove2me | Definitions.hex_dd.hex_6a.Def_SharpMordellConjecture_AckermannBounds
-- name    : SharpMordellConjecture_AckermannBounds
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:07:31.497866+00:00
-- url     : https://prove2.me/theorems/dd6afcd8-b395-5c56-9612-20ecc9fccc87
-- title:
--   Ackermann bounds
-- statement:
--   A conjunction of several height bounds whose constants are given by Ackermann function values.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:766

import Mathlib
import Definitions.hex_8e.hex_21.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_CanonicalAckermannBounds
import Definitions.hex_7a.hex_d3.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DiscMordell
import Definitions.hex_98.hex_5d.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_DivisorAckermannBounds
import Definitions.hex_7e.hex_77.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_HeightAckermannBounds
import Definitions.hex_ae.hex_d5.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordellWith

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def AckermannBounds : Prop :=
  (Arithmetic.SmoothCurve.SharpMordellWith fun s => ack 19 (s + 5)) ∧
  (Arithmetic.SmoothCurve.DiscMordell fun s => ack 19 (s + 5)) ∧
  Arithmetic.SmoothCurve.HeightAckermannBounds ∧ Arithmetic.SmoothCurve.CanonicalAckermannBounds ∧ Arithmetic.SmoothCurve.DivisorAckermannBounds


