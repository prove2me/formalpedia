-- Prove2me | Definitions.hex_96.hex_7e.Def_SharpMordellConjecture_AuxiliaryInequalities
-- name    : SharpMordellConjecture_AuxiliaryInequalities
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:08:15.915486+00:00
-- url     : https://prove2.me/theorems/967e07f2-ee63-5e1d-a074-ccd176870d54
-- title:
--   Auxiliary inequalities
-- statement:
--   A conjunction of the Weil heights bounded by discriminant heights, the genus 0 fibre height, and the sharp Mordell inequality.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:771

import Mathlib
import Definitions.hex_9a.hex_09.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PsiFibre
import Definitions.hex_2f.hex_8b.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_SharpMordell
import Definitions.hex_9e.hex_09.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_WeilOfDiscs

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture

def AuxiliaryInequalities : Prop :=
  Arithmetic.SmoothCurve.WeilOfDiscs ∧ Arithmetic.SmoothCurve.PsiFibre ∧ Arithmetic.SmoothCurve.SharpMordell


