-- Prove2me | Definitions.hex_9a.hex_09.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_PsiFibre
-- name    : SharpMordellConjecture_Arithmetic_SmoothCurve_PsiFibre
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T12:03:50.112042+00:00
-- url     : https://prove2.me/theorems/9a09724d-fbb0-5a44-a23c-7e80fe8aa83f
-- title:
--   Fibre height exists in genus 0
-- statement:
--   The statement that a height function of the form $\psi$ exists for genus 0 and parameter 4.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:628

import Mathlib
import Definitions.hex_de.hex_50.Def_SharpMordellConjecture_Arithmetic_SmoothCurve_IsPsiHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
namespace Arithmetic.SmoothCurve
open CategoryTheory AlgebraicGeometry Module NumberField Height IsDedekindDomain

def PsiFibre : Prop := ∃ h, IsPsiHeight 0 4 h


