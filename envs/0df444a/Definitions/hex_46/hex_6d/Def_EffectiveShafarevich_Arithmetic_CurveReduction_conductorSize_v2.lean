-- Prove2me | Definitions.hex_46.hex_6d.Def_EffectiveShafarevich_Arithmetic_CurveReduction_conductorSize_v2
-- name    : EffectiveShafarevich_Arithmetic_CurveReduction_conductorSize_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:19.930479+00:00
-- url     : https://prove2.me/theorems/466d53c2-164f-5cff-98b5-c6c17f8849d0
-- title:
--   Conductor size
-- statement:
--   A real number measuring a number field and a finite set of primes: one plus the normalized log norms of the primes plus the log discriminant.
-- source:
--   alpo.ge/statements_only, EffectiveShafarevich.lean:29

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace EffectiveShafarevich
noncomputable section
namespace Arithmetic.CurveReduction
open NumberField IsDedekindDomain IntermediateField Module

def conductorSize (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F))) : ℝ :=
  1 + (∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal)) / finrank ℚ F + Real.log |(discr F : ℝ)|


