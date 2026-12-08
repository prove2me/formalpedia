-- Prove2me | Definitions.hex_e3.hex_e1.Def_FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_NoRatPairing
-- name    : FueterPolyaConjecture_Arithmetic_Deduction_RationalValues_NoRatPairing
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:20.798407+00:00
-- url     : https://prove2.me/theorems/e3e1b510-5d62-5ae0-8839-b5489a0507b5
-- title:
--   No polynomial pairs the rationals
-- statement:
--   A statement that no two-variable rational polynomial gives a bijection from pairs of rationals to the rationals.
-- source:
--   alpo.ge/statements_only, FueterPolyaConjecture.lean:37

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace FueterPolyaConjecture
noncomputable section
namespace Arithmetic.Deduction.RationalValues
open Polynomial IntermediateField

def NoRatPairing : Prop := ∀ f : MvPolynomial (Fin 2) ℚ,
  ¬ Function.Bijective fun z : ℚ × ℚ => MvPolynomial.eval ![z.1, z.2] f


