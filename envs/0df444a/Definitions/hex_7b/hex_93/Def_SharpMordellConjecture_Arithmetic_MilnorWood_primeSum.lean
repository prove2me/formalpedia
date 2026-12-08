-- Prove2me | Definitions.hex_7b.hex_93.Def_SharpMordellConjecture_Arithmetic_MilnorWood_primeSum
-- name    : SharpMordellConjecture_Arithmetic_MilnorWood_primeSum
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:16.136478+00:00
-- url     : https://prove2.me/theorems/7b93031b-2658-51fa-a5a9-fd9e93a751bf
-- title:
--   Sum of log norms of a set of places
-- statement:
--   The finite sum over a set of finite places of a number field of the log of the norm of each place's prime ideal.
-- source:
--   alpo.ge/statements_only, SharpMordellConjecture.lean:25

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SharpMordellConjecture
noncomputable section
open NumberField Height Module Polynomial
namespace Arithmetic.MilnorWood
section
variable {F : Type} [Field F] [NumberField F]

def primeSum (S : Set (FinitePlace F)) : ℝ := ∑ᶠ w ∈ S, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)


