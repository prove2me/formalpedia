-- Prove2me | Definitions.hex_74.hex_9b.Def_EffectiveMordellSharp_Arithmetic_IntegralPoints_Typeu0027
-- name    : EffectiveMordellSharp_Arithmetic_IntegralPoints_Typeu0027
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:01.771211+00:00
-- url     : https://prove2.me/theorems/749b2a46-7738-5b9b-a1a6-e1208176f46b
-- title:
--   Curve type with genus and point count
-- statement:
--   A predicate on a bivariate polynomial over the algebraic numbers and numbers $g$, $n$. It holds when the polynomial is irreducible, the function field has genus $g$, and exactly $n$ places have a pole of $x$ or $y$.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:90

import Mathlib
import Definitions.hex_19.hex_26.Def_Common_Arithmetic_PlaneModel_Genus

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.IntegralPoints
open NumberField MvPolynomial IntermediateField Module IsDedekindDomain

def Type' (G : MvPolynomial (Fin 2) Common.Arithmetic.PlaneModel.AlgebraicNumbers) (g n : ℕ) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra Common.Arithmetic.PlaneModel.AlgebraicNumbers Ω) (x y : Ω),
    Transcendental Common.Arithmetic.PlaneModel.AlgebraicNumbers x ∧ Common.Arithmetic.PlaneModel.AlgebraicNumbers⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ Common.Arithmetic.PlaneModel.Genus Ω g ∧
      {v : Common.Arithmetic.PlaneModel.Place Ω | 1 < v.1 x ∨ 1 < v.1 y}.encard = n


