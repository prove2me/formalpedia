-- Prove2me | Definitions.hex_7e.hex_b3.Def_EffectiveMordellSharp_Arithmetic_D_Smooth
-- name    : EffectiveMordellSharp_Arithmetic_D_Smooth
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:37:13.651478+00:00
-- url     : https://prove2.me/theorems/7eb3dda8-be60-5175-bc3b-7e0ffd5ddf7c
-- title:
--   Smooth plane curve
-- statement:
--   A predicate on a ternary polynomial: it is homogeneous of degree $N$ and its partial derivatives have no common zero in projective space over the algebraic closure.
-- source:
--   alpo.ge/statements_only, EffectiveMordellSharp.lean:22

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace EffectiveMordellSharp
namespace Arithmetic.D
open NumberField Polynomial
variable {F : Type} [Field F]

def Smooth (N : ℕ) (G : MvPolynomial (Fin 3) F) : Prop :=
  G.IsHomogeneous N ∧ ∀ P : Fin 3 → AlgebraicClosure F, P ≠ 0 →
    ∃ i, MvPolynomial.eval P (MvPolynomial.pderiv i (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) G)) ≠ 0


