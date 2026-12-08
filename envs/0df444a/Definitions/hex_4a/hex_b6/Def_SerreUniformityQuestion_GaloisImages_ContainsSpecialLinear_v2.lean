-- Prove2me | Definitions.hex_4a.hex_b6.Def_SerreUniformityQuestion_GaloisImages_ContainsSpecialLinear_v2
-- name    : SerreUniformityQuestion_GaloisImages_ContainsSpecialLinear_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:34.846431+00:00
-- url     : https://prove2.me/theorems/4ab67fcc-2640-556d-9f53-7ede238fc7a6
-- title:
--   Image contains the special linear group
-- statement:
--   A predicate that the $p$-torsion of the curve is identified with $(\mathbb{Z}/p)^2$ so that Galois acts through every element of $SL_2(\mathbb{Z}/p)$.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:29

import Mathlib
import Definitions.hex_4e.hex_cd.Def_SerreUniformityQuestion_GaloisImages_arithmeticAction_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion
section
open NumberField IsDedekindDomain Module WeierstrassCurve Height Matrix Real
open scoped Classical MatrixGroups
namespace GaloisImages
variable {F : Type} [Field F]

def ContainsSpecialLinear (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : SL(2, ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)


