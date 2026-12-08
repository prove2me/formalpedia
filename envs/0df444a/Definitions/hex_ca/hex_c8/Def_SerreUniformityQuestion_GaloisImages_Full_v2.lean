-- Prove2me | Definitions.hex_ca.hex_c8.Def_SerreUniformityQuestion_GaloisImages_Full_v2
-- name    : SerreUniformityQuestion_GaloisImages_Full_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:32.241359+00:00
-- url     : https://prove2.me/theorems/cac81d5f-1e95-555e-9b2b-d29aab00cabf
-- title:
--   Full mod p Galois image
-- statement:
--   A predicate that the $p$-torsion of the curve is identified with $(\mathbb{Z}/p)^2$ so that Galois realizes every element of $GL_2(\mathbb{Z}/p)$.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:33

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

def Full (W : WeierstrassCurve F) (p : ℕ) : Prop :=
  ∃ e : (Fin 2 → ZMod p) →+ Points W, Function.Injective e ∧ (∀ T, p • T = 0 → T ∈ e.range) ∧
    ∀ g : GL (Fin 2) (ZMod p), ∃ σ, ∀ v, arithmeticAction W σ (e v) = e (g.1 *ᵥ v)


