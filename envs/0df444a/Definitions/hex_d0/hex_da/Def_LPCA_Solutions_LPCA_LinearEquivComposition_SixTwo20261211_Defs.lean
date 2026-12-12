-- Prove2me | Definitions.hex_d0.hex_da.Def_LPCA_Solutions_LPCA_LinearEquivComposition_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_LinearEquivComposition_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:47:51.482428+00:00
-- url     : https://prove2.me/theorems/d0da1dc8-9e5c-521b-b022-b0a3f7ff7bd9
-- title:
--   Linear Equiv Composition — Theorem 6.2 development
-- statement:
--   Selected constructions and results for linear equiv composition, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Typed three-stage assembly, keeping all intermediate module structures
--   abstract when applying its forward-map equation.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_LinearEquivComposition.lean, selected declarations in lines 11–19; source SHA-256 53947c1d3e3de92111c3f012ad1e83e91d7afadc18db94227e61cd994989880b; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false

namespace LPCA

universe u

variable (R : Type u) [Ring R]

/-- Typed three-stage assembly, keeping all intermediate module structures
abstract when applying its forward-map equation. -/
noncomputable def moduleTripleEquiv (A B C D : ModuleCat.{u} R)
    (e0 : A ≃ₗ[R] B) (e1 : B ≃ₗ[R] C) (e2 : C ≃ₗ[R] D) : A ≃ₗ[R] D :=
  e0.trans (e1.trans e2)

theorem moduleTripleEquiv_apply (A B C D : ModuleCat.{u} R)
    (e0 : A ≃ₗ[R] B) (e1 : B ≃ₗ[R] C) (e2 : C ≃ₗ[R] D) (x : A) :
    moduleTripleEquiv R A B C D e0 e1 e2 x = e2 (e1 (e0 x)) := rfl

end LPCA


