-- Prove2me | Definitions.hex_f0.hex_8b.Def_LPCA_Solutions_LPCA_ModuleMapEvaluation_SixTwo20261211_Defs
-- name    : LPCA_Solutions_LPCA_ModuleMapEvaluation_SixTwo20261211_Defs
-- status  : Definition
-- author  : @kaiyue
-- created : 2026-12-12T21:47:52.349438+00:00
-- url     : https://prove2.me/theorems/f08b36ad-5876-516e-8a95-f3381ebf5924
-- title:
--   Module Map Evaluation — Theorem 6.2 development
-- statement:
--   Selected constructions and results for module map evaluation, part of the development underlying the coordinate-prime structure theorem (Theorem 6.2). The formal declarations retain their exact objects, hypotheses and structure maps.
--
--   Evaluating a commuting triangle of module maps at an element.
-- source:
--   https://arxiv.org/abs/2609.02858v1, Theorem 2.5 and Theorem 6.2, with their formalization dependencies. Certified Lean source: Solutions/LPCA_ModuleMapEvaluation.lean, selected declarations in lines 11–20; source SHA-256 db2ed874398121bcf275f90e147c0e423c5bafeaba3c461fc621c5a152ec709c; exact-source certificate Sapelo2 job 50985839.

import Mathlib.Algebra.Category.ModuleCat.Basic

set_option autoImplicit false

namespace LPCA

open CategoryTheory

universe u

/-- Evaluate a proved triangle while all coefficient objects and their
coercions are abstract. Concrete cohomology maps need not unfold. -/
theorem moduleTriangle_apply (R : Type u) [Ring R] (A B C : ModuleCat.{u} R)
    (f : A ⟶ C) (g : A ⟶ B) (h : B ⟶ C) (hs : f = g ≫ h) (x : A) :
    f x = h (g x) :=
  congrArg (fun p => p x) hs

theorem moduleLinearMap_eq_apply (R : Type u) [Ring R] (A B : ModuleCat.{u} R)
    (f g : A →ₗ[R] B) (h : f = g) (x : A) : f x = g x :=
  congrArg (fun p => p x) h

end LPCA


