-- Prove2me | Definitions.hex_1e.hex_d3.Def_WeilConjectures_CurveTrace_PerfectHomSinglePostcomp
-- name    : WeilConjectures_CurveTrace_PerfectHomSinglePostcomp
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T15:41:19.28453+00:00
-- url     : https://prove2.me/theorems/1ed3a1ee-aa65-5d24-abb1-e1aec470904d
-- title:
--   Strict postcomposition on Hom complexes from the additive coyoneda functor
-- statement:
--   In an abelian category $\mathcal C$, let $A$ be an object, placed in degree $0$, and $a:K\to L$ a morphism of $\mathbb Z$-indexed cochain complexes. Postcomposition with $a$ is a morphism of Hom complexes $\mathrm{Hom}^\bullet(A,K)\to\mathrm{Hom}^\bullet(A,L)$. It is defined by transporting the map $\mathrm{Hom}(A,K^n)\to\mathrm{Hom}(A,L^n)$ of the additive coyoneda functor of $A$, applied termwise, through the identification of the Hom complex out of $A$ with the complex $\mathrm{Hom}(A,K^\bullet)$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6a.hex_c1.Def_WeilConjectures_CurveTrace_PerfectCompactSupportFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Strict postcomposition on Hom complexes from the additive coyoneda functor -/

noncomputable section
open CategoryTheory CochainComplex HomComplex Opposite

namespace WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe v u
variable {C : Type u} [Category.{v} C] [Abelian C]
  (A : C) {K L : CochainComplex C ℤ} (a : K ⟶ L)

/-- Postcomposition with a cochain map `a : K ⟶ L` on Hom complexes out of `A` placed in degree `0`, transported through `homSingleIso` from the additive coyoneda functor of `A`. -/
def homSinglePostcomp :
    HomComplex ((singleFunctor C 0).obj A) K ⟶ HomComplex ((singleFunctor C 0).obj A) L :=
  (CompactSupportModel.homSingleIso A K).hom ≫
    ((preadditiveCoyoneda.obj (op A)).mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫
    (CompactSupportModel.homSingleIso A L).inv

end WeilConjectures.CurveTrace


