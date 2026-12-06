-- Prove2me | Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
-- name    : WeilConjectures_TraceFormula_CorollaryUnivBase
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-05T15:41:15.684883+00:00
-- url     : https://prove2.me/theorems/70a622a7-b9ea-5726-9a4f-3dc0e1f00166
-- title:
--   Transport of complexes of modules along universe lifts
-- statement:
--   For a ring $R$ in the lowest universe and modules or complexes whose terms live in a larger universe $w$:
--
--   - `upLin` views an $R$-linear map as a `ULift R`-linear map, and `upCx` views a complex of $R$-modules with terms in universe $w$ as a complex over `ULift R` (same terms, same differentials);
--   - `downPi` is the additive identification $(\mathrm{ULift}\,R)^n\cong R^n$;
--   - for a ring map $\sigma:R\to A$, `tildeU g` is the $A$-linear map $A^n\to M$ determined by a $\sigma$-semilinear map $g:R^n\to M$ on the standard basis, and `bcMapU g` is the base change map $A\otimes_R M\to N$ of a $\sigma$-semilinear map $g:M\to N$, for modules in arbitrary universes.
--
--   They allow results stated with the ring and the modules in the same universe to be applied to modules in a larger universe.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Transport of complexes of modules along universe lifts -/

noncomputable section

open Matrix TensorProduct

namespace WeilConjectures.TraceFormula.Univ

open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model

universe u u' v v' w w'

section Up

variable {R : Type} [CommRing R]

/-- An `R`-linear map, viewed as a `ULift R`-linear map. -/
def upLin {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (g : M →ₗ[R] N) : M →ₗ[ULift.{w} R] N where
  toFun := g
  map_add' := g.map_add
  map_smul' c x := g.map_smul c.down x

/-- A complex of `R`-modules with terms in `Type w`, viewed over `ULift.{w} R`. -/
def upCx (L : Cx.{0, w} R) : Cx.{w, w} (ULift.{w} R) where
  X := L.X
  d i := upLin (L.d i)
  d_d i := LinearMap.ext fun x ↦ L.d_d_apply i x

/-- `(Fin n → ULift R) ≃+ (Fin n → R)`. -/
def downPi (n : ℕ) : (Fin n → ULift.{w} R) ≃+ (Fin n → R) :=
  AddEquiv.piCongrRight fun _ ↦ ULift.ringEquiv.toAddEquiv

end Up

section Tilde

variable {R A : Type} [CommRing R] [CommRing A] (σ : R →+* A)

/-- The map `tilde` for a module `M : Type w`. -/
def tildeU {n : ℕ} {M : Type w} [AddCommGroup M] [Module A M] (g : (Fin n → R) →ₛₗ[σ] M) :
    (Fin n → A) →ₗ[A] M :=
  Fintype.linearCombination A fun b ↦ g (Pi.single b 1)

variable {σ}

variable (hσ : Function.Surjective σ)
include hσ


end Tilde

section BaseChange

variable {R : Type u} {A : Type u'} [CommRing R] [CommRing A] (σ : R →+* A)

/-- The base change map `bcMap` in arbitrary universes. -/
def bcMapU {M : Type v} {N : Type v'} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module A N]
    (g : M →ₛₗ[σ] N) : letI := σ.toAlgebra; A ⊗[R] M →ₗ[A] N :=
  letI := σ.toAlgebra
  letI : Module R N := Module.compHom N σ
  haveI : IsScalarTower R A N := ⟨fun c a x ↦ by
    change (σ c * a) • x = σ c • (a • x)
    exact mul_smul _ _ _⟩
  LinearMap.liftBaseChange A
    { toFun := g, map_add' := g.map_add, map_smul' := fun c x ↦ g.map_smulₛₗ c x }

variable {σ}

end BaseChange

end WeilConjectures.TraceFormula.Univ


