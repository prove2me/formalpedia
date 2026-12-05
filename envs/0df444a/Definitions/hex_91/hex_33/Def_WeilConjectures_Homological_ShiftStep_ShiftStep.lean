-- Prove2me | Definitions.hex_91.hex_33.Def_WeilConjectures_Homological_ShiftStep_ShiftStep
-- name    : WeilConjectures_Homological_ShiftStep_ShiftStep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:49.799698+00:00
-- url     : https://prove2.me/theorems/91334d11-65b6-5352-a190-eab400d94b13
-- title:
--   Shift steps of functors between categories with a shift
-- statement:
--   For a functor $\Phi:\mathcal C\to\mathcal D$ between categories with a $\mathbb Z$-shift, a **shift step** is a natural transformation $\Phi(K[1])\to\Phi(K)[1]$.\n* `ofCommShift` is the step given by a commutation of $\Phi$ with shifts; `comp` composes steps of $\Phi$ and $\Psi$ into a step of $\Psi\Phi$; `id` is the step of the identity.\n* `Compat σ σ' τ` says that $\tau:\Phi\to\Psi$ commutes with the steps, $\tau_{K[1]}\circ\sigma'_K=\sigma_K\circ\tau_K[1]$ for all $K$; `CompatAt` is this condition at one object for given maps.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors and their morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Shift steps of functors between categories with a shift -/

set_option autoImplicit false

noncomputable section

open CategoryTheory

namespace WeilConjectures.Homological

variable {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
  [HasShift 𝒞 ℤ] [HasShift 𝒟 ℤ] [HasShift ℰ ℤ]

/-- A natural transformation `shift 1 ⋙ Φ ⟶ Φ ⋙ shift 1`. -/
abbrev ShiftStep (Φ : 𝒞 ⥤ 𝒟) := shiftFunctor 𝒞 (1 : ℤ) ⋙ Φ ⟶ Φ ⋙ shiftFunctor 𝒟 (1 : ℤ)

/-- The shift step given by the commutation isomorphism of `Φ` with the shift by `1`. -/
def ShiftStep.ofCommShift (Φ : 𝒞 ⥤ 𝒟) [Φ.CommShift ℤ] : ShiftStep Φ := (Φ.commShiftIso (1 : ℤ)).hom

/-- The composite shift step of `Φ ⋙ Ψ`. -/
def ShiftStep.comp {Φ : 𝒞 ⥤ 𝒟} {Ψ : 𝒟 ⥤ ℰ} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) : ShiftStep (Φ ⋙ Ψ) :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight σ Ψ ≫ (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft Φ σ' ≫ (Functor.associator _ _ _).inv

variable (𝒞) in

/-- The shift step of the identity functor. -/
def ShiftStep.id : ShiftStep (𝟭 𝒞) := (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv

/-- `τ : Φ ⟶ Ψ` commutes with the shift steps `σ` and `σ'` at every object. -/
def ShiftStep.Compat {Φ Ψ : 𝒞 ⥤ 𝒟} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) (τ : Φ ⟶ Ψ) : Prop :=
  ∀ K : 𝒞, τ.app (K⟦(1 : ℤ)⟧) ≫ σ'.app K = σ.app K ≫ (τ.app K)⟦(1 : ℤ)⟧'

/-- Compatibility of given maps with the shift steps at one object. -/
def ShiftStep.CompatAt {Φ Ψ : 𝒞 ⥤ 𝒟} (σ : ShiftStep Φ) (σ' : ShiftStep Ψ) (K : 𝒞)
    (f : Φ.obj (K⟦(1 : ℤ)⟧) ⟶ Ψ.obj (K⟦(1 : ℤ)⟧)) (g : Φ.obj K ⟶ Ψ.obj K) : Prop :=
  f ≫ σ'.app K = σ.app K ≫ g⟦(1 : ℤ)⟧'

end WeilConjectures.Homological


