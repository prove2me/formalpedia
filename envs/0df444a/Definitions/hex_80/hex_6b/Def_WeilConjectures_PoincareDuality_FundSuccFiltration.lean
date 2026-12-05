-- Prove2me | Definitions.hex_80.hex_6b.Def_WeilConjectures_PoincareDuality_FundSuccFiltration
-- name    : WeilConjectures_PoincareDuality_FundSuccFiltration
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:33.457846+00:00
-- url     : https://prove2.me/theorems/806ba787-ce5a-5c8b-82e1-9ad31ccba8d4
-- title:
--   Composites vanishing on truncations vanish under a homological functor
-- statement:
--   Let $t$ be a t-structure on a pretriangulated category $\mathcal C$ and $H$ a homological functor to an abelian category. If $H(\tau_{>n}f)=0$ and $H(\tau_{\le n}g)=0$, then $H(fg)=0$; similarly for a composite of three maps vanishing on the three successive truncation pieces $\tau_{>a+1}\tau_{>a}$, $\tau_{\le a+1}\tau_{>a}$, $\tau_{\le a}$. This is the argument "the Leray filtration has bounded length" in a formal setting.
-- source:
--   Freitag–Kiehl, Étale Cohomology and the Weil Conjecture, Part II, §1, end of the proof of Lemma 1.14, p. 148, as cited in the source file; not checked in the PDF in this pass. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Composites vanishing on truncations vanish under a homological functor -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.PoincareDuality.FundSucc

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (t : Triangulated.TStructure C)
  {A : Type*} [Category A] [Abelian A] (H : C ⥤ A) [H.IsHomological]

theorem map_comp_eq_zero_of_trunc (n : ℤ) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : H.map ((t.truncGT n).map f) = 0) (hg : H.map ((t.truncLE n).map g) = 0) :
    H.map (f ≫ g) = 0 := by
  have hT := t.triangleLEGT_distinguished n Y
  have hS := H.map_distinguished_exact _ hT
  set S := (shortComplexOfDistTriangle _ hT).map H with hSdef

  have h₁ : H.map f ≫ S.g = 0 := by
    change H.map f ≫ H.map ((t.truncGTπ n).app Y) = 0
    have e := (t.truncGTπ n).naturality f
    simp only [Functor.id_map] at e
    rw [← H.map_comp, e, H.map_comp, hf, Limits.comp_zero]

  have h₂ : S.f ≫ H.map g = 0 := by
    change H.map ((t.truncLEι n).app Y) ≫ H.map g = 0
    have e := (t.truncLEι n).naturality g
    simp only [Functor.id_map] at e
    rw [← H.map_comp, ← e, H.map_comp, hg, Limits.zero_comp]
  have := hS.epi_kernelLift
  let γ : S.X₂ ⟶ H.obj Z := H.map g
  have h₂' : S.f ≫ γ = 0 := h₂
  have h₃ : kernel.ι S.g ≫ γ = 0 := by
    rw [← cancel_epi (kernel.lift S.g S.f S.zero), Limits.comp_zero, kernel.lift_ι_assoc, h₂']
  have key : H.map f ≫ H.map g = (kernel.lift S.g (H.map f) h₁ ≫ kernel.ι S.g) ≫ γ :=
    congrArg (fun z ↦ z ≫ γ) (kernel.lift_ι S.g (H.map f) h₁).symm
  have e : kernel.lift S.g (H.map f) h₁ ≫ kernel.ι S.g ≫ γ = 0 := by
    rw [h₃, Limits.comp_zero]
  rw [H.map_comp]
  exact key.trans ((Category.assoc _ _ _).trans e)

theorem map_comp₃_eq_zero_of_trunc (a : ℤ) {X₀ X₁ X₂ X₃ : C} (φ₀ : X₀ ⟶ X₁) (φ₁ : X₁ ⟶ X₂)
    (φ₂ : X₂ ⟶ X₃)
    (h₀ : H.map ((t.truncGT (a + 1)).map ((t.truncGT a).map φ₀)) = 0)
    (h₁ : H.map ((t.truncLE (a + 1)).map ((t.truncGT a).map φ₁)) = 0)
    (h₂ : H.map ((t.truncLE a).map φ₂) = 0) :
    H.map (φ₀ ≫ φ₁ ≫ φ₂) = 0 := by
  rw [← Category.assoc]
  refine map_comp_eq_zero_of_trunc t H a _ _ ?_ h₂
  rw [Functor.map_comp]
  exact map_comp_eq_zero_of_trunc t H (a + 1) _ _ h₀ h₁

end WeilConjectures.PoincareDuality.FundSucc


