-- Prove2me | Definitions.hex_fc.hex_1a.Def_WeilConjectures_CurveTrace_PerfectSingleCancellation
-- name    : WeilConjectures_CurveTrace_PerfectSingleCancellation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:03:42.132868+00:00
-- url     : https://prove2.me/theorems/fc1a95b6-5960-5c94-a334-cc8180b5bc54
-- title:
--   Removing a contractible summand from a complex
-- statement:
--   Let $K$ be a cochain complex and $h:K^{q+1}\to K^q$ with $h\,d\,h=h$. The null-homotopic map built from $h$ is idempotent (`nullMap_idempotent`), the projector $1-$ (null map) is homotopic to the identity, and $K$ is homotopy equivalent to a complex $L$ through which this projector factors (`exists_replacement`).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.Homotopy
import Mathlib.CategoryTheory.Idempotents.Basic
import Definitions.hex_7a.hex_64.Def_WeilConjectures_CurveTrace_PerfectHomotopySplitting

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Removing a contractible summand from a complex -/

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace WeilConjectures.CurveTrace.SingleCancellation

variable {C : Type*} [Category* C] [Abelian C] (K : CochainComplex C ℤ)
  (q : ℤ) (h : K.X (q + 1) ⟶ K.X q)

open scoped Classical in
def component (i j : ℤ) : K.X i ⟶ K.X j :=
  if e : i = q + 1 ∧ j = q then
    eqToHom (congrArg K.X e.1) ≫ h ≫ eqToHom (congrArg K.X e.2.symm)
  else 0

theorem component_zero (i j : ℤ) (he : ¬ (ComplexShape.up ℤ).Rel j i) :
    component K q h i j = 0 := by
  classical
  dsimp [component]
  split_ifs with e
  · obtain ⟨rfl, rfl⟩ := e
    exact False.elim (he (by simp))
  · rfl

def nullMap : K ⟶ K := Homotopy.nullHomotopicMap (component K q h)

theorem nullMap_f (i : ℤ) :
    (nullMap K q h).f i =
      K.d i (i + 1) ≫ component K q h (i + 1) i +
        component K q h i (i - 1) ≫ K.d (i - 1) i := by
  change dNext i (component K q h) + prevD i (component K q h) = _
  rw [dNext_eq (component K q h) (show (ComplexShape.up ℤ).Rel i (i + 1) by simp),
    prevD_eq (component K q h) (show (ComplexShape.up ℤ).Rel (i - 1) i by simp)]

theorem nullMap_f_first : (nullMap K q h).f q = K.d q (q + 1) ≫ h := by
  classical
  rw [nullMap_f]
  simp [component]

theorem nullMap_f_second : (nullMap K q h).f (q + 1) = h ≫ K.d q (q + 1) := by
  classical
  rw [nullMap_f]
  simp [component]

theorem nullMap_f_other (i : ℤ) (h₀ : i ≠ q) (h₁ : i ≠ q + 1) :
    (nullMap K q h).f i = 0 := by
  classical
  rw [nullMap_f]
  simp [component, h₀, h₁]

theorem nullMap_idempotent (hh : h ≫ K.d q (q + 1) ≫ h = h) :
    nullMap K q h ≫ nullMap K q h = nullMap K q h := by
  ext i
  by_cases h₀ : i = q
  · subst i
    simp only [HomologicalComplex.comp_f, nullMap_f_first, Category.assoc]
    rw [hh]
  · by_cases h₁ : i = q + 1
    · subst i
      simp only [HomologicalComplex.comp_f, nullMap_f_second, Category.assoc]
      calc
        h ≫ K.d q (q + 1) ≫ h ≫ K.d q (q + 1) =
          (h ≫ K.d q (q + 1) ≫ h) ≫ K.d q (q + 1) := by simp only [Category.assoc]
        _ = h ≫ K.d q (q + 1) := by rw [hh]
    · simp only [HomologicalComplex.comp_f, nullMap_f_other K q h i h₀ h₁, zero_comp]

def projector : K ⟶ K := 𝟙 K - nullMap K q h

def projector_homotopy : Homotopy (projector K q h) (𝟙 K) := by
  have hn := Homotopy.nullHomotopy (component K q h) (component_zero K q h)
  have hn' : Homotopy (𝟙 K - projector K q h) 0 := by
    simpa only [projector, sub_sub_cancel, nullMap] using hn
  exact ((Homotopy.equivSubZero (f := 𝟙 K) (g := projector K q h)).symm hn').symm

theorem exists_replacement (hh : h ≫ K.d q (q + 1) ≫ h = h) :
    ∃ (L : CochainComplex C ℤ) (e : HomotopyEquiv L K),
      e.hom ≫ e.inv = 𝟙 L ∧ e.inv ≫ e.hom = projector K q h :=
  exists_homotopy_split (ComplexShape.up ℤ) K (projector K q h)
    (Idempotents.idem_of_id_sub_idem _ (nullMap_idempotent K q h hh)) (projector_homotopy K q h)

end WeilConjectures.CurveTrace.SingleCancellation


