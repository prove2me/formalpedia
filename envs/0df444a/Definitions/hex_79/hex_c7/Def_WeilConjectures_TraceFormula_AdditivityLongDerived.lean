-- Prove2me | Definitions.hex_79.hex_c7.Def_WeilConjectures_TraceFormula_AdditivityLongDerived
-- name    : WeilConjectures_TraceFormula_AdditivityLongDerived
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:45.746532+00:00
-- url     : https://prove2.me/theorems/79c75bc0-b084-5ee4-8969-7939cd72acae
-- title:
--   Injective models and mapping cones in bounded-below derived categories
-- statement:
--   For an abelian category $C$ with enough injectives:
--   - `plusQIso_naturality`: naturality of the identification of the bounded-below derived category inside the full one;
--   - `exists_injective_plus`, `isKInjective_plus`: every object of $D^+(C)$ is represented by a bounded-below complex of injectives, and such complexes are K-injective;
--   - `conePlus`, `conePlus_injective`: the mapping cone of bounded-below complexes, injective termwise when both are;
--   - `plusOf`, `toPlus`: a short complex of complexes that are strictly $\ge n$, viewed in bounded-below complexes.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injective models and mapping cones in bounded-below derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.TraceFormula.Proj

section General

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

omit [EnoughInjectives C] in

lemma plusQIso_naturality {L L' : CochainComplex.Plus C} (φ : L ⟶ L') :
    DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map φ) ≫ (plusQIso L').hom =
      (plusQIso L).hom ≫ DerivedCategory.Q.map φ.hom :=
  (DerivedCategory.quotientCompQhIso C).hom.naturality φ.hom

variable (F : C ⥤ D) [F.Additive]

lemma exists_injective_plus (K : DerivedCategory.Plus C) :
    ∃ (M : CochainComplex.Plus C) (_ : ∀ n, Injective (M.obj.X n)),
      Nonempty (DerivedCategory.Plus.Q.obj M ≅ K) := by
  obtain ⟨n, hn⟩ := K.property
  have : K.IsGE n := (DerivedCategory.Plus.isGE_ι_obj_iff K n).1 hn
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K n
  exact ⟨(InjectiveObject.ι C).mapCochainComplexPlus.obj L,
    fun m ↦ inferInstanceAs (Injective ((InjectiveObject.ι C).obj (L.obj.X m))), ⟨e⟩⟩

omit [HasDerivedCategory C] [EnoughInjectives C] in
lemma isKInjective_plus (M : CochainComplex.Plus C) (hM : ∀ n, Injective (M.obj.X n)) :
    CochainComplex.IsKInjective M.obj := by
  obtain ⟨d, hd⟩ := M.property
  have : ∀ n : ℤ, Injective (M.obj.X n) := hM
  exact CochainComplex.isKInjective_of_injective M.obj d

/-- The mapping cone of a morphism of bounded-below complexes, as a bounded-below complex. -/
def conePlus {M₁ M₂ : CochainComplex.Plus C} (φ : M₁ ⟶ M₂) : CochainComplex.Plus C :=
  ⟨CochainComplex.mappingCone φ.hom, by
    obtain ⟨a, ha⟩ := M₁.property
    obtain ⟨b, hb⟩ := M₂.property
    exact ⟨min (a - 1) b, CochainComplex.isStrictlyGE_mappingCone φ.hom a b _
      (by lia) (by lia)⟩⟩

omit [HasDerivedCategory C] [EnoughInjectives C] in
lemma conePlus_injective {M₁ M₂ : CochainComplex.Plus C} (φ : M₁ ⟶ M₂)
    (h₁ : ∀ n, Injective (M₁.obj.X n)) (h₂ : ∀ n, Injective (M₂.obj.X n)) (n : ℤ) :
    Injective ((conePlus φ).obj.X n) := by
  have := h₁ (n + 1)
  have := h₂ n
  exact Injective.of_iso (HomologicalComplex.homotopyCofiber.XIsoBiprod φ.hom n (n + 1) rfl).symm
    inferInstance

section SES

variable (S : ShortComplex (CochainComplex C ℤ)) (n : ℤ) [S.X₁.IsStrictlyGE n]
  [S.X₂.IsStrictlyGE n] [S.X₃.IsStrictlyGE n]

/-- A complex strictly concentrated in degrees `≥ n`, as a bounded-below complex. -/
abbrev plusOf (K : CochainComplex C ℤ) (n : ℤ) [K.IsStrictlyGE n] : CochainComplex.Plus C :=
  ⟨K, n, inferInstance⟩

/-- A short complex of complexes strictly `≥ n`, as a short complex of bounded-below complexes. -/
def toPlus : ShortComplex (CochainComplex.Plus C) where
  X₁ := plusOf S.X₁ n
  X₂ := plusOf S.X₂ n
  X₃ := plusOf S.X₃ n
  f := ObjectProperty.homMk S.f
  g := ObjectProperty.homMk S.g
  zero := by ext1; exact S.zero

end SES

variable {K₁ K₂ K₃ : DerivedCategory.Plus C} (a : K₁ ⟶ K₂) (b : K₂ ⟶ K₃)
  (hab : ∃ c, Triangle.mk (DerivedCategory.Plus.ι.map a) (DerivedCategory.Plus.ι.map b) c ∈
      distTriang (DerivedCategory C))

end General

end WeilConjectures.TraceFormula.Additivity


