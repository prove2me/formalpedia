-- Prove2me | Definitions.hex_d9.hex_a3.Def_WeilConjectures_Etale_KummerTower
-- name    : WeilConjectures_Etale_KummerTower
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:28.783238+00:00
-- url     : https://prove2.me/theorems/d9a32e1b-44bb-50e4-ba3f-b14d5375e4b3
-- title:
--   Compatibility of Kummer sequences in a tower
-- statement:
--   For $b,c\ge1$, the map of Kummer sequences $(0\to\mu_{bc}\to\mathbb G_m\to\mathbb G_m\to0)\to(0\to\mu_b\to\mathbb G_m\to\mathbb G_m\to0)$ with components $x\mapsto x^c$, $x\mapsto x^c$, $\mathrm{id}$ (`kummerMap`) gives: on $H^1$, $H^1(\mu_{bc})\to H^1(\mu_b)$ is compatible with $c\cdot$ on $H^1(\mathbb G_m)$ (`H_map_ι_muMap`); on $H^2$, the connecting maps commute (`bdry_naturality`).
-- source:
--   Milne, Lectures on Étale Cohomology, §13 (Kummer theory); formulation of this project. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_28.hex_6e.Def_FiniteFields_Etale_SitesComplement
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Definitions.hex_6f.hex_bc.Def_WeilConjectures_Etale_Gm
import Definitions.hex_e7.hex_8f.Def_WeilConjectures_Etale_Kummer
import Definitions.hex_03.hex_b2.Def_WeilConjectures_Etale_LongExact
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatibility of Kummer sequences in a tower -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry

namespace WeilConjectures.Etale

universe u

section Bdry

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S₁ S₂ : ShortComplex (Sheaf J Ab.{u + 1})} (h₁ : S₁.ShortExact) (h₂ : S₂.ShortExact)

lemma bdry_naturality (φ : S₁ ⟶ S₂) (i : ℕ) (x : S₁.X₃.H i) :
    Sheaf.H.map φ.τ₁ (i + 1) (bdry h₁ i x) = bdry h₂ i (Sheaf.H.map φ.τ₃ i x) := by
  change (x.comp h₁.extClass rfl).comp (Ext.mk₀ φ.τ₁) (add_zero _) =
    (x.comp (Ext.mk₀ φ.τ₃) (add_zero _)).comp h₂.extClass rfl
  rw [Ext.comp_assoc_of_third_deg_zero, h₁.extClass_naturality h₂ φ,
    Ext.comp_assoc_of_second_deg_zero]

end Bdry

variable {X : AlgebraicGeometry.Scheme.{u}} (b c : ℕ)

def muMap : mu X (b * c) ⟶ mu X b :=
  kernel.map ((b * c) • 𝟙 (Gm X)) (b • 𝟙 (Gm X)) (c • 𝟙 (Gm X)) (𝟙 _) (by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id,
      smul_smul])

@[reassoc]
lemma muMap_ι : muMap b c ≫ kernel.ι (b • 𝟙 (Gm X)) =
    kernel.ι ((b * c) • 𝟙 (Gm X)) ≫ (c • 𝟙 (Gm X)) :=
  kernel.lift_ι _ _ _

def kummerMap : Kummer.shortComplex X (b * c) ⟶ Kummer.shortComplex X b where
  τ₁ := muMap b c
  τ₂ := c • 𝟙 (Gm X)
  τ₃ := 𝟙 (Gm X)
  comm₁₂ := muMap_ι b c
  comm₂₃ := by
    change (c • 𝟙 (Gm X)) ≫ (b • 𝟙 (Gm X)) = ((b * c) • 𝟙 (Gm X)) ≫ 𝟙 _
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Category.comp_id,
      smul_smul, mul_comm]

lemma H_map_ι_muMap (i : ℕ) (x : (mu X (b * c)).H i) :
    Sheaf.H.map (kernel.ι (b • 𝟙 (Gm X))) i (Sheaf.H.map (muMap b c) i x) =
      c • Sheaf.H.map (kernel.ι ((b * c) • 𝟙 (Gm X))) i x := by
  rw [← Sheaf.H.map_comp_apply, muMap_ι, Sheaf.H.map_comp_apply, H_map_nsmul_id]

variable [NeZero b] [NeZero c]

lemma H_map_muMap_bdry (hbc : IsUnit ((b * c : ℕ) : Γ(X, ⊤))) (hb : IsUnit (b : Γ(X, ⊤)))
    (i : ℕ) (y : (Gm X).H i) :
    Sheaf.H.map (muMap b c) (i + 1) (bdry (Kummer.shortExact (b * c) hbc) i y) =
      bdry (Kummer.shortExact b hb) i y := by
  have := bdry_naturality (Kummer.shortExact (b * c) hbc) (Kummer.shortExact b hb)
    (kummerMap b c) i y
  rw [show (kummerMap b c).τ₃ = 𝟙 (Gm X) from rfl, Sheaf.H.map_id_apply] at this
  exact this

end WeilConjectures.Etale


