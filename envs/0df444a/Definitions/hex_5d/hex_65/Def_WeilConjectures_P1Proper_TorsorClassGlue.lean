-- Prove2me | Definitions.hex_5d.hex_65.Def_WeilConjectures_P1Proper_TorsorClassGlue
-- name    : WeilConjectures_P1Proper_TorsorClassGlue
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:11.175516+00:00
-- url     : https://prove2.me/theorems/5d650b03-b2aa-5ef6-b3a3-1a25b3401356
-- title:
--   Gluing realizations over affine opens
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. The file proves that sections of a sheaf over a jointly surjective family agree if they agree on the members, and glue when compatible; it introduces `Real.ofEq` (transport along $s=s'$), `UV V` (an affine open as an object of $X_{\text{ét}}$), `sV` (the restriction of $s$), `ιo` (inclusions of affine opens).
-- source:
--   Stacks Project, chapter Constructions of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.1 (tag 01LH), relative glueing, p. 2. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_b8.Def_WeilConjectures_P1Proper_TorsorClassRestr

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Gluing realizations over affine opens -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale

namespace WeilConjectures.P1Proper.TorsorClass

open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {M : Ab.{u + 1}}

lemma eq_of_family (G : SmallEtaleAbelianSheaf X) {W : X.Etale} {ι : Type*} {Z : ι → X.Etale}
    (g : ∀ i, Z i ⟶ W) (hcov : ⋃ i, Set.range (g i).left = Set.univ)
    {σ₁ σ₂ : ToType (G.obj.obj (op W))}
    (h : ∀ i, G.obj.map (g i).op σ₁ = G.obj.map (g i).op σ₂) : σ₁ = σ₂ := by
  refine eq_of_locally G _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).2 hcov) σ₁ σ₂ ?_
  rintro Y f ⟨Z', a, _, ⟨i⟩, rfl⟩
  rw [← map_map_apply, ← map_map_apply, h i]

lemma exists_glue_family (G : SmallEtaleAbelianSheaf X) {W : X.Etale} {ι : Type*}
    {Z : ι → X.Etale} (g : ∀ i, Z i ⟶ W) (hcov : ⋃ i, Set.range (g i).left = Set.univ)
    (t : ∀ i, ToType (G.obj.obj (op (Z i))))
    (ht : ∀ i i' (Y : X.Etale) (a : Y ⟶ Z i) (b : Y ⟶ Z i'), a ≫ g i = b ≫ g i' →
      G.obj.map a.op (t i) = G.obj.map b.op (t i')) :
    ∃ σ : ToType (G.obj.obj (op W)), ∀ i, G.obj.map (g i).op σ = t i := by
  have hG := (isSheaf_forget_ab G) _ ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).2 hcov)
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG
  obtain ⟨σ, hσ, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hG t
    (fun i i' Y a b hab ↦ ht i i' Y a b hab)
  exact ⟨σ, hσ⟩

/-- Transport of a realization along an equality of sections. -/
def Real.ofEq {S : ShortComplex (SmallEtaleAbelianSheaf X)} {e : S.X₁ ≅ LCM X M} {U : X.Etale}
    {P : FEtTorsor U.left M} {s s' : ToType (S.X₃.obj.obj (op U))} (R : Real S e s P)
    (h : s = s') : Real S e s' P where
  y := R.y
  g_y := h ▸ R.g_y
  act_y := R.act_y

section Pieces

variable [Finite M] {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
  [Injective S.X₂] (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op (topEtale X))))

/-- An affine open as an object of the small étale site. -/
abbrev UV (V : X.affineOpens) : X.Etale := openObj (U := topEtale X) V.1

/-- The scheme of `UV V` is affine. Registered as an instance. -/
instance instIsAffineLeftSchemeDiscretePUnitUV (V : X.affineOpens) : IsAffine (UV V).left := V.2

/-- The restriction of `s` to an affine open. -/
abbrev sV (V : X.affineOpens) : ToType (S.X₃.obj.obj (op (UV V))) :=
  S.X₃.obj.map (openHom (U := topEtale X) V.1).op s

lemma hle {V' V : X.affineOpens} (h : V' ≤ V) : V'.1 ≤ V.1 := h

/-- The inclusion of affine opens as a morphism of the small étale site. -/
def ιo {V' V : X.affineOpens} (h : V' ≤ V) : UV V' ⟶ UV V :=
  MorphismProperty.Over.homMk (X.homOfLE (hle h)) (by
    change X.homOfLE (hle h) ≫ V.1.ι ≫ 𝟙 X = V'.1.ι ≫ 𝟙 X
    rw [Category.comp_id, Category.comp_id]
    exact X.homOfLE_ι (hle h)) trivial

lemma ιo_openHom {V' V : X.affineOpens} (h : V' ≤ V) :
    ιo h ≫ openHom (U := topEtale X) V.1 = openHom (U := topEtale X) V'.1 := by
  apply MorphismProperty.Over.Hom.ext
  change X.homOfLE (hle h) ≫ V.1.ι = V'.1.ι
  exact X.homOfLE_ι (hle h)

lemma ιo_refl (V : X.affineOpens) : ιo (le_refl V) = 𝟙 _ :=
  MorphismProperty.Over.Hom.ext (X.homOfLE_rfl _)

lemma ιo_trans {V'' V' V : X.affineOpens} (h₁ : V'' ≤ V') (h₂ : V' ≤ V) :
    ιo (h₁.trans h₂) = ιo h₁ ≫ ιo h₂ :=
  MorphismProperty.Over.Hom.ext (X.homOfLE_homOfLE (hle h₁) (hle h₂)).symm

variable {s} in
lemma sV_map {V' V : X.affineOpens} (h : V' ≤ V) :
    S.X₃.obj.map (ιo h).op (sV s V) = sV s V' := by
  rw [sV, map_map_apply, ιo_openHom]

lemma exists_affine_mem (x : X) : ∃ V : X.affineOpens, x ∈ V.1 := by
  obtain ⟨V, hV, hx, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (TopologicalSpace.Opens.mem_top x)
  exact ⟨⟨V, hV⟩, hx⟩

end Pieces

end WeilConjectures.P1Proper.TorsorClass


