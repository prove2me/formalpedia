-- Prove2me | Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
-- name    : WeilConjectures_Etale_ColimitLocalCriterion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:58.36169+00:00
-- url     : https://prove2.me/theorems/92deb241-2a1a-5237-9690-9667ffa128c1
-- title:
--   A local criterion for a cocone of étale sheaves to be a colimit
-- statement:
--   Let $D:K\to\operatorname{Ab}(X_{ét})$ be a filtered diagram and $c$ a cocone.
--   - `LocallyGenerated c`: every section of the vertex is, locally, the image of a section of some $D_k$.
--   - `LocallyKilled c`: a section of some $D_k$ over an affine object that dies in the vertex dies, locally, in some $D_{k'}$.
--   - A sieve containing a jointly surjective family, or covering after pullback to affine objects, is covering.
--   - Under both conditions the comparison from the colimit is locally surjective and locally injective, so $c$ is a colimit (`isColimit_of_local`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 51 (tag 03Q4): sections of a filtered colimit of sheaves over a quasi-compact object, p. 74. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A local criterion for a cocone of étale sheaves to be a colimit -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

variable {X : Scheme.{u}}

lemma mem_of_jointly_surjective {U : X.Etale} (S : Sieve U) {ι : Type*}
    (Z : ι → X.Etale) (g : ∀ i, Z i ⟶ U) (hg : ∀ i, S (g i))
    (hsurj : ⋃ i, Set.range (g i).left = Set.univ) :
    S ∈ Scheme.smallEtaleTopology X U := by
  refine GrothendieckTopology.superset_covering _ ?_
    ((Scheme.ofArrows_mem_smallEtaleTopology_iff g).mpr hsurj)
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rintro _ _ ⟨i⟩
  exact hg i

lemma mem_of_affine {U : X.Etale} (S : Sieve U)
    (h : ∀ (W : X.Etale) (a : W ⟶ U), IsAffine W.left →
      S.pullback a ∈ Scheme.smallEtaleTopology X W) :
    S ∈ Scheme.smallEtaleTopology X U := by
  choose W a hW _ hx using fun x : U.left ↦
    FilteredColim.exists_affine_arrow (S := ⊤) (GrothendieckTopology.top_mem _ U) x
  have hT := mem_of_jointly_surjective (Sieve.ofArrows W a) W a
    (fun x ↦ Sieve.ofArrows_mk _ _ x)
    (Set.eq_univ_of_forall fun y ↦ Set.mem_iUnion.2 ⟨y, hx y⟩)
  refine GrothendieckTopology.transitive _ hT _ fun V f hf ↦ ?_
  obtain ⟨Y, g, _, ⟨x⟩, rfl⟩ := hf
  rw [Sieve.pullback_comp]
  exact GrothendieckTopology.pullback_stable _ _ (h _ _ (hW x))

variable {K : Type (u + 1)} [SmallCategory K] [IsFiltered K] {D : K ⥤ SmallEtaleAbelianSheaf X}
  (c : Cocone D)

/-- Every section of the vertex comes locally from some stage of the diagram. -/
def LocallyGenerated : Prop :=
  ∀ (U : X.Etale) (s : ToType (c.pt.obj.obj (op U))),
    ∃ R ∈ Scheme.smallEtaleTopology X U, ∀ (V : X.Etale) (f : V ⟶ U), R f →
      ∃ (k : K) (y : ToType ((D.obj k).obj.obj (op V))),
        (c.ι.app k).hom.app (op V) y = c.pt.obj.map f.op s

/-- A section of a stage vanishing in the vertex vanishes locally at a later stage. -/
def LocallyKilled : Prop :=
  ∀ (k : K) (U : X.Etale), IsAffine U.left → ∀ (y : ToType ((D.obj k).obj.obj (op U))),
    (c.ι.app k).hom.app (op U) y = 0 →
      ∃ R ∈ Scheme.smallEtaleTopology X U, ∀ (V : X.Etale) (f : V ⟶ U), R f →
        ∃ (k' : K) (g : k ⟶ k'), (D.map g).hom.app (op V) ((D.obj k).obj.map f.op y) = 0

variable {c}

lemma isLocallySurjective_desc (hE : LocallyGenerated c) :
    Sheaf.IsLocallySurjective (colimit.desc D c) where
  imageSieve_mem {U} s := by
    obtain ⟨R, hR, hRs⟩ := hE U s
    refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_) hR
    obtain ⟨k, y, hy⟩ := hRs V f hf
    refine ⟨(colimit.ι D k).hom.app (op V) y, ?_⟩
    rw [← hy]
    change ((colimit.ι D k ≫ colimit.desc D c).hom.app (op V)) y = _
    rw [colimit.ι_desc]
    rfl

lemma exists_rep_affine (W : X.Etale) [IsAffine W.left]
    (x : ToType ((colimit D).obj.obj (op W))) :
    ∃ (k : K) (y : ToType ((D.obj k).obj.obj (op W))), (colimit.ι D k).hom.app (op W) y = x := by
  have := FilteredColimL.preservesColimit_sections_etale D W
  have hc := isColimitOfPreserves
    ((sheafSections (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}).obj (op W))
    (colimit.isColimit D)
  exact Concrete.isColimit_exists_rep _ hc x

lemma locally_zero (hM : LocallyKilled c) (U : X.Etale) (x : ToType ((colimit D).obj.obj (op U)))
    (hx : (colimit.desc D c).hom.app (op U) x = 0) :
    Presheaf.equalizerSieve (F := (colimit D).obj) (X := op U) x 0 ∈
      Scheme.smallEtaleTopology X U := by
  refine mem_of_affine _ fun W a hW ↦ ?_
  obtain ⟨k, y, hy⟩ := exists_rep_affine W ((colimit D).obj.map a.op x)
  have hcy : (c.ι.app k).hom.app (op W) y = 0 := by
    have e : (c.ι.app k).hom.app (op W) y =
        (colimit.desc D c).hom.app (op W) ((colimit.ι D k).hom.app (op W) y) := by
      rw [← colimit.ι_desc c k]; rfl
    rw [e, hy, NatTrans.naturality_apply, hx, map_zero]
  obtain ⟨R, hR, hRy⟩ := hM k W hW y hcy
  refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_) hR
  obtain ⟨k', g, hg⟩ := hRy V f hf
  change (colimit D).obj.map (f ≫ a).op x = (colimit D).obj.map (f ≫ a).op 0
  rw [map_zero, FilteredColim.presheaf_map_comp_apply, ← hy,
    ← NatTrans.naturality_apply (colimit.ι D k).hom, ← colimit.w D g]
  change (colimit.ι D k').hom.app (op V) ((D.map g).hom.app (op V) _) = 0
  rw [hg, map_zero]

lemma isLocallyInjective_desc (hM : LocallyKilled c) :
    Sheaf.IsLocallyInjective (colimit.desc D c) where
  equalizerSieve_mem {U} x y h := by
    have h0 : (colimit.desc D c).hom.app U (x - y) = 0 := by rw [map_sub, h, sub_self]
    refine GrothendieckTopology.superset_covering _ (fun V f hf ↦ ?_)
      (locally_zero hM U.unop (x - y) h0)
    change (colimit D).obj.map f.op (x - y) = (colimit D).obj.map f.op 0 at hf
    rw [map_sub, map_zero, sub_eq_zero] at hf
    exact hf

theorem isColimit_of_local (hE : LocallyGenerated c) (hM : LocallyKilled c) :
    Nonempty (IsColimit c) := by
  have := isLocallySurjective_desc hE
  have := isLocallyInjective_desc hM
  have : Epi (colimit.desc D c) := Sheaf.epi_of_isLocallySurjective _
  have : Mono (colimit.desc D c) := Sheaf.mono_of_isLocallyInjective _
  have : IsIso ((colimit.isColimit D).desc c) := isIso_of_mono_of_epi (colimit.desc D c)
  exact ⟨IsColimit.ofPointIso (colimit.isColimit D)⟩

end WeilConjectures.Etale.TorsionColim


