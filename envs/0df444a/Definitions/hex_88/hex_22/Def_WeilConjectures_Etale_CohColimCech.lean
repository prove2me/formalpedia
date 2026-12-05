-- Prove2me | Definitions.hex_88.hex_22.Def_WeilConjectures_Etale_CohColimCech
-- name    : WeilConjectures_Etale_CohColimCech
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:34.299382+00:00
-- url     : https://prove2.me/theorems/88229108-4bd1-53d3-afd8-4c6a4e4fe2c0
-- title:
--   Sections of filtered colimits of sheaves over quasi-compact quasi-separated étale objects
-- statement:
--   This bundle prepares the proof that étale cohomology commutes with filtered colimits of abelian sheaves.
--   - For a filtered category $K$ and a cocone $c$ on a diagram $D:K\to\mathrm{Sh}(\mathcal C,J;\mathrm{Ab})$, `SecColim c N` is the statement (data of type `IsColimit`) that taking sections over the object $N$ sends $c$ to a colimit cocone of abelian groups. Elementary consequences: every section of the colimit over $N$ comes from some $D(k)$, and a section of $D(k)$ that vanishes in the colimit vanishes in some $D(m)$; filtered categories have common upper bounds and coequalize finitely many parallel arrows.
--   - For a quasi-compact quasi-separated scheme $X$, `qcqsSet X` is the set of étale $X$-schemes $W$ that are quasi-compact and quasi-separated, and `qcqsCov U` the set of finite étale coverings of $U$ by such schemes. `cartanDataQcqs X` packages them as Cartan data for the small étale site: these coverings are coverings, refine every covering sieve of an object of `qcqsSet X`, and their finite fibre products stay in `qcqsSet X`.
--   - `secColim_qcqs` and `secColim_qcqsL`: for a colimit cocone of a filtered diagram of abelian sheaves on $X_{ét}$ (index category small in universe $u$, resp. $u+1$), sections over any quasi-compact quasi-separated étale $X$-scheme commute with the colimit.
--
--   **Formalization Note.** Sheaves take values in `AddCommGrpCat.{u+1}`; the two variants `secColim_qcqs` and `secColim_qcqsL` differ only by the universe of the index category.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Section 51 (tag 03Q4): sections of a filtered colimit of sheaves over a quasi-compact object, p. 74. Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 16.1 (tag 0739): cohomology commutes with filtered colimits on a site with a cofinal system of finite coverings, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
import Definitions.hex_a5.hex_34.Def_WeilConjectures_Etale_ExtFilteredColimits
import Definitions.hex_2e.hex_e3.Def_WeilConjectures_Etale_SheafifiedColimitSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of filtered colimits of sheaves over quasi-compact quasi-separated étale objects -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry

namespace WeilConjectures.Etale.CohColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u uK vK

open Cech

section Filtered

variable {K : Type uK} [Category.{vK} K] [IsFiltered K]

lemma exists_common_coeq' {ι : Type*} [Finite ι] (k : K) (k' : ι → K) (f : ∀ α, k ⟶ k' α) :
    ∃ (m : K) (h : k ⟶ m) (g : ∀ α, k' α ⟶ m), ∀ α, f α ≫ g α = h := by
  classical
  have := Fintype.ofFinite ι
  let O : Finset K := insert k (Finset.univ.image k')
  have hk : k ∈ O := Finset.mem_insert_self _ _
  have hk' (α : ι) : k' α ∈ O :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ α))
  let H : Finset (Σ' (X Y : K) (_ : X ∈ O) (_ : Y ∈ O), X ⟶ Y) :=
    Finset.univ.image (fun α ↦ ⟨k, k' α, hk, hk' α, f α⟩)
  obtain ⟨S, T, hT⟩ := IsFiltered.sup_exists O H
  exact ⟨S, T hk, fun α ↦ T (hk' α),
    fun α ↦ hT hk (hk' α) (Finset.mem_image_of_mem _ (Finset.mem_univ α))⟩

lemma exists_common_upper' {ι : Type*} [Finite ι] (k : ι → K) :
    ∃ (m : K), Nonempty (∀ α, k α ⟶ m) := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨S, hS⟩ := IsFiltered.sup_objs_exists (Finset.univ.image k)
  exact ⟨S, ⟨fun α ↦ (hS (Finset.mem_image_of_mem _ (Finset.mem_univ α))).some⟩⟩

end Filtered

section Cech

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

lemma ι_w_apply {k m : K} (a : k ⟶ m) (V : Cᵒᵖ) (x : ToType ((D.obj k).obj.obj V)) :
    (c.ι.app m).hom.app V ((D.map a).hom.app V x) = (c.ι.app k).hom.app V x :=
  congrArg (fun φ ↦ φ.hom.app V x) (c.w a)

lemma map_comp_apply' {k m n : K} (a : k ⟶ m) (b : m ⟶ n) (V : Cᵒᵖ)
    (x : ToType ((D.obj k).obj.obj V)) :
    (D.map (a ≫ b)).hom.app V x = (D.map b).hom.app V ((D.map a).hom.app V x) :=
  congrArg (fun φ ↦ φ.hom.app V x) (D.map_comp a b)

variable (c) in

/-- Sections over `N` send the cocone `c` to a colimit cocone of abelian groups. -/
abbrev SecColim (N : C) : Type _ :=
  IsColimit (((sheafSections J AddCommGrpCat.{u + 1}).obj (op N)).mapCocone c)

lemma sec_exists_rep {N : C} (hN : SecColim c N) (s : ToType (c.pt.obj.obj (op N))) :
    ∃ (k : K) (t : ToType ((D.obj k).obj.obj (op N))), (c.ι.app k).hom.app (op N) t = s :=
  Concrete.isColimit_exists_rep _ hN s

lemma sec_exists_map_eq_zero {N : C} (hN : SecColim c N) {k : K}
    (t : ToType ((D.obj k).obj.obj (op N))) (ht : (c.ι.app k).hom.app (op N) t = 0) :
    ∃ (m : K) (f : k ⟶ m), (D.map f).hom.app (op N) t = 0 := by
  have h' : (c.ι.app k).hom.app (op N) t = (c.ι.app k).hom.app (op N) 0 := by
    rw [ht, map_zero]
  obtain ⟨m, a, b, hab⟩ := (Concrete.isColimit_rep_eq_iff_exists _ hN t
    (0 : ToType ((D.obj k).obj.obj (op N)))).1 h'
  refine ⟨IsFiltered.coeq a b, a ≫ IsFiltered.coeqHom a b, ?_⟩
  have e2 : (D.map a).hom.app (op N) t = (D.map b).hom.app (op N) 0 := hab
  rw [map_comp_apply', e2, map_zero, map_zero]

end Cech

section Etale

variable {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]

/-- The set of étale `X`-schemes that are quasi-compact and quasi-separated. -/
def qcqsSet (X : Scheme.{u}) : Set X.Etale := {U | qcqsProp X U}

/-- Finite étale coverings of `U` whose members are quasi-compact and quasi-separated. -/
def qcqsCov (U : X.Etale) : Set (Family.{u + 1} U) :=
  {𝒰 | Sieve.ofArrows 𝒰.V 𝒰.π ∈ Scheme.smallEtaleTopology X U ∧ Finite 𝒰.ι ∧
    ∀ i, qcqsProp X (𝒰.V i)}

lemma qcqsCov_refines (U : X.Etale) (hU : U ∈ qcqsSet X) (S : Sieve U)
    (hS : S ∈ Scheme.smallEtaleTopology X U) : ∃ 𝒰 ∈ qcqsCov U, ∀ i, S (𝒰.π i) := by
  obtain ⟨ι, hι, W, f, hW, hfS, hcov⟩ := FilteredColim.qcqs_refinement U hU S hS
  refine ⟨⟨ULift.{u + 1} ι, fun α ↦ W α.down, fun α ↦ f α.down⟩, ⟨?_, ?_, fun α ↦ hW α.down⟩,
    fun α ↦ hfS α.down⟩
  · refine (Scheme.smallEtaleTopology X).superset_covering ?_ hcov
    rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨α⟩
    exact Sieve.ofArrows_mk _ _ (ULift.up α)
  · exact inferInstanceAs (Finite (ULift ι))

variable (X) in

/-- Cartan data on the small étale site of `X` given by quasi-compact quasi-separated objects and their finite coverings. -/
def cartanDataQcqs : CartanData (Scheme.smallEtaleTopology X) where
  𝔅 := qcqsSet X
  Cov := qcqsCov
  covering _ _ _ h := h.1
  refines U hU S hS := qcqsCov_refines U hU S hS
  nerve_decomp _ hU _ h𝒰 _ σ :=
    Decomp.of_mem (qcqs_widePullback _ _ _ hU fun k ↦ h𝒰.2.2 (σ k))

/-- Sections over a quasi-compact quasi-separated étale object commute with filtered colimits of abelian sheaves (index category in universe `u`). -/
def secColim_qcqs {K : Type u} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}} {c : Cocone D}
    (hc : IsColimit c) {N : X.Etale} (hN : qcqsProp X N) : SecColim c N := by
  have := hN.1
  have := hN.2
  have := FilteredColim.preservesColimit_sections_etale D N
  exact isColimitOfPreserves _ hc

/-- Sections over a quasi-compact quasi-separated étale object commute with filtered colimits of abelian sheaves (index category in universe `u + 1`). -/
def secColim_qcqsL {K : Type (u + 1)} [SmallCategory K] [IsFiltered K]
    {D : K ⥤ Sheaf (Scheme.smallEtaleTopology X) AddCommGrpCat.{u + 1}} {c : Cocone D}
    (hc : IsColimit c) {N : X.Etale} (hN : qcqsProp X N) : SecColim c N := by
  have := hN.1
  have := hN.2
  have := FilteredColimL.preservesColimit_sections_etale D N
  exact isColimitOfPreserves _ hc

end Etale

end WeilConjectures.Etale.CohColim


