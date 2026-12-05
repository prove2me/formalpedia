-- Prove2me | Definitions.hex_5e.hex_94.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructibleHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:00.574855+00:00
-- url     : https://prove2.me/theorems/5e942df2-2acf-5449-99c5-f91e57e1cef3
-- title:
--   Extension by zero preserves constructibility
-- statement:
--   On a noetherian scheme, a constructible torsion sheaf has a global constructible stratification with finite locally constant restrictions (`exists_global_stratification`), and for an open $U$ and constructible $F$ on $U$, $U_!F$ is constructible (`shriek_constructible_general`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 800000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.3 (tag 09YR): a sheaf whose restrictions to the strata of a finite constructible covering are constructible is constructible, p. 117. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 71.1 (tag 03RW): constructible sheaves, finite locally constant on the strata of a finite partition, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Definitions.hex_ff.hex_49.Def_WeilConjectures_Etale_ConstructibleTorsionStratification
import Definitions.hex_8b.hex_d2.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosedHeavy
import Definitions.hex_69.hex_77.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructible

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extension by zero preserves constructibility -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
namespace ShriekConstructible
open WeilConjectures.TraceFormula.Finiteness
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

private theorem strata_of_closed {X : Scheme.{0}} [IsNoetherian X]
    (F : SmallEtaleAbelianSheaf X) (hF : IsConstructibleTorsion F)
    (Z : TopologicalSpace.Closeds X) : LccStrata F (Z : Set X) := by
  classical
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
    by_cases hZ : (Z : Set X).Nonempty
    · let I := Scheme.IdealSheafData.vanishingIdeal Z
      let iZ : I.subscheme ⟶ X := I.subschemeι
      have hrange : Set.range iZ = (Z : Set X) := by
        rw [Scheme.IdealSheafData.range_subschemeι,
          Scheme.IdealSheafData.coe_support_vanishingIdeal]
      obtain ⟨x, hx⟩ := hZ
      rw [← hrange] at hx
      obtain ⟨z, rfl⟩ := hx
      let A := I.subscheme.affineOpenCover
      let k := A.idx z
      obtain ⟨a, ha⟩ := A.covers z
      let g : Spec (A.X k) ⟶ X := A.f k ≫ iZ
      have hg : IsImmersion g := by dsimp only [g]; infer_instance
      letI := hg
      have hsub : Set.range g ⊆ (Z : Set X) := by
        rintro _ ⟨w, rfl⟩
        rw [← hrange]
        exact ⟨A.f k w, by simp only [g, Scheme.Hom.comp_apply]⟩
      have hcl : IsClosed ((Z : Set X) \ Set.range g) := by
        have he : (Z : Set X) \ Set.range g = iZ '' (Set.range (A.f k))ᶜ := by
          ext y
          constructor
          · rintro ⟨hyZ, hyg⟩
            rw [← hrange] at hyZ
            obtain ⟨y', rfl⟩ := hyZ
            refine ⟨y', ?_, rfl⟩
            rintro ⟨w, hw⟩
            apply hyg
            exact ⟨w, by simpa only [g, Scheme.Hom.comp_apply] using congrArg (fun v => iZ v) hw⟩
          · rintro ⟨y', hy', rfl⟩
            refine ⟨by rw [← hrange]; exact ⟨y', rfl⟩, ?_⟩
            rintro ⟨w, hw⟩
            apply hy'
            refine ⟨w, iZ.isClosedEmbedding.injective ?_⟩
            simpa only [g, Scheme.Hom.comp_apply] using hw
        rw [he]
        exact iZ.isClosedEmbedding.isClosedMap _
          (A.f k).isOpenEmbedding.isOpen_range.isClosed_compl
      let Z' : TopologicalSpace.Closeds X := ⟨(Z : Set X) \ Set.range g, hcl⟩
      have hlt : Z' < Z := by
        refine lt_of_le_of_ne (fun y hy => hy.1) ?_
        intro he
        have hp : g a ∈ (Z' : Set X) := by
          rw [he]
          exact hsub ⟨a, rfl⟩
        exact hp.2 ⟨a, rfl⟩
      obtain ⟨S, hS⟩ := exists_stratification_of_isAffine
        (FiniteFields.Etale.isConstructibleTorsion_pullback g hF)
      obtain ⟨ι, hι, T, t, ht, hf, hd, hu⟩ := ih Z' hlt
      letI : Finite ι := hι
      let T' : S.ι ⊕ ι → Scheme.{0} := Sum.elim S.stratum T
      let t' : ∀ o, T' o ⟶ X := fun o =>
        Sum.rec (motive := fun o => T' o ⟶ X) (fun j => S.map j ≫ g) t o
      have htail : ∀ j, Set.range (t j) ⊆ (Z : Set X) \ Set.range g := by
        intro j
        have hj : Set.range (t j) ⊆ ⋃ j, Set.range (t j) :=
          Set.subset_iUnion (fun j => Set.range (t j)) j
        rw [hu] at hj
        exact hj
      refine ⟨S.ι ⊕ ι, inferInstance, T', t', ?_, ?_, ?_, ?_⟩
      · rintro (j | j)
        · change IsImmersion (S.map j ≫ g)
          infer_instance
        · exact ht j
      · rintro (j | j)
        · change IsFiniteLocallyConstant ((smallEtalePullback (S.map j ≫ g)).obj F)
          exact (isFiniteLocallyConstant_iso ((smallEtalePullbackComp (S.map j) g).app F)).mpr (hS j)
        · exact hf j
      · rintro (j | j) (l | l) hjl
        · have hjl' : j ≠ l := fun he => hjl (by cases he; rfl)
          refine Set.disjoint_left.2 ?_
          rintro y ⟨w, rfl⟩ ⟨w', hw'⟩
          simp only [t', Scheme.Hom.comp_apply] at hw'
          have hww' : S.map l w' = S.map j w := g.isEmbedding.injective hw'
          exact Set.disjoint_left.1 (S.pairwise_disjoint hjl') ⟨w, rfl⟩ ⟨w', hww'⟩
        · refine Set.disjoint_left.2 ?_
          rintro y ⟨w, rfl⟩ hy
          exact (htail l hy).2 ⟨S.map j w, by simp only [t', Scheme.Hom.comp_apply]; rfl⟩
        · refine Set.disjoint_left.2 ?_
          rintro y hy ⟨w, rfl⟩
          exact (htail j hy).2 ⟨S.map l w, by simp only [t', Scheme.Hom.comp_apply]; rfl⟩
        · exact hd (fun he => hjl (by cases he; rfl))
      · ext y
        simp only [Set.mem_iUnion]
        constructor
        · rintro ⟨(j | j), hy⟩
          · obtain ⟨w, rfl⟩ := hy
            exact hsub ⟨S.map j w, by simp only [t', Scheme.Hom.comp_apply]; rfl⟩
          · exact (htail j hy).1
        · intro hy
          by_cases hyg : y ∈ Set.range g
          · obtain ⟨w, rfl⟩ := hyg
            have hw : w ∈ ⋃ j, Set.range (S.map j) := by rw [S.iUnion_range]; trivial
            obtain ⟨j, w', rfl⟩ := Set.mem_iUnion.mp hw
            exact ⟨Sum.inl j, w', by simp only [t', Scheme.Hom.comp_apply]; rfl⟩
          · have hy' : y ∈ ⋃ j, Set.range (t j) := by rw [hu]; exact ⟨hy, hyg⟩
            obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hy'
            exact ⟨Sum.inr j, hj⟩
    · refine ⟨PEmpty, inferInstance, PEmpty.elim, fun i => PEmpty.elim i,
        fun i => PEmpty.elim i, fun i => PEmpty.elim i, fun i => PEmpty.elim i, ?_⟩
      rw [Set.not_nonempty_iff_eq_empty] at hZ
      rw [hZ]
      exact Set.iUnion_of_empty _

theorem exists_global_stratification {X : Scheme.{0}} [IsNoetherian X]
    (F : SmallEtaleAbelianSheaf X) (hF : IsConstructibleTorsion F) :
    ∃ S : ConstructibleEtaleStratification X,
      ∀ i, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F) := by
  obtain ⟨ι, hι, T, t, ht, hf, hd, hu⟩ := strata_of_closed F hF ⊤
  letI : Finite ι := hι
  letI : ∀ i, IsImmersion (t i) := ht
  exact ⟨{
    ι := ι
    stratum := T
    map := t
    map_isImmersion := ht
    range_constructible' := fun i => isConstructible_of_isLocallyClosed (t i).isLocallyClosed_range
    pairwise_disjoint' := hd
    iUnion_range' := hu }, hf⟩

end ShriekConstructible

theorem shriek_constructible_general {X : Scheme.{0}} [IsNoetherian X]
    (U : X.Opens) (F : SmallEtaleAbelianSheaf U.toScheme)
    (hF : IsConstructibleTorsion F) : IsConstructibleTorsion ((shriek U.ι).obj F) := by
  letI : CompactSpace U.toScheme := isCompact_iff_compactSpace.mp
    (TopologicalSpace.NoetherianSpace.isCompact _)
  letI : IsNoetherian U.toScheme := ⟨⟩
  obtain ⟨S, hS⟩ := ShriekConstructible.exists_global_stratification F hF
  exact isConstructibleTorsion_of_stratification
    (ShriekConstructible.extensionStratification U S)
    (ShriekConstructible.extensionStratification_lcc U F S hS)

end WeilConjectures.CurveTrace.CoefficientComplex


