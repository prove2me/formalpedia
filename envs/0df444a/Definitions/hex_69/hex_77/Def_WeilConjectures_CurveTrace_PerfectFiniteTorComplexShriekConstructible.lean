-- Prove2me | Definitions.hex_69.hex_77.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructible
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexShriekConstructible
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T08:59:15.653146+00:00
-- url     : https://prove2.me/theorems/69772b79-37d3-565a-9659-fe921df93cbe
-- title:
--   Stratifications extended by zero
-- statement:
--   For a noetherian $X$ and an open $U$: `extensionStratification U S`: a constructible stratification of $U$ together with the complement; if $F$ is finite locally constant on the strata of $S$, then $U_!F$ is finite locally constant on the strata of the extension.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 800000`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 71.3 (tag 09YR): a sheaf whose restrictions to the strata of a finite constructible covering are constructible is constructible, p. 117. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_21.hex_f1.Def_FiniteFields_Etale_ConstructibleSerreComplement
import Definitions.hex_15.hex_44.Def_FiniteFields_Etale_StratificationComplement
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_cc.hex_dd.Def_WeilConjectures_Etale_FiniteBaseChange
import Definitions.hex_be.hex_6d.Def_WeilConjectures_Etale_FiniteEtaleAlgebraSplitting
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers
import Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stratifications extended by zero -/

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

/-- A stratification of an open extended by its closed complement. -/
def extensionStratification {X : Scheme.{0}} [IsNoetherian X] (U : X.Opens)
    (S : ConstructibleEtaleStratification U.toScheme) : ConstructibleEtaleStratification X where
  ι := Option S.ι
  stratum o := Option.rec (complScheme U) S.stratum o
  map o := Option.rec (motive := fun o => Option.rec (complScheme U) S.stratum o ⟶ X)
    (complι U) (fun i => S.map i ≫ U.ι) o
  map_isImmersion o := by
    cases o with
    | none => change IsImmersion (complι U); infer_instance
    | some i => change IsImmersion (S.map i ≫ U.ι); infer_instance
  range_constructible' o := by
    cases o with
    | none => exact isConstructible_of_isLocallyClosed (complι U).isLocallyClosed_range
    | some i => exact isConstructible_of_isLocallyClosed (S.map i ≫ U.ι).isLocallyClosed_range
  pairwise_disjoint' := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · refine Set.disjoint_left.2 ?_
      rintro y hy ⟨w, rfl⟩
      rw [range_complι] at hy
      exact hy ((Scheme.Opens.range_ι U).subset ⟨S.map j w, by simp only [Scheme.Hom.comp_apply]⟩)
    · refine Set.disjoint_left.2 ?_
      rintro y ⟨w, rfl⟩ hy
      rw [range_complι] at hy
      exact hy ((Scheme.Opens.range_ι U).subset ⟨S.map i w, by simp only [Scheme.Hom.comp_apply]⟩)
    · have hij' : i ≠ j := fun he => hij (by cases he; rfl)
      refine Set.disjoint_left.2 ?_
      rintro y ⟨w, rfl⟩ ⟨w', hw'⟩
      simp only [Scheme.Hom.comp_apply] at hw'
      have hww' : S.map j w' = S.map i w := U.ι.isOpenEmbedding.injective hw'
      exact Set.disjoint_left.1 (S.pairwise_disjoint hij') ⟨w, rfl⟩ ⟨w', hww'⟩
  iUnion_range' := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    by_cases hy : y ∈ (U : Set X)
    · let w : U.toScheme := ⟨y, hy⟩
      have hw : w ∈ ⋃ i, Set.range (S.map i) := by rw [S.iUnion_range]; trivial
      obtain ⟨i, w', hw'⟩ := Set.mem_iUnion.mp hw
      refine ⟨some i, w', ?_⟩
      change U.ι (S.map i w') = y
      rw [hw']
      rfl
    · refine ⟨none, ?_⟩
      change y ∈ Set.range (complι U)
      rw [range_complι]
      exact hy

theorem extensionStratification_lcc {X : Scheme.{0}} [IsNoetherian X] (U : X.Opens)
    (F : SmallEtaleAbelianSheaf U.toScheme)
    (S : ConstructibleEtaleStratification U.toScheme)
    (hS : ∀ i, IsFiniteLocallyConstant ((smallEtalePullback (S.map i)).obj F))
    (i : (extensionStratification U S).ι) :
    IsFiniteLocallyConstant ((smallEtalePullback ((extensionStratification U S).map i)).obj
      ((shriek U.ι).obj F)) := by
  cases i with
  | none =>
    change IsFiniteLocallyConstant ((smallEtalePullback (complι U)).obj ((shriek U.ι).obj F))
    exact (isFiniteLocallyConstant_iso (isZero_pullback_shriek U.ι (complι U) F).isoZero).mpr
      (isFiniteLocallyConstant_zero _)
  | some i =>
    change IsFiniteLocallyConstant ((smallEtalePullback (S.map i ≫ U.ι)).obj ((shriek U.ι).obj F))
    let e : (smallEtalePullback U.ι).obj ((shriek U.ι).obj F) ≅ F :=
      ((restrIsoPullback U.ι).app _).symm ≪≫ (asIso ((shriekAdj U.ι).unit.app F)).symm
    exact (isFiniteLocallyConstant_iso
      ((smallEtalePullbackComp (S.map i) U.ι).app _ ≪≫
        (smallEtalePullback (S.map i)).mapIso e)).mpr (hS i)

end ShriekConstructible

end WeilConjectures.CurveTrace.CoefficientComplex


