-- Prove2me | Definitions.hex_e6.hex_a7.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartPushforward
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_ChartPushforward
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T15:44:16.972913+00:00
-- url     : https://prove2.me/theorems/e6a75de4-6d9a-516b-8473-f883e7c741a7
-- title:
--   Chart Pushforward
-- statement:
--   Definitions and structural lemmas for Chart Pushforward, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/ChartPushforward.lean

import Mathlib
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_95.hex_22.Def_Development_ResolutionOfSingularities_Foundations_Blowup_StrictTransform
import Definitions.hex_21.hex_80.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_ClosedEmbedding_StrictTransformClosedImmersion
import Definitions.hex_a3.hex_da.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_DetachedLocus
import Definitions.hex_fc.hex_87.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedBlowupSequence
import Definitions.hex_7e.hex_dc.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_StrictTransformTower
import Definitions.hex_3b.hex_b8.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_EmbeddedStrictTransform
import Theorems.hex_7f.hex_47.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_succ
import Theorems.hex_ec.hex_5a.Thm_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransformIdeal_zero
import Theorems.hex_8d.hex_5f.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_isNoetherian_schemeAt
import Theorems.hex_02.hex_c5.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_succ
import Theorems.hex_ec.hex_88.Thm_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransformIdeal_zero
import Theorems.hex_71.hex_93.Thm_FunctorialResolution_EmbeddedResolution_imageIdealSheaf_eq_ker
import Theorems.hex_40.hex_59.Thm_FunctorialResolution_EmbeddedResolution_map_strictTransform_eq_strictTransform_map
import Theorems.hex_b6.hex_64.Thm_P2M_FunctorialResolution_EmbeddedResolution_AffineSpacePrincipalizationData_strictTransform__eq_subscheme__a25c28be5dce
import Theorems.hex_3b.hex_9b.Thm_P2M_FunctorialResolution_EmbeddedResolution_EmbeddedBlowupSequence_strictTransform__eq_subscheme__367255c1349a
import Theorems.hex_0e.hex_0b.Thm_P2M_FunctorialResolution_EmbeddedResolution_map_eq_ker_subscheme__comp_8e2f1045f336
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.AffineSpacePrincipalizationData.strictTransformIdeal_zero
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_succ
attribute [local simp] FunctorialResolution.EmbeddedResolution.EmbeddedBlowupSequence.strictTransformIdeal_zero


set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry TopologicalSpace
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
def subschemeIsoOfEq {V : Scheme.{u}} {I J : V.IdealSheafData} (h : I = J) :
    I.subscheme ≅ J.subscheme :=
  eqToIso (congrArg (fun K : V.IdealSheafData => K.subscheme) h)
variable {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
  {pY : Y ⟶ Spec (CommRingCat.of k)} [AlgebraicGeometry.LocallyOfFiniteType pY]
structure ChartPushforward (S S' : EmbeddedBlowupSequence k Y pY) where
  ambientMap : S.ambient ⟶ S'.ambient
  isClosedImmersion_ambientMap : AlgebraicGeometry.IsClosedImmersion ambientMap
  emb_ambientMap : S.emb ≫ ambientMap = S'.emb
  len_eq : S.length = S'.length
  levelMap : ∀ i : ℕ, i ≤ S'.length → (S.schemeAt i ⟶ S'.schemeAt i)
  isClosedImmersion_levelMap :
    ∀ (i : ℕ) (hi : i ≤ S'.length), AlgebraicGeometry.IsClosedImmersion (levelMap i hi)
  levelMap_zero :
    levelMap 0 (Nat.zero_le _) ≫ S'.ambientSeq.isoZero.hom =
      S.ambientSeq.isoZero.hom ≫ ambientMap
  levelMap_blowdown :
    ∀ (i : ℕ) (hi : i < S'.length),
      levelMap (i + 1) hi ≫ S'.blowdown i = S.blowdown i ≫ levelMap i hi.le
  ambientCenter_eq :
    ∀ (i : ℕ) (hi : i < S'.length),
      S'.ambientCenter i = imageIdealSheaf (levelMap i hi.le) (S.ambientCenter i)
  ker_levelMap_succ :
    ∀ (i : ℕ) (hi : i < S'.length),
      (levelMap (i + 1) hi).ker =
        Blowup.strictTransform (S'.blowdown i) (S'.ambientCenter i) (levelMap i hi.le).ker
namespace ChartPushforward
section
variable {S S' : EmbeddedBlowupSequence k Y pY}
instance instIsClosedImmersionAmbientMap (P : ChartPushforward S S') :
    AlgebraicGeometry.IsClosedImmersion P.ambientMap :=
  P.isClosedImmersion_ambientMap
instance instIsClosedImmersionLevelMap (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.length) :
    AlgebraicGeometry.IsClosedImmersion (P.levelMap i hi) :=
  P.isClosedImmersion_levelMap i hi
theorem le_length (P : ChartPushforward S S') {i : ℕ} (hi : i ≤ S'.length) : i ≤ S.length :=
  hi.trans_eq P.len_eq.symm
end
section
variable (S S' : EmbeddedBlowupSequence k Y pY) (f : S.ambient ⟶ S'.ambient)
  [AlgebraicGeometry.IsClosedImmersion f]
theorem isClosedImmersion_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i ≤ S'.length) :
    AlgebraicGeometry.IsClosedImmersion (h.2.choose i (hi.trans_eq h.1.symm)) :=
  h.2.choose_spec.1 i (hi.trans_eq h.1.symm)
theorem isoObjZero_comm_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) :
    h.2.choose 0 ((Nat.zero_le S'.length).trans_eq h.1.symm) ≫ S'.ambientSeq.isoZero.hom =
      S.ambientSeq.isoZero.hom ≫ f := by
  exact h.2.choose_spec.2.1
theorem blowdown_comm_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.length) :
    h.2.choose (i + 1) (hi.trans_eq h.1.symm) ≫ S'.blowdown i =
      S.blowdown i ≫ h.2.choose i (hi.le.trans_eq h.1.symm) :=
  h.2.choose_spec.2.2.1 i (hi.trans_eq h.1.symm)
theorem ambientCenter_eq_imageIdealSheaf_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.length) :
    S'.ambientCenter i =
      imageIdealSheaf (h.2.choose i (hi.le.trans_eq h.1.symm)) (S.ambientCenter i) :=
  h.2.choose_spec.2.2.2.1 i (hi.trans_eq h.1.symm)
theorem ker_succ_eq_strictTransform_of_isPushforwardBlowupSeq
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) (i : ℕ) (hi : i < S'.length) :
    (h.2.choose (i + 1) (hi.trans_eq h.1.symm)).ker =
      Blowup.strictTransform (S'.blowdown i) (S'.ambientCenter i)
        (h.2.choose i (hi.le.trans_eq h.1.symm)).ker :=
  h.2.choose_spec.2.2.2.2 i (hi.trans_eq h.1.symm)
def ofIsPushforwardSeq (hemb : S.emb ≫ f = S'.emb)
    (h : IsPushforwardBlowupSeq f S.ambientSeq S'.ambientSeq) : ChartPushforward S S' where
  ambientMap := f
  isClosedImmersion_ambientMap := inferInstance
  emb_ambientMap := hemb
  len_eq := h.1
  levelMap := fun i hi => h.2.choose i (hi.trans_eq h.1.symm)
  isClosedImmersion_levelMap := fun i hi => isClosedImmersion_of_isPushforwardBlowupSeq S S' f h i hi
  levelMap_zero := isoObjZero_comm_of_isPushforwardBlowupSeq S S' f h
  levelMap_blowdown := fun i hi => blowdown_comm_of_isPushforwardBlowupSeq S S' f h i hi
  ambientCenter_eq := fun i hi => ambientCenter_eq_imageIdealSheaf_of_isPushforwardBlowupSeq S S' f h i hi
  ker_levelMap_succ := fun i hi => ker_succ_eq_strictTransform_of_isPushforwardBlowupSeq S S' f h i hi
end
section
variable {S S' : EmbeddedBlowupSequence k Y pY}
theorem map_strictTransformIdeal_levelMap {T T' : EmbeddedBlowupSequence k Y pY}
    (P : ChartPushforward T T') (i : ℕ) :
    ∀ hi : i ≤ T'.length, (T.strictTransformIdeal i).map (P.levelMap i hi) = T'.strictTransformIdeal i := by
  induction i with
  | zero =>
    intro hi
    have key : T.ambientSeq.isoZero.inv ≫ P.levelMap 0 hi
        = P.ambientMap ≫ T'.ambientSeq.isoZero.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← P.levelMap_zero, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    have hcomp : (T.emb ≫ T.ambientSeq.isoZero.inv) ≫ P.levelMap 0 hi
        = T'.emb ≫ T'.ambientSeq.isoZero.inv := by
      rw [Category.assoc, key, ← Category.assoc, P.emb_ambientMap]
    rw [EmbeddedBlowupSequence.strictTransformIdeal_zero, EmbeddedBlowupSequence.strictTransformIdeal_zero, ← Scheme.Hom.ker_comp, hcomp]
  | succ n ih =>
    intro hi
    have hn : n < T'.length := Nat.lt_of_succ_le hi
    have : AlgebraicGeometry.IsNoetherian (T.schemeAt (n + 1)) :=
      T.isNoetherian_schemeAt (n + 1) (P.le_length hi)
    have : AlgebraicGeometry.IsNoetherian (T'.schemeAt (n + 1)) :=
      T'.isNoetherian_schemeAt (n + 1) hi
    have hsq : P.levelMap (n + 1) hi ≫ T'.blowdown n = T.blowdown n ≫ P.levelMap n hn.le :=
      P.levelMap_blowdown n hn
    have hcenter : (T.ambientCenter n).map (P.levelMap n hn.le) = T'.ambientCenter n := by
      rw [map_eq_ker_subschemeι_comp, P.ambientCenter_eq n hn, imageIdealSheaf_eq_ker]
    have hker : Scheme.Hom.ker (P.levelMap (n + 1) hi)
        = Blowup.strictTransform (T'.blowdown n) ((T.ambientCenter n).map (P.levelMap n hn.le))
            (Scheme.Hom.ker (P.levelMap n hn.le)) := by
      rw [hcenter]
      exact P.ker_levelMap_succ n hn
    have hmain := map_strictTransform_eq_strictTransform_map (P.levelMap n hn.le)
      (T.ambientCenter n) (T.strictTransformIdeal n) (T.blowdown n) (T'.blowdown n)
      (P.levelMap (n + 1) hi) hsq hker
    rw [EmbeddedBlowupSequence.strictTransformIdeal_succ, EmbeddedBlowupSequence.strictTransformIdeal_succ, hmain, ih hn.le, hcenter]
theorem exists_strictTransform_iso (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.length) :
    ∃ e : S.strictTransform i ≅ S'.strictTransform i,
      e.hom ≫ S'.strictTransformι i = S.strictTransformι i ≫ P.levelMap i hi := by
  have hmap := map_strictTransformIdeal_levelMap P i hi
  have hA : Scheme.Hom.ker (S.strictTransformι i) = S.strictTransformIdeal i := by
    rw [S.strictTransformι_eq_subschemeι]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have hA' : Scheme.Hom.ker (S'.strictTransformι i) = S'.strictTransformIdeal i := by
    rw [S'.strictTransformι_eq_subschemeι]
    exact Scheme.IdealSheafData.ker_subschemeι _
  have : AlgebraicGeometry.IsClosedImmersion (S.strictTransformι i ≫ P.levelMap i hi) := inferInstance
  have hker : Scheme.Hom.ker (S'.strictTransformι i) = Scheme.Hom.ker (S.strictTransformι i ≫ P.levelMap i hi) := by
    rw [Scheme.Hom.ker_comp, hA, hA', hmap]
  have := AlgebraicGeometry.IsClosedImmersion.isIso_lift (S'.strictTransformι i)
    (S.strictTransformι i ≫ P.levelMap i hi) hker
  refine ⟨asIso (AlgebraicGeometry.IsClosedImmersion.lift (S'.strictTransformι i)
    (S.strictTransformι i ≫ P.levelMap i hi) (le_of_eq hker)), ?_⟩
  rw [asIso_hom, AlgebraicGeometry.IsClosedImmersion.lift_fac]
def strictTransformIso (P : ChartPushforward S S') (i : ℕ) (hi : i ≤ S'.length) :
    S.strictTransform i ≅ S'.strictTransform i :=
  (P.exists_strictTransform_iso i hi).choose
end
end ChartPushforward
end FunctorialResolution.EmbeddedResolution
end


