-- Prove2me | Definitions.hex_17.hex_58.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceDescentDatum
-- name    : Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceDescentDatum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:32:19.515962+00:00
-- url     : https://prove2.me/theorems/175846ac-df7b-58a9-a1ce-433a4c5b49cd
-- title:
--   Blowup Sequence Descent Datum
-- statement:
--   Definitions and structural lemmas for Blowup Sequence Descent Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/ResolutionOfSingularities/EmbeddedResolution/ResolutionDescent/BlowupSequenceDescentDatum.lean

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_9b.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceBasic
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_43.hex_f4.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupFlatDescent
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_8b.hex_00.Def_Development_ResolutionOfSingularities_EmbeddedResolution_StrongResolution_SequenceIsomorphism
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Theorems.hex_e4.hex_c9.Thm_FunctorialResolution_Blowup_reesDegreeZeroEquiv_apply
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_4f.hex_0d.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChangeTowerObjZeroIso_hom
import Theorems.hex_90.hex_85.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_blowupMorphism
import Theorems.hex_1a.hex_30.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_center
import Theorems.hex_85.hex_e7.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_isoObjZero_hom
import Theorems.hex_7d.hex_44.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_length
import Theorems.hex_16.hex_54.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_baseChange_schemeAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] FunctorialResolution.Blowup.reesDegreeZeroEquiv_apply
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChangeTowerObjZeroIso_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_blowupMorphism
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_center
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_isoObjZero_hom
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_length
attribute [local simp] FunctorialResolution.EmbeddedResolution.SequenceOfBlowups.baseChange_schemeAt


set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
structure SequenceOfBlowupsDescentDatum {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W) where
  iso : ∀ i : ℕ, i ≤ t.length → (pullbackFstSchemeAt g t i ≅ pullbackSndSchemeAt g t i)
  comp_fst : ∀ (i : ℕ) (hi : i ≤ t.length),
    (iso i hi).hom ≫ pullback.fst (pullback.snd g g) (t.projectionToBase i)
      = pullback.fst (pullback.fst g g) (t.projectionToBase i)
  center_comap : ∀ (i : ℕ) (hi : i < t.length),
    ((t.center i).comap (pullback.snd (pullback.snd g g) (t.projectionToBase i))).comap
        (iso i hi.le).hom
      = (t.center i).comap (pullback.snd (pullback.fst g g) (t.projectionToBase i))
  comp_step : ∀ (i : ℕ) (hi : i < t.length),
    (iso (i + 1) (Nat.succ_le_of_lt hi)).hom ≫ t.pullbackTransitionMap (pullback.snd g g) (Nat.le_succ i)
      = t.pullbackTransitionMap (pullback.fst g g) (Nat.le_succ i) ≫ (iso i hi.le).hom
structure DescendedSchemeData {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W)
    (D : SequenceOfBlowupsDescentDatum g t) (n : ℕ) where
  X : Scheme.{u}
  str : X ⟶ Y
  gam : t.schemeAt n ⟶ X
  hsq : n ≤ t.length → IsPullback gam (t.projectionToBase n) str g
  hgam : ∀ hn : n ≤ t.length,
    (D.iso n hn).hom ≫ pullback.snd (pullback.snd g g) (t.projectionToBase n) ≫ gam
      = pullback.snd (pullback.fst g g) (t.projectionToBase n) ≫ gam
structure DescendedBlowupOfSchemeData {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W)
    (D : SequenceOfBlowupsDescentDatum g t) (n : ℕ) (P : DescendedSchemeData g t D n) where
  next : DescendedSchemeData g t D (n + 1)
  down : next.X ⟶ P.X
  cen : P.X.IdealSheafData
  hblow : n < t.length → Blowup.IsBlowupAlongIdealSheaf down cen
  hpb : n < t.length → IsPullback next.gam (t.transitionMapSucc n) down P.gam
  hcen : n < t.length → t.center n = cen.comap P.gam
def descendedSchemeDataZero {W Y : Scheme.{u}} (g : W ⟶ Y) (t : SequenceOfBlowups W)
    (D : SequenceOfBlowupsDescentDatum g t) : DescendedSchemeData g t D 0 where
  X := Y
  str := 𝟙 Y
  gam := t.projectionToBase 0 ≫ g
  hsq := fun _ => (IsPullback.of_horiz_isIso ⟨by simp⟩).flip
  hgam := fun h0 => by
    have c1 : pullback.fst (pullback.fst g g) (t.projectionToBase 0) ≫ pullback.fst g g
        = pullback.snd (pullback.fst g g) (t.projectionToBase 0) ≫ t.projectionToBase 0 := pullback.condition
    have c2 : pullback.fst (pullback.snd g g) (t.projectionToBase 0) ≫ pullback.snd g g
        = pullback.snd (pullback.snd g g) (t.projectionToBase 0) ≫ t.projectionToBase 0 := pullback.condition
    have c3 : pullback.fst g g ≫ g = pullback.snd g g ≫ g := pullback.condition
    have hf := D.comp_fst 0 h0
    calc (D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.projectionToBase 0) ≫
          (t.projectionToBase 0 ≫ g)
        = ((D.iso 0 h0).hom ≫ pullback.snd (pullback.snd g g) (t.projectionToBase 0) ≫
            t.projectionToBase 0) ≫ g := by
          simp only [Category.assoc]
      _ = (pullback.fst (pullback.fst g g) (t.projectionToBase 0) ≫ pullback.snd g g) ≫ g := by
          rw [← c2, ← Category.assoc, hf]
      _ = (pullback.fst (pullback.fst g g) (t.projectionToBase 0) ≫ pullback.fst g g) ≫ g := by
          rw [Category.assoc, Category.assoc, c3]
      _ = pullback.snd (pullback.fst g g) (t.projectionToBase 0) ≫ (t.projectionToBase 0 ≫ g) := by
          rw [c1, Category.assoc]
def descendedBlowupAt {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (D : SequenceOfBlowupsDescentDatum g t)
    (n : ℕ) (P : DescendedSchemeData g t D n) : DescendedBlowupOfSchemeData g t D n P :=
  if hn : n < t.length then
    let S := descendedBlowupData g t hn P.str P.gam (P.hsq hn.le) (D.iso n hn.le)
      (D.iso (n + 1) (Nat.succ_le_of_lt hn)) (D.comp_step n hn) (D.center_comap n hn)
      (D.comp_fst n hn.le) (P.hgam hn.le)
    { next :=
        { X := S.total
          str := S.totalStruct
          gam := S.totalComparison
          hsq := fun _ => S.isPullback_base
          hgam := fun _ => S.hom_comparison }
      down := S.down
      cen := S.totalCenter
      hblow := fun _ => S.isBlowup_down
      hpb := fun _ => S.isPullback_sq
      hcen := fun _ => S.center_comap.symm }
  else
    { next :=
        { X := t.schemeAt (n + 1)
          str := t.projectionToBase (n + 1) ≫ g
          gam := 𝟙 (t.schemeAt (n + 1))
          hsq := fun hle => absurd (Nat.lt_of_succ_le hle) hn
          hgam := fun hle => absurd (Nat.lt_of_succ_le hle) hn }
      down := t.transitionMapSucc n ≫ P.gam
      cen := ⊤
      hblow := fun hlt => absurd hlt hn
      hpb := fun hlt => absurd hlt hn
      hcen := fun hlt => absurd hlt hn }
def descendedSchemeDataAt {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (D : SequenceOfBlowupsDescentDatum g t)
    (n : ℕ) : DescendedSchemeData g t D n :=
  Nat.rec (motive := fun m => DescendedSchemeData g t D m) (descendedSchemeDataZero g t D)
    (fun m P => (descendedBlowupAt g t D m P).next) n
def descendedSchemeAt {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (D : SequenceOfBlowupsDescentDatum g t)
    (n : ℕ) : Scheme.{u} :=
  (descendedSchemeDataAt g t D n).X
def descendedBlowupMorphism {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (D : SequenceOfBlowupsDescentDatum g t)
    (n : ℕ) : descendedSchemeAt g t D (n + 1) ⟶ descendedSchemeAt g t D n :=
  (descendedBlowupAt g t D n (descendedSchemeDataAt g t D n)).down
def descendedTower {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (D : SequenceOfBlowupsDescentDatum g t) :
    ℕᵒᵖ ⥤ Scheme.{u} :=
  Functor.ofOpSequence (descendedBlowupMorphism g t D)
def descendedSequenceOfBlowups {W Y : Scheme.{u}} (g : W ⟶ Y) [AlgebraicGeometry.Flat g]
    [AlgebraicGeometry.QuasiCompact g] (t : SequenceOfBlowups W) (D : SequenceOfBlowupsDescentDatum g t) :
    SequenceOfBlowups Y where
  length := t.length
  tower := descendedTower g t D
  isoZero := Iso.refl Y
  center := fun i => (descendedBlowupAt g t D i (descendedSchemeDataAt g t D i)).cen
  isBlowup := fun i hi => by
    have hmap : (descendedTower g t D).map (homOfLE (Nat.le_succ i)).op = descendedBlowupMorphism g t D i :=
      Functor.ofOpSequence_map_homOfLE_succ (descendedBlowupMorphism g t D) i
    rw [hmap]
    exact (descendedBlowupAt g t D i (descendedSchemeDataAt g t D i)).hblow hi
end FunctorialResolution.EmbeddedResolution


