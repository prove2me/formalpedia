-- Prove2me | solution 1 for FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality.smoothPullbackTriple_coverTriple_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:47:02.575103+00:00
-- url     : https://prove2.me/submissions/b0709bfa-ed5c-4f98-8827-9e5e6b38b6dd

import Mathlib
import Definitions.hex_f3.hex_6f.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IteratedBlowups_BlowupSequenceRelations
import Definitions.hex_59.hex_01.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossings
import Definitions.hex_36.hex_25.Def_Development_ResolutionOfSingularities_EmbeddedResolution_EtaleCoordinates_StrictNormalCrossingsSmoothBaseChange
import Definitions.hex_49.hex_ba.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_IdealSheafOrder
import Definitions.hex_30.hex_ad.Def_Development_ResolutionOfSingularities_EmbeddedResolution_DerivativeIdeal_OrderPullback
import Definitions.hex_e6.hex_55.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatBaseChange
import Definitions.hex_9f.hex_19.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_BlowupSequenceFlatDescent
import Definitions.hex_25.hex_fd.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemovalBaseChange
import Definitions.hex_32.hex_1d.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_IsoBlowupRemoval
import Definitions.hex_a9.hex_83.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceIsomorphism
import Definitions.hex_a3.hex_5e.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionDescent_PullbackBlowupSequenceComposition
import Definitions.hex_f1.hex_a1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_MaxContactHypersurface
import Definitions.hex_3b.hex_ce.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheaf
import Definitions.hex_b3.hex_5c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_MaximalContactHypersurfaces_TunedSheafBasic
import Definitions.hex_16.hex_6c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReductionProperties
import Definitions.hex_ad.hex_15.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MonomialCase_BoundaryRelabeling
import Definitions.hex_4b.hex_a0.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_LowerDimReductionSmoothPullback
import Definitions.hex_6e.hex_4c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactGeometryHypotheses
import Definitions.hex_c7.hex_46.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactReduction
import Definitions.hex_65.hex_3c.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparation
import Definitions.hex_74.hex_0b.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactResolution
import Definitions.hex_6c.hex_c6.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DescentHypotheses
import Definitions.hex_d9.hex_b1.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_DerivedAndCoverTriples
import Definitions.hex_ba.hex_14.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_IteratedStrictTransformPullback
import Definitions.hex_c1.hex_22.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_FaithfullyFlatDescent
import Definitions.hex_9f.hex_04.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCover
import Definitions.hex_7c.hex_9a.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_MaxContactCoverProperties
import Definitions.hex_aa.hex_df.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_BoundarySeparationBaseChange
import Definitions.hex_d8.hex_82.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_BlowupSequenceData
import Definitions.hex_c0.hex_78.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_Append
import Definitions.hex_cb.hex_02.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_IdealBlowupSequence
import Definitions.hex_c5.hex_ab.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_MarkedBlowupSequence_MarkedSequenceOfBlowups
import Definitions.hex_d0.hex_78.Def_Development_ResolutionOfSingularities_Foundations_BlowupUniversalProperty
import Definitions.hex_88.hex_bf.Def_Development_ResolutionOfSingularities_EmbeddedResolution_ResolutionOfSingularities
import Definitions.hex_04.hex_34.Def_Development_ResolutionOfSingularities_EmbeddedResolution_IdealPrincipalization_OrderReduction_RemoveUnitIdeals
import Theorems.hex_2b.hex_dc.Thm_FunctorialResolution_EmbeddedResolution_MaxContactFunctoriality_removeUnitIdeals_map_comap_removeUnitIdeals
import Theorems.hex_1f.hex_5c.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_symm
import Theorems.hex_2d.hex_b5.Thm_FunctorialResolution_EmbeddedResolution_MarkedIdealWithBoundary_SameNontrivialBoundary_trans
import Theorems.hex_78.hex_ba.Thm_FunctorialResolution_EmbeddedResolution_MaxContactReduction_dropTrivialBoundary_boundary
import Theorems.hex_8f.hex_2e.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_symm
import Theorems.hex_a0.hex_7b.Thm_FunctorialResolution_EmbeddedResolution_SequenceOfBlowups_Isomorphic_trans
import Theorems.hex_16.hex_f9.Thm_FunctorialResolution_EmbeddedResolution_balancedTunedSheaf_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
namespace FunctorialResolution.EmbeddedResolution
namespace MaxContactFunctoriality
private theorem map_comap_map_comap {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (L : List Z.IdealSheafData) :
    List.map (fun D => D.comap f) (List.map (fun D => D.comap g) L)
      = List.map (fun D => D.comap (f ≫ g)) L := by
  rw [List.map_map]
  exact List.map_congr_left (fun D _ => (Scheme.IdealSheafData.comap_comp D f g).symm)
private theorem dropTrivialBoundary_boundary_eq_removeUnitIdeals (T : MarkedIdealWithBoundary.{u}) :
    (MaxContactReduction.dropTrivialBoundary T).boundary = removeUnitIdeals T.boundary := by
  rw [MaxContactReduction.dropTrivialBoundary_boundary]
  exact List.filter_congr (fun D _ => congrArg _ (Subsingleton.elim _ _))
private theorem removeUnitIdeals_eq_of_sameNontrivialBoundary {X : Scheme.{u}} {L L' : List X.IdealSheafData}
    (hL : MarkedIdealWithBoundary.SameNontrivialBoundary L L') : removeUnitIdeals L = removeUnitIdeals L' := by
  have hdn : ∀ D : X.IdealSheafData,
      (@decide (D ≠ ⊤) (Classical.propDecidable _))
        = !(@decide (D = ⊤) (Classical.propDecidable _)) :=
    fun D => @decide_not (D = ⊤) (Classical.propDecidable _) (Classical.propDecidable _)
  have hL' : List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L
      = List.filter (fun D : X.IdealSheafData =>
        !(@decide (D = ⊤) (Classical.propDecidable _))) L' := hL
  have h1 : removeUnitIdeals L = List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L :=
    List.filter_congr (fun D _ => hdn D)
  have h2 : List.filter (fun D : X.IdealSheafData =>
      !(@decide (D = ⊤) (Classical.propDecidable _))) L' = removeUnitIdeals L' :=
    List.filter_congr (fun D _ => (hdn D).symm)
  exact h1.trans (hL'.trans h2)
private theorem removeUnitIdeals_map_comap_congr {X Y : Scheme.{u}} (g : X ⟶ Y)
    {L L' : List Y.IdealSheafData}
    (hL : removeUnitIdeals L = removeUnitIdeals L') :
    removeUnitIdeals (List.map (fun D => D.comap g) L)
      = removeUnitIdeals (List.map (fun D => D.comap g) L') := by
  rw [← removeUnitIdeals_map_comap_removeUnitIdeals g L, ← removeUnitIdeals_map_comap_removeUnitIdeals g L', hL]
private theorem markedIdealWithBoundary_mk_congr {k : Type u} [fk : Field k] {Z : Scheme.{u}}
    {p₁ p₂ : Z ⟶ Spec (CommRingCat.of k)} {I₁ I₂ : Z.IdealSheafData} {m₁ m₂ : ℕ}
    {b₁ b₂ : List Z.IdealSheafData}
    (hp : p₁ = p₂) (hI : I₁ = I₂) (hm : m₁ = m₂) (hb : b₁ = b₂) :
    ({ base := k, instField := fk, scheme := Z, structMap := p₁, ideal := I₁, mult := m₁,
        boundary := b₁ } : MarkedIdealWithBoundary.{u}) =
      { base := k, instField := fk, scheme := Z, structMap := p₂, ideal := I₂, mult := m₂,
        boundary := b₂ } := by
  subst hp; subst hI; subst hm; subst hb; rfl
end MaxContactFunctoriality
end FunctorialResolution.EmbeddedResolution
end
end

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry
noncomputable section
open FunctorialResolution FunctorialResolution.EmbeddedResolution
open FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
namespace FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
theorem _root_.solution (T : MarkedIdealWithBoundary.{u}) {Y : Scheme.{u}}
    (qY : Y ⟶ Spec (CommRingCat.of T.base)) (h : Y ⟶ T.scheme)
    [AlgebraicGeometry.Smooth h]
    (hq : h ≫ T.structMap = qY)
    (E' : List Y.IdealSheafData)
    (hE : MarkedIdealWithBoundary.SameNontrivialBoundary (T.pullbackAlong Y qY h).boundary E')
    (htrimv : (MaxContactReduction.dropTrivialBoundary T).IsAdmissible)
    (hpbv : (dropTrivialBoundaryPullback T qY h E').IsAdmissible)
    [AlgebraicGeometry.Surjective (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T qY h E') hpbv)]
    [AlgebraicGeometry.Surjective
      (Limits.pullback.fst (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T qY h E') hpbv ≫ h)
        (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))] :
    smoothPullbackTriple (MaxContactCoverData.coverTriple (dropTrivialBoundaryPullback T qY h E') hpbv)
        (Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T qY h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)) =
      smoothPullbackTriple (MaxContactCoverData.coverTriple (MaxContactReduction.dropTrivialBoundary T) htrimv)
        (Limits.pullback.snd
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T qY h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)) := by
  subst hq
  have hcond :
      Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
      = Limits.pullback.snd
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv := Limits.pullback.condition
  have hcond2 :
      (Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv) ≫ h
      = Limits.pullback.snd
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv :=
    (Category.assoc _ _ _).trans hcond
  have hti : MaxContactCoverData.balancedTunedIdeal (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv
      = (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap h := by
    have : AlgebraicGeometry.Smooth T.structMap := htrimv.smooth
    have : AlgebraicGeometry.LocallyOfFiniteType T.structMap := htrimv.locallyOfFiniteType
    have : AlgebraicGeometry.LocallyOfFiniteType (h ≫ T.structMap) := hpbv.locallyOfFiniteType
    exact balancedTunedSheaf_comap T.base T.structMap h T.ideal T.mult
  have hsmC := congrArg (fun φ => φ ≫ T.structMap) hcond2
  have hsm :
      Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫
          (h ≫ T.structMap))
      = Limits.pullback.snd
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
        (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv ≫ T.structMap) :=
    (Category.assoc _ _ _).symm.trans
      ((Category.assoc _ _ _).symm.trans (hsmC.trans (Category.assoc _ _ _)))
  have i1 := congrArg (fun J => (J.comap
      (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv)).comap
      (Limits.pullback.fst
        (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
        (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))) hti
  have i2 :
      (((MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap h).comap
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv)).comap
        (Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
      = (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
        (Limits.pullback.fst
            (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)) :=
    (congrArg (fun J => J.comap
        (Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)))
      (Scheme.IdealSheafData.comap_comp
        (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv)
        (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv)
        h).symm).trans
      (Scheme.IdealSheafData.comap_comp
        (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv) _ _).symm
  have i3 := congrArg
      (fun φ => (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap φ) hcond
  have i4 :
      (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
          (Limits.pullback.snd
              (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
              (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
            MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)
      = ((MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)).comap
        (Limits.pullback.snd
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
    Scheme.IdealSheafData.comap_comp
      (MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv) _ _
  have hideal :
      ((MaxContactCoverData.balancedTunedIdeal (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv).comap
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv)).comap
        (Limits.pullback.fst
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
      = ((MaxContactCoverData.balancedTunedIdeal (MaxContactReduction.dropTrivialBoundary T) htrimv).comap
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)).comap
        (Limits.pullback.snd
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)) :=
    i1.trans (i2.trans (i3.trans i4))
  have hE'' : removeUnitIdeals E' = removeUnitIdeals (List.map (fun D => D.comap h) T.boundary) :=
    (removeUnitIdeals_eq_of_sameNontrivialBoundary hE).symm
  have b1 :
      List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
          (removeUnitIdeals E'))
      = List.map (fun D => D.comap
          (Limits.pullback.fst
              (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
              (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
            MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
          (removeUnitIdeals E') := map_comap_map_comap _ _ _
  have hb :
      removeUnitIdeals (List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
          (removeUnitIdeals E')))
      = removeUnitIdeals (List.map (fun D => D.comap
          (Limits.pullback.snd
            (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
          (MaxContactReduction.dropTrivialBoundary T).boundary)) :=
    calc removeUnitIdeals (List.map (fun D => D.comap
          (Limits.pullback.fst
            (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)))
        (List.map (fun D => D.comap
          (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
          (removeUnitIdeals E')))
        = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
            (removeUnitIdeals E')) := congrArg removeUnitIdeals b1
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
            E') := removeUnitIdeals_map_comap_removeUnitIdeals _ _
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.fst
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv))
            (List.map (fun D => D.comap h) T.boundary)) := removeUnitIdeals_map_comap_congr _ hE''
      _ = removeUnitIdeals (List.map (fun D => D.comap
            ((Limits.pullback.fst
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv) ≫ h))
            T.boundary) := congrArg removeUnitIdeals (map_comap_map_comap _ h _)
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
            T.boundary) :=
          congrArg (fun φ => removeUnitIdeals (List.map (fun D => D.comap φ) T.boundary)) hcond2
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
            (removeUnitIdeals T.boundary)) := (removeUnitIdeals_map_comap_removeUnitIdeals _ _).symm
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
            (MaxContactReduction.dropTrivialBoundary T).boundary) :=
          congrArg (fun L => removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
                (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
                (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv) ≫
              MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)) L))
            (dropTrivialBoundary_boundary_eq_removeUnitIdeals T).symm
      _ = removeUnitIdeals (List.map (fun D => D.comap
            (Limits.pullback.snd
              (MaxContactCoverData.coverMap (dropTrivialBoundaryPullback T (h ≫ T.structMap) h E') hpbv ≫ h)
              (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv)))
          (List.map (fun D => D.comap
            (MaxContactCoverData.coverMap (MaxContactReduction.dropTrivialBoundary T) htrimv))
            (MaxContactReduction.dropTrivialBoundary T).boundary)) :=
          congrArg removeUnitIdeals (map_comap_map_comap _ _ _).symm
  exact markedIdealWithBoundary_mk_congr hsm hideal rfl hb
end FunctorialResolution.EmbeddedResolution.MaxContactFunctoriality
