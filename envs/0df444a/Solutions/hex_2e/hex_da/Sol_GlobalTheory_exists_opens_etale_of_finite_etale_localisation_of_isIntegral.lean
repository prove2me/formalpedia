-- Prove2me | solution 1 for GlobalTheory.exists_opens_etale_of_finite_etale_localisation_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:49:15.436539+00:00
-- url     : https://prove2.me/submissions/97599230-d59f-4630-ae12-cd5749990735

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_FormallyUnramifiedOfCompOfEtaleOfSurjective
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoOfIsFiniteOfUniqueLiftOfClassicalPoints
import Definitions.hex_ec.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_JacobsonClosedPointsToolsInt
import Definitions.hex_d5.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOpensEtaleOfUniqueClassicalPoints
import Theorems.hex_f5.hex_85.Thm_GlobalTheory_apply_eq_genericPoint_of_generalizingMap
import Theorems.hex_6f.hex_61.Thm_GlobalTheory_eq_of_specializes_of_locallyQuasiFinite
import Theorems.hex_24.hex_b1.Thm_GlobalTheory_TangentCrit_locallyQuasiFinite_of_formallyUnramified
import Theorems.hex_de.hex_fc.Thm_GlobalTheory_exists_mem_genericPoints_specializes
import Theorems.hex_5a.hex_0d.Thm_GlobalTheory_exists_opens_range_etale_of_comp
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth
import Theorems.hex_ce.hex_3f.Thm_GlobalTheory_geometricallyReduced_of_smooth
import Theorems.hex_e2.hex_20.Thm_GlobalTheory_isIso_of_isFinite_of_unique_lift_of_classical_points
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
local notation "OO" p:max => (Valuation.valuationSubring (Valued.v : Valuation (PadicAlgCl p) NNReal))
local notation "cPt" p:max => (IsLocalRing.closedPoint (OO p) : Sp (OO p))
local notation "gPt" p:max => spMap (ValuationSubring.subtype (OO p))
set_option backward.isDefEq.respectTransparency false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution
    (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ Sp ℤ) [Flat π] [LocallyOfFiniteType π]
    (hN : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme X) (W : Scheme.{0}) [IsIntegral W] (u : W ⟶ X)
    [LocallyOfFiniteType u] [IsDominant u] (w : W) (U : W.Opens) (hw : IsClosed ({w} : Set W))
    (hU : (U : Set W).Nonempty)
    (huniq : ∀ (p : ℕ) [Fact p.Prime] (a a' : Sp (OO p) ⟶ W), a ≫ u = a' ≫ u → a (cPt p) = w →
      spMap (IsLocalRing.residue (OO p)) ≫ a = spMap (IsLocalRing.residue (OO p)) ≫ a' →
        Set.range (gPt p ≫ a) ⊆ U → Set.range (gPt p ≫ a') ⊆ U → a = a')
    {T V : Scheme.{0}} [IsIntegral T] (g : T ⟶ X) [Etale g] (h : V ⟶ W) [Etale h] (f : V ⟶ T)
    [IsFinite f] (sq : h ≫ u = f ≫ g)
    (hmono : ∀ (Z : Scheme.{0}) (a b : Z ⟶ V), a ≫ h = b ≫ h → a ≫ f = b ≫ f → a = b)
    (v : V) (hv : h v = w)
    (hgeo : ∀ (K : Type) [Field K] (a b : Spec (.of K) ⟶ V), a ≫ f = b ≫ f →
      (a ≫ f) (IsLocalRing.closedPoint K) = f v →
        a ≫ h = b ≫ h ∧ (a ≫ h) (IsLocalRing.closedPoint K) = w) :
    ∃ V : W.Opens, w ∈ V ∧ Etale (V.ι ≫ u) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian π
  have : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian u
  have : LocallyOfFinitePresentation u :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ‹_›
  have hNT : ReciprocityTheory.ChartRestriction.G.Geo.Tor.IsNormalScheme T :=
    forall_isDomain_and_isIntegrallyClosed_stalk_of_smooth g hN
  have := geometricallyReduced_of_smooth h
  have : IsReduced V := GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian h
  have : Nonempty V := ⟨v⟩
  have hgh : ∀ z ∈ genericPoints V, h z = genericPoint W := fun z hz =>
    apply_eq_genericPoint_of_generalizingMap (Flat.generalizingMap h) hz
  have hgT : g (genericPoint T) = genericPoint X :=
    apply_eq_genericPoint_of_generalizingMap (Flat.generalizingMap g) (by rw [genericPoints_eq_singleton]; rfl)
  have := TangentCrit.locallyQuasiFinite_of_formallyUnramified g
  have := TangentCrit.locallyQuasiFinite_of_formallyUnramified h
  have hgu : u (genericPoint W) = genericPoint X := by
    apply IsGenericPoint.eq _ (genericPoint_spec X)
    have := (genericPoint_spec W).image u.continuous
    rwa [Set.image_univ, u.denseRange.closure_range] at this
  have hgf : ∀ z ∈ genericPoints V, f z = genericPoint T := fun z hz => by
    refine (eq_of_specializes_of_locallyQuasiFinite g (genericPoint_specializes _) ?_).symm
    rw [← Scheme.Hom.comp_apply, ← sq, Scheme.Hom.comp_apply, hgh z hz, hgu, hgT]
  have hvc : IsClosed ({v} : Set V) :=
    isClosed_of_subset_discrete_closed (t := h ⁻¹' {w}) (by simpa using hv)
      (h.isDiscrete_preimage_singleton w) (hw.preimage h.continuous)
  have htc : IsClosed ({f v} : Set T) := by
    simpa using f.isClosedMap _ hvc
  let U' : T.Opens := ⟨(f '' (h ⁻¹ᵁ U : Set V)ᶜ)ᶜ,
    (f.isClosedMap _ (h ⁻¹ᵁ U).isOpen.isClosed_compl).isOpen_compl⟩
  have hU' : ∀ z : V, f z ∈ U' → h z ∈ U := fun z hz => by
    by_contra H
    exact hz ⟨z, H, rfl⟩
  have hU'ne : (U' : Set T).Nonempty := by
    refine ⟨genericPoint T, ?_⟩
    rintro ⟨z, hz, e⟩
    obtain ⟨z₀, hz₀, hs⟩ := exists_mem_genericPoints_specializes z
    obtain rfl : z₀ = z :=
      eq_of_specializes_of_locallyQuasiFinite f hs ((hgf z₀ hz₀).trans e.symm)
    apply hz
    change h z₀ ∈ U
    rw [hgh z₀ hz₀]
    exact ((genericPoint_spec W).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hiso : IsIso f := by
    refine isIso_of_isFinite_of_unique_lift_of_classical_points T (g ≫ π) hNT V f hgf (f v) U'
      htc hU'ne fun p _ a a' e hc hr => ?_
    have hcl : spMap (IsLocalRing.residue (OO p))
        (IsLocalRing.closedPoint (IsLocalRing.ResidueField (OO p))) = cPt p :=
      IsLocalRing.comap_closedPoint (IsLocalRing.residue (OO p))
    obtain ⟨h₁, h₂⟩ := hgeo (IsLocalRing.ResidueField (OO p))
      (spMap (IsLocalRing.residue (OO p)) ≫ a) (spMap (IsLocalRing.residue (OO p)) ≫ a')
      (by rw [Category.assoc, e, Category.assoc])
      (by rw [Category.assoc, Scheme.Hom.comp_apply, hcl, hc])
    have hran : ∀ b : Sp (OO p) ⟶ V, b ≫ f = a ≫ f → Set.range (gPt p ≫ b ≫ h) ⊆ U := by
      rintro b hb _ ⟨z, rfl⟩
      rw [← Category.assoc, Scheme.Hom.comp_apply]
      apply hU'
      rw [← Scheme.Hom.comp_apply, Category.assoc, hb]
      exact hr ⟨z, rfl⟩
    refine hmono _ a a' (huniq p (a ≫ h) (a' ≫ h) ?_ ?_ ?_ (hran a rfl) (hran a' e.symm)) e
    · rw [Category.assoc, Category.assoc, sq, reassoc_of% e]
    · rwa [Category.assoc, Scheme.Hom.comp_apply, hcl] at h₂
    · simpa only [Category.assoc] using h₁
  have : Etale (h ≫ u) := by rw [sq]; infer_instance
  obtain ⟨V', hV', hE⟩ := exists_opens_range_etale_of_comp V W X h u
  exact ⟨V', hV'.ge ⟨v, hv⟩, hE⟩
end GlobalTheory
