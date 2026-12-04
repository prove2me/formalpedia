-- Prove2me | solution 1 for OAI.PiExponent.WeightedPullbackDegree.pullback_supportBound
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:33:11.357917+00:00
-- url     : https://prove2.me/submissions/235c6e98-cf1f-48aa-8e03-99d19e6e2f37

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
import Definitions.hex_98.hex_9f.Def_PiBaseB_Ampleness_AdmissibleBlowupGeometry
import Theorems.hex_4e.hex_16.Thm_OAI_PiExponent_GlobalPolynomialWeightedBound_coefficient_bound_q68
import Theorems.hex_c8.hex_e2.Thm_OAI_PiExponent_WeightedHomogeneousSubstitution_dehomogenize_substitution
import Theorems.hex_8d.hex_43.Thm_OAI_PiExponent_WeightedHomogeneousSubstitution_supportBound_substitution
import Theorems.hex_38.hex_f4.Thm_OAI_PiExponentSeshadri_ProjectiveChartSections_framedHomCoefficientsEquiv_globalSection
namespace OAI

namespace PiExponent.ProjectiveGlobalPolynomials
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace
open PiExponentSeshadri.Geometry PiExponentSeshadri.ModuleFlasque
open GeometrySupport ProjectiveTwistCech ProjectiveMonomialCech

variable {X : Scheme.{0}} {σ R : Type} [CommRing R] [Fintype σ]
variable {U : σ → X.Opens} {M : X.Modules} {n : ℕ}

open PiExponentSeshadri.Projective PiExponentSeshadri.Frames PiExponentSeshadri.ProjectiveChartSections
open GeometrySupport.ProjectiveCoordinateAcyclicity GeometrySupport.ProjectiveTupleCharts
open GeometrySupport.ProjectiveLaurentVertex GeometrySupport.ProjectiveGlobalPolynomialAlgebra
attribute [local instance] MvPolynomial.gradedAlgebra
variable (L : X.Modules) (s : σ → (structureSheaf X ⟶ L)) (k : R →+* Γ(X,⊤))
    (hc : (⨆ i, PiExponentSeshadri.SectionOpens.isoOpen (s i)) = ⊤)
    (f : X ≅ Proj (PolyGrade R σ)) (hf : sectionsMorphism k s hc = f.hom)

omit [Fintype σ] in

lemma coordinateChartPolynomial_coefficient (n : ℕ) (i : σ)
    (b : structureSheaf X ⟶ modulePow X L n) :
    coordinateChartPolynomial L s k hc f hf n i b =
      coordinateSectionRingEquiv L k s hc f hf i
        ((PiExponentSeshadri.SectionOpens.isoOpen (s i)).topIso.hom
          (coefficient (coordinatePowerFrame (s i) n)
            (restrictSection (PiExponentSeshadri.SectionOpens.isoOpen (s i)).ι b))) := by
  change coordinateSectionRingEquiv L k s hc f hf i
    (framedHomCoefficientsEquiv _ _ (coordinatePowerFrame (s i) n)
      (freeOpenMap X.ringCatSheaf (homOfLE le_top) ≫
        (PiExponentSeshadri.FreeOpenUnit.freeTopIso X.ringCatSheaf).hom ≫ b)) = _
  rw [framedHomCoefficientsEquiv_globalSection]

end
end PiExponent.ProjectiveGlobalPolynomials

namespace PiExponent.ProjectiveO1
noncomputable section
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open ProjectiveGlobalPolynomials
attribute [local irreducible] lineBundle coordinateSection scalars sectionsMorphism
variable {R σ : Type} [CommRing R] [Fintype σ]

end
end PiExponent.ProjectiveO1

end OAI


namespace OAI

namespace PiExponent.WeightedChartRingEvaluation
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open PiExponentSeshadri.Geometry PiExponentSeshadri.Projective
open PiExponentSeshadri.Frames PiExponentSeshadri
open PiExponent.WeightedCompactification
attribute [local instance] MvPolynomial.gradedAlgebra

section Generic
variable {X : Scheme} {K σ A : Type} [CommRing K] [CommRing A]
variable (M : X.Modules) (k : K →+* Γ(X,⊤)) (s : σ → (O X ⟶ M))
  (hc : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
  (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)
  (i : σ) (v : PolyChart (R := K) i →+* A)
  (g : Spec (CommRingCat.of A) ⟶ (SectionOpens.isoOpen (s i)).toScheme)
  (hg : g ≫ (coordinateSectionChartIso M k s hc f hf i).hom =
    Spec.map (CommRingCat.ofHom v))

include hg

theorem chart_pullback (q : MvPolynomial (ChartVariables i) K) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom
      (g.appTop ((SectionOpens.isoOpen (s i)).topIso.inv
        ((coordinateSectionRingEquiv M k s hc f hf i).symm q))) = v (polyToChart i q) := by
  let U := SectionOpens.isoOpen (s i)
  let e := coordinateSectionChartIso M k s hc f hf i
  have hcancel (x : Γ(U.toScheme, ⊤)) : U.topIso.inv (U.topIso.hom x) = x :=
    CategoryTheory.congr_fun U.topIso.hom_inv_id x
  change (Scheme.ΓSpecIso (CommRingCat.of A)).hom
    (g.appTop (U.topIso.inv (U.topIso.hom
      (e.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv
        (polyToChart i q)))))) = _
  rw [hcancel]
  change (e.hom.appTop ≫ g.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom)
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv (polyToChart i q)) = _
  rw [← Scheme.Hom.comp_appTop_assoc, hg, Scheme.ΓSpecIso_naturality]
  change v ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).hom
    ((Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv (polyToChart i q))) = _
  exact congrArg v (CategoryTheory.congr_fun
    (Scheme.ΓSpecIso (CommRingCat.of (PolyChart (R := K) i))).inv_hom_id _)
end Generic

variable {R ι σ : Type} [CommRing R]

theorem evalAway_polyToChart (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (q : MvPolynomial (ChartVariables z) R) :
    evalAway (affineMonomialMap (R := R) a) (X z)
      (by simp [affineMonomialMap, hz])
      (polyToChart z q) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) q := by
  have ha : monomial (a z) (1 : R) = (1 : MvPolynomial ι R) := by simp [hz]
  have he :
      (evalAway (affineMonomialMap (R := R) a) (X z)
        (by simp [affineMonomialMap, hz])).comp (polyToChart z) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, polyToChart, eval₂Hom_C]
      exact evalAway_constants z C (fun j => monomial (a j) (1 : R)) ha r
    · intro j
      simp only [RingHom.comp_apply, polyToChart, eval₂Hom_X']
      exact evalAway_coordinate z C (fun j => monomial (a j) (1 : R)) ha j.val
  exact RingHom.congr_fun he q

theorem chartFactor_comp (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1) :
    affineChartMap (R := R) a z hz coordinate hcoordinate ≫ projectiveMonomialMap a =
      chartFactor a z hz coordinate hcoordinate ≫ (ambientOpen (R := R) z).ι := by
  have he := coordinateSectionChartIso_hom_away
    (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
    ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
    (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z
  rw [ProjectiveO1.coordinate_sectionsMorphism_identity, Category.comp_id] at he
  rw [affineChartMap_comp_projectiveMonomialMap]
  unfold chartFactor fromUnitCoordinate
  rw [← he]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

theorem ambient_chart_pullback (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (g : Spec (CommRingCat.of (MvPolynomial ι R)) ⟶ (ambientOpen (R := R) z).toScheme)
    (hg : g ≫ (ambientOpen (R := R) z).ι =
      affineChartMap a z hz coordinate hcoordinate ≫ projectiveMonomialMap a)
    (q : MvPolynomial (ChartVariables z) R) :
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι R))).hom
      (g.appTop ((ambientOpen (R := R) z).topIso.inv ((ambientRingEquiv z).symm q))) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) q := by
  let v : PolyChart (R := R) z →+* MvPolynomial ι R := evalAway (affineMonomialMap (R := R) a) (X z)
    (show IsUnit (affineMonomialMap (R := R) a (X z)) from by
      simp [affineMonomialMap, hz])
  have hfactor : g ≫
      (coordinateSectionChartIso (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
        ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
        (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z).hom =
      Spec.map (CommRingCat.ofHom v) := by
    apply (cancel_mono (Proj.awayι (PolyGrade R σ) (X z) (poly_X_mem z) (by decide))).mp
    rw [Category.assoc, coordinateSectionChartIso_hom_away,
      ProjectiveO1.coordinate_sectionsMorphism_identity, Category.comp_id, hg,
      affineChartMap_comp_projectiveMonomialMap]
    rfl
  exact (chart_pullback (ProjectiveO1.lineBundle (R := R) (σ := σ)).sheaf
    ProjectiveO1.scalars ProjectiveO1.coordinateSection ProjectiveO1.coordinateSection_cover
    (Iso.refl _) ProjectiveO1.coordinate_sectionsMorphism_identity z v g hfactor q).trans
      (evalAway_polyToChart a z hz q)

theorem chartFactor_pullback (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (q : MvPolynomial (ChartVariables z) R) :
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι R))).hom
      ((chartFactor a z hz coordinate hcoordinate).appTop
        ((ambientOpen (R := R) z).topIso.inv ((ambientRingEquiv z).symm q))) =
      eval₂Hom C (fun j : ChartVariables z => monomial (a j.val) (1 : R)) q :=
  ambient_chart_pullback a z hz coordinate hcoordinate
    (chartFactor a z hz coordinate hcoordinate) (chartFactor_comp a z hz coordinate hcoordinate).symm q

end
end PiExponent.WeightedChartRingEvaluation

end OAI


/- Modified for the fixed-power denominator theorem and Lean 4.36 compatibility. -/

namespace OAI

noncomputable section
namespace PiExponent.WeightedPullbackDegree
open AlgebraicGeometry CategoryTheory
open PiExponentSeshadri.Geometry PiExponentSeshadri.Frames PiExponentSeshadri.Projective
open PiExponent.WeightedCompactification PiExponent.WeightedSliceDegree
open PiExponent.AffineJetPolynomial PiExponent.AffineJetCoefficientFrame
open PiExponent.AffineJetCoefficientInterface
variable {K ι σ : Type} [Field K]
attribute [local irreducible] Frame Sections AffineJetCoefficientInterface.coefficient
  WeightedCompactification.affineChartMap
  _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.affineChart _root_.OAI.PiExponent.AdmissibleBlowupGeometry.General.hyperplane
  ProjectiveO1.lineBundle ProjectiveO1.coordinateSection ProjectiveO1.scalars
  ProjectiveO1.coordinateCocycle PiExponentSeshadri.Projective.sectionsMorphism
  PiExponentSeshadri.Projective.CoordinateAtlas.morphism PiExponentSeshadri.Projective.atlasOfFramedSections
  ProjectiveO1.globalSectionChartPolynomial

private theorem bound_interface {X Y : Scheme.{0}} {K ι B : Type}
    [Field K] [CommRing B] (L : LineBundle Y) (f : X ⟶ Y)
    (φ : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ X) [IsOpenImmersion φ]
    (V : Y.Opens) (g : Spec (CommRingCat.of (MvPolynomial ι K)) ⟶ V.toScheme)
    (hg : φ ≫ f = g ≫ V.ι) (n : ℕ)
    (e : (modulePow Y L.sheaf n).restrict V.ι ≅ structureSheaf V.toScheme)
    (E : Γ(Y,V) ≃+* B) (P : (structureSheaf Y ⟶ modulePow Y L.sheaf n) → B)
    (hP : GlobalPolynomialCoefficientLaw.CoefficientLaw V e E P)
    (ev : B →+* MvPolynomial ι K)
    (hev : ∀ q, (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial ι K))).hom
      (g.appTop (V.topIso.inv (E.symm q))) = ev q)
    (ρ : ι → ℝ) (r : ℝ) (eTarget : Frame φ (L.pullback f)) (s : Sections L n)
    (hbound : SupportBound ρ r (ev (P (ProjectiveSectionInterface.sectionHom L n s)))) :
    SupportBound ρ r (AffineJetCoefficientInterface.coefficient φ (L.pullback f) n eTarget
      (ProjectiveSectionInterface.pullback L f n s)) :=
  _root_.OAI.PiExponent.GlobalPolynomialWeightedBound.coefficient_bound_q68 L f φ V g hg n e E P hP ev hev ρ r eTarget s hbound

set_option maxHeartbeats 640000 in
private theorem concrete_law (n : ℕ) (z : σ) :
    GlobalPolynomialCoefficientLaw.CoefficientLaw
      (WeightedChartRingEvaluation.ambientOpen (R := K) z)
      (PiExponentSeshadri.Geometry.coordinatePowerFrame
        (ProjectiveO1.coordinateSection (R := K) (σ := σ) z) n)
      (WeightedChartRingEvaluation.ambientRingEquiv (R := K) z)
      (ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z) := by
  unfold GlobalPolynomialCoefficientLaw.CoefficientLaw
  intro s
  unfold ProjectiveO1.globalSectionChartPolynomial WeightedChartRingEvaluation.ambientOpen
    WeightedChartRingEvaluation.ambientRingEquiv
  exact ProjectiveGlobalPolynomials.coordinateChartPolynomial_coefficient
    (X := ProjectiveO1.projectiveSpace K σ) (R := K) (σ := σ)
    (ProjectiveO1.lineBundle (R := K) (σ := σ)).sheaf ProjectiveO1.coordinateSection
    ProjectiveO1.scalars ProjectiveO1.coordinateSection_cover (Iso.refl _)
    ProjectiveO1.coordinate_sectionsMorphism_identity n z s

set_option maxHeartbeats 640000 in
theorem _root_.PiBaseBProof.OAI_PiExponent_WeightedPullbackDegree_pullback_supportBound (a : σ → ι →₀ ℕ) (z : σ) (hz : a z = 0)
    (coordinate : ι → σ) (hcoordinate : ∀ i, a (coordinate i) = Finsupp.single i 1)
    (ρ : ι → ℝ) (B : ℝ) (ha : ∀ j, Finsupp.weight ρ (a j) ≤ B) (n : ℕ)
    (e : Frame (affineChartMap (R := K) a z hz coordinate hcoordinate)
      (lineBundle (R := K) a))
    (s : Sections (ProjectiveO1.lineBundle (R := K) (σ := σ)) n)
    (p : MvPolynomial.homogeneousSubmodule σ K n)
    (hp : dehomogenize z p.val = ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z
      (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n s)) :
    SupportBound ρ ((n : ℝ) * B)
      (AffineJetCoefficientInterface.coefficient (affineChartMap (R := K) a z hz coordinate hcoordinate)
        (lineBundle (R := K) a) n e
        (ProjectiveSectionInterface.pullback (ProjectiveO1.lineBundle (R := K) (σ := σ))
          (projectiveMonomialMap (R := K) a) n s)) := by
  let ev : MvPolynomial (ChartVariables z) K →+* MvPolynomial ι K :=
    (MvPolynomial.aeval (R := K) (fun j : ChartVariables z =>
      MvPolynomial.monomial (a j.val) (1 : K))).toRingHom
  have hbound : SupportBound ρ ((n : ℝ)*B)
      (ev (ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z
        (ProjectiveSectionInterface.sectionHom (ProjectiveO1.lineBundle (R := K) (σ := σ)) n s))) := by
    as_aux_lemma =>
      rw [← hp]
      change SupportBound ρ ((n : ℝ)*B)
        (MvPolynomial.aeval (fun j : ChartVariables z =>
          MvPolynomial.monomial (a j.val) (1 : K)) (dehomogenize z p.val))
      rw [WeightedHomogeneousSubstitution.dehomogenize_substitution a z hz]
      exact WeightedHomogeneousSubstitution.supportBound_substitution ρ B a ha n p
  exact bound_interface (X := Proj (imageGrade (R := K) a))
    (Y := ProjectiveO1.projectiveSpace K σ) (K := K) (ι := ι)
    (B := MvPolynomial (ChartVariables z) K)
    (ProjectiveO1.lineBundle (R := K) (σ := σ)) (projectiveMonomialMap (R := K) a)
    (affineChartMap (R := K) a z hz coordinate hcoordinate)
    (WeightedChartRingEvaluation.ambientOpen (R := K) z)
    (WeightedChartRingEvaluation.chartFactor (R := K) a z hz coordinate hcoordinate)
    (WeightedChartRingEvaluation.chartFactor_comp (R := K) a z hz coordinate hcoordinate) n
    (PiExponentSeshadri.Geometry.coordinatePowerFrame
      (ProjectiveO1.coordinateSection (R := K) (σ := σ) z) n)
    (WeightedChartRingEvaluation.ambientRingEquiv (R := K) z)
    (ProjectiveO1.globalSectionChartPolynomial (R := K) (σ := σ) n z)
    (concrete_law n z) ev
    (WeightedChartRingEvaluation.chartFactor_pullback (R := K) a z hz coordinate hcoordinate)
    ρ ((n : ℝ)*B) e s hbound

end PiExponent.WeightedPullbackDegree
end

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponent_WeightedPullbackDegree_pullback_supportBound := @PiBaseBProof.OAI_PiExponent_WeightedPullbackDegree_pullback_supportBound
