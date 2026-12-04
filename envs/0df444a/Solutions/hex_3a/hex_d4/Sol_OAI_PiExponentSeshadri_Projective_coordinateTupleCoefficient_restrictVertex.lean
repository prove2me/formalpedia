-- Prove2me | solution 1 for OAI.PiExponentSeshadri.Projective.coordinateTupleCoefficient_restrictVertex
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T11:01:34.753631+00:00
-- url     : https://prove2.me/submissions/7527ccd5-5acc-4e4b-ad5a-9d994c3faddf

import Mathlib
import Definitions.hex_dd.hex_f2.Def_OAIQ068A046
import Definitions.hex_48.hex_72.Def_OAIQ068A045
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
import Definitions.hex_0e.hex_dd.Def_PiBaseB_GeneralInterpolation
namespace OAI

noncomputable section

namespace PiExponent.GeometrySupport.ProjectiveLaurentVertex

section

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech

variable {ι : Type*} [Fintype ι]

variable {R : Type*} [CommRing R]

end

section
attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

theorem groupAlgebraToLaurent_polynomial (i : ι) (d : ℤ)
    (p : MvPolynomial {j : ι // j ≠ i} R) :
    groupAlgebraToLaurent i d (polynomialToGroupAlgebra i p) = vertexLaurent i d p := by
  induction p using MvPolynomial.induction_on'
  case add a b ha hb =>
    simp only [map_add, ha, hb]
  case monomial b r =>
    rw [vertexLaurent_monomial]
    change groupAlgebraToLaurent i d
      (AddMonoidAlgebra.mapDomain _ (AddMonoidAlgebra.single b r)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    simp [groupAlgebraToLaurent, fullExponentEquiv]
    rfl

@[simp] theorem overlapLaurent_base (i : ι) (d : ℤ) (s : Finset {j : ι // j ≠ i})
    (p : MvPolynomial {j : ι // j ≠ i} R) :
    overlapLaurent i d s (algebraMap _ _ p) = vertexLaurent i d p := by
  change groupAlgebraToLaurent i d (overlapToGroupAlgebra i s (algebraMap _ _ p)) = _
  rw [overlapToGroupAlgebra_base, groupAlgebraToLaurent_polynomial]

end

section
variable {ι R : Type*} [Fintype ι] [CommRing R]

end

attribute [local instance] Classical.propDecidable
open scoped BigOperators
open PiExponent.ProjectiveMonomialCech
variable {ι R : Type*} [Fintype ι] [CommRing R]

end PiExponent.GeometrySupport.ProjectiveLaurentVertex

end

end OAI


namespace OAI

namespace PiExponentSeshadri.ProjectiveChartSections
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Geometry ModuleFlasque RestrictionCohomology Frames
variable {X : Scheme} {U V : X.Opens} (M : X.Modules)

lemma _root_.OAI.PiExponentSeshadri.ProjectiveChartSections.General.framedHomCoefficientsEquiv_restrict (h : V ≤ U)
    (e : M.restrict U.ι ≅ structureSheaf U.toScheme)
    (b : freeOpen X.ringCatSheaf U ⟶ M) :
    framedHomCoefficientsEquiv V M (restrictOpenFrame h e)
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b) =
      X.presheaf.map (homOfLE h).op (framedHomCoefficientsEquiv U M e b) := by
  change framedCoefficientsEquiv V M (restrictOpenFrame h e)
    (freeOpenEquiv X.ringCatSheaf M V
      (freeOpenMap X.ringCatSheaf (homOfLE h) ≫ b)) =
    X.presheaf.map (homOfLE h).op
      (framedCoefficientsEquiv U M e (freeOpenEquiv X.ringCatSheaf M U b))
  erw [freeOpenEquiv_naturality]
  exact framedCoefficientsEquiv_restrict M h e _

end
end PiExponentSeshadri.ProjectiveChartSections

end OAI


namespace OAI

namespace PiExponentSeshadri.Projective
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open PiExponentSeshadri.Frames PiExponentSeshadri.Geometry ModuleFlasque ProjectiveChartSections
open PiExponent.GeometrySupport.ProjectiveLaurentVertex
open PiExponent.GeometrySupport.ProjectiveTupleCharts

attribute [local instance] MvPolynomial.gradedAlgebra

variable {X : Scheme.{0}} {K σ : Type} [CommRing K] [Fintype σ]
variable (M : X.Modules) (s : σ → (O X ⟶ M)) (k : K →+* Γ(X,⊤))
variable (hc : (⨆ i, SectionOpens.isoOpen (s i)) = ⊤)
variable (f : X ≅ Proj (PolyGrade K σ)) (hf : sectionsMorphism k s hc = f.hom)

lemma coordinatePowerOverlap_restrictVertex (n : ℕ) (i : σ)
    (a : Finset (ChartVariables i))
    (b : freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s i)) ⟶ modulePow X M n) :
    coordinatePowerOverlap M s k hc f hf n i a
      (freeOpenMap X.ringCatSheaf (homOfLE (show coordinateFiniteOpen M s i a ≤
        SectionOpens.isoOpen (s i) from inf_le_left)) ≫ b) =
      coordinatePowerVertex M k s hc f hf n i b := by
  change overlapLaurent i (n : ℤ) a
    (coordinateFiniteRingEquiv M s k hc f hf i a
      (framedHomCoefficientsEquiv _ (modulePow X M n)
        (restrictOpenFrame inf_le_left (coordinatePowerFrame (s i) n))
        (freeOpenMap X.ringCatSheaf (homOfLE _) ≫ b))) =
    vertexLaurent i (n : ℤ) (coordinateSectionRingEquiv M k s hc f hf i
      (framedHomCoefficientsEquiv _ (modulePow X M n) (coordinatePowerFrame (s i) n) b))
  erw [_root_.OAI.PiExponentSeshadri.ProjectiveChartSections.General.framedHomCoefficientsEquiv_restrict]
  erw [coordinateFiniteRingEquiv_restrict_apply M s k hc f hf i a]
  exact overlapLaurent_base i (n : ℤ) a _

lemma _root_.PiBaseBProof.OAI_PiExponentSeshadri_Projective_coordinateTupleCoefficient_restrictVertex (n q : ℕ) (t : Fin (q+1) → σ)
    (b : freeOpen X.ringCatSheaf (SectionOpens.isoOpen (s (t 0))) ⟶ modulePow X M n) :
    coordinateTupleCoefficient M s k hc f hf n q t
      (freeOpenMap X.ringCatSheaf (homOfLE
        (iInf_le (fun j => SectionOpens.isoOpen (s (t j))) 0)) ≫ b) =
      coordinatePowerVertex M k s hc f hf n (t 0) b := by
  change coordinatePowerOverlap M s k hc f hf n (t 0) (tupleVariables t 0)
    (freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)
      (freeOpenMap X.ringCatSheaf (homOfLE _) ≫ b)) = _
  have h : freeOpenHomCongr (modulePow X M n) (coordinateFiniteOpen_tuple M s t 0)
      (freeOpenMap X.ringCatSheaf (homOfLE
        (iInf_le (fun j => SectionOpens.isoOpen (s (t j))) 0)) ≫ b) =
      freeOpenMap X.ringCatSheaf (homOfLE (show coordinateFiniteOpen M s (t 0)
        (tupleVariables t 0) ≤ SectionOpens.isoOpen (s (t 0)) from inf_le_left)) ≫ b := by
    change freeOpenMap X.ringCatSheaf _ ≫ (freeOpenMap X.ringCatSheaf _ ≫ b) = _
    simp only [freeOpenMap]
    erw [← Functor.map_comp_assoc, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  rw [h]
  exact coordinatePowerOverlap_restrictVertex M s k hc f hf n (t 0) (tupleVariables t 0) b

end
end PiExponentSeshadri.Projective

end OAI

theorem solution : type_of% @PiBaseBProof.OAI_PiExponentSeshadri_Projective_coordinateTupleCoefficient_restrictVertex := @PiBaseBProof.OAI_PiExponentSeshadri_Projective_coordinateTupleCoefficient_restrictVertex
