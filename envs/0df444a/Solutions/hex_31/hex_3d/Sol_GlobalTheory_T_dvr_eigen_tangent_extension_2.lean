-- Prove2me | solution 2 for GlobalTheory.T.dvr_eigen_tangent_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:44:20.441577+00:00
-- url     : https://prove2.me/submissions/ec982abf-1d20-4d56-a221-e158f2707c65

import Mathlib
import Definitions.hex_57.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrEigenTangentExtension
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GermSys
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_5f.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeAt
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_01.hex_21.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianHomLieExtendsStatement
import Definitions.hex_f1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionFieldStatement
import Definitions.hex_5b.hex_32.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModelStatement
import Definitions.hex_6e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelBaseChangeMapStatement
import Definitions.hex_29.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameIffEigenspaceBasis
import Definitions.hex_98.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DvrEigenTangentExtensionStatement
import Theorems.hex_52.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Flat_EigLin_mem_span_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.CompanionTheory.Ar.Flat.CPoint
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    (T : Over (Sp V)) [GrpObj T] [IsCommMonObj T] (GK : Over (Sp K)) [GrpObj GK] (φ₀ : GK.left ⟶ T.left)
    (Oe : Type) [CommRing Oe] (actT : OAct Oe T) (actK : OAct Oe GK) (g n : ℕ) (ML : LieModel GK (𝟙 _) (Fin g → K))
    (ρK : Oe →+* Module.End K (Fin g → K)) (σV : Oe →+* V) (vV : Fin n → (epsAt (𝟙 (Sp V)) ⟶ T)) (b : Fin n → Fin g → K),
    IsGrpPullback GK T (spMap (algebraMap V K)) φ₀ → (∀ a, (actK.act a).left ≫ φ₀ = φ₀ ≫ (actT.act a).left) →
    ML.IsActOf actK.act ρK → IsEigFrame actT (𝟙 _) σV vV →
    (∀ i, (ML.pt (b i)).left ≫ φ₀ = spMap (dualMap (algebraMap V K)) ≫ (vV i).left) →
    ∀ w, w ∈ Submodule.span V (Set.range b) ↔
      (∃ a : epsAt (𝟙 (Sp V)) ⟶ T, IsTanAt T (𝟙 _) a ∧ (ML.pt w).left ≫ φ₀ = spMap (dualMap (algebraMap V K)) ≫ a.left) ∧
        ∀ r, ρK r w = algebraMap V K (σV r) • w := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Flat.EigLin.mem_span_iff | exact GlobalTheory.CompanionTheory.Ar.Flat.EigLin.mem_span_iff | (intros; apply GlobalTheory.CompanionTheory.Ar.Flat.EigLin.mem_span_iff <;> assumption)
end _root_.GlobalTheory.T
