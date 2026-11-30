-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces.valAt_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:13:04.684695+00:00
-- url     : https://prove2.me/submissions/607e422c-d3d7-4c92-b479-8ae83704ac16

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_ee.hex_ec.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsCoordsAtOfCoordTie
import Definitions.hex_b8.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ZarhinBundleKernelFirstCoordEquations
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Theorems.hex_01.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_CptModel_genMap_toStalk
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_89.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_specializes_of_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R S : Type} [CommRing R] [IsLocalRing R] [CommRing S] [IsLocalRing S]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
theorem _root_.solution {A : Type} [CommRing A] (φ : A →+* Ω) (hφ : Function.Injective φ) (χ : A →+* R) (a : A) :
    ValAt (CptModel.pt φ) (Spec.map (CommRingCat.ofHom χ)) (φ a) (χ a) := by
  refine ⟨ProjCoord.specializes_of_injective φ hφ _, CptModel.tS _ a,
    CptModel.genMap_toStalk φ ⟨_, ProjCoord.specializes_of_injective φ hφ _⟩ a, ?_⟩
  have h1 := Scheme.germ_stalkClosedPointTo_Spec (R := CommRingCat.of A) (S := CommRingCat.of R)
    (CommRingCat.ofHom χ)
  have h3 := (congrArg ((Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫ ·) h1).trans (Iso.inv_hom_id_assoc _ _)
  exact congrArg (fun f => f.hom a) h3
end GlobalTheory.CompanionTheory.Ar.Flat.ProjectiveLinePlaces
