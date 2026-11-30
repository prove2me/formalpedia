-- Prove2me | solution 1 for GlobalTheory.T.torus_point_over_fraction_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:03.057524+00:00
-- url     : https://prove2.me/submissions/31b1cff4-52bb-4711-adf4-eef3eb499f14

import Mathlib
import Definitions.hex_7a.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionField
import Mathlib
import Definitions.hex_38.hex_4e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUnitFormLocalizationEtaleNbhd
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Theorems.hex_0e.hex_62.Thm_GlobalTheory_CompanionTheory_Ar_BT_QFGroup_exists_eq_comp_pt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (T : Type) [CommGroup T] (Γ : QFGroup R T) (Ω : Type) [Field Ω] (k : FractionRing R →+* Ω) (y : Spec (CommRingCat.of Ω) ⟶ Γ.G.left), y ≫ Γ.G.hom = Spec.map (CommRingCat.ofHom (k.comp (algebraMap R (FractionRing R)))) → ∃ t, y = Spec.map (CommRingCat.ofHom k) ≫ (Γ.pt t).left := by
  first | exact @GlobalTheory.CompanionTheory.Ar.BT.QFGroup.exists_eq_comp_pt | exact GlobalTheory.CompanionTheory.Ar.BT.QFGroup.exists_eq_comp_pt | (intros; apply GlobalTheory.CompanionTheory.Ar.BT.QFGroup.exists_eq_comp_pt <;> assumption)
end _root_.GlobalTheory.T
