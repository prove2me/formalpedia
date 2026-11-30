-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.lieLat_isVB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:17.64268+00:00
-- url     : https://prove2.me/submissions/b857fc93-af2d-4cdc-9736-da5318132a21

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_1c.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_frame_at
import Theorems.hex_37.hex_ad.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVBOn_dual_and_bidual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] [IsCommMonObj G] (g : ℕ) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X) (E : Type) [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E), IsCptGen ξ → SmoothOfRelativeDimension g G.hom → M.lat.IsVB g ⊤ ∧ M.omLat.IsVB g ⊤ := by
  intro X G _ _ g Ω _ ξ E _ _ M _ hs
  have h : M.lat.IsVB g ⊤ := fun p _ => by
    obtain ⟨U, hU, Bs, hB⟩ := LieVB.frame_at hs M p
    exact ⟨U, hU, Bs, Bs.span_eq, fun q _ hq => ⟨Bs.linearIndependent, hB q hq⟩⟩
  exact ⟨h, (Lat.isVBOn_dual_and_bidual X Ω ξ E M.lat Set.univ g h).1⟩
end GlobalTheory.CompanionTheory.Ar
