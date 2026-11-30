-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ZLat.mem_regAt_gp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:31:28.362134+00:00
-- url     : https://prove2.me/submissions/80e78b85-f960-42f6-9c4b-de70fbb91f7b

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_81.hex_50.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializesOfSpecializes
import Definitions.hex_ff.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemRegAtOfCodimOne
import Definitions.hex_6a.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DvrOrderExistsUnitEqUnitMulZpowIff
import Definitions.hex_aa.hex_92.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SurjectiveOfDualHomomorphismKernelKilled
import Definitions.hex_f1.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsMaxRatioCleared
import Definitions.hex_be.hex_08.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NormalNoethLocalDimOneIsDVR
import Definitions.hex_13.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsRegularSectionGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ZLat
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.ZLat
theorem _root_.solution (h : IsCptGen ξ) (a : Ω) : a ∈ regAt ξ (gp ξ) := by
  obtain ⟨x, hx⟩ := h.bij.2 a
  refine ⟨x, ?_⟩
  have e0 : X.presheaf.stalkSpecializes (specializes_rfl : genPt ξ ⤳ genPt ξ) = 𝟙 _ :=
    X.presheaf.stalkSpecializes_refl _
  have e : X.presheaf.stalkSpecializes (specializes_rfl : genPt ξ ⤳ genPt ξ) ≫
      Scheme.stalkClosedPointTo ξ = Scheme.stalkClosedPointTo ξ :=
    (congrArg (· ≫ Scheme.stalkClosedPointTo ξ) e0).trans (Category.id_comp _)
  exact (congrArg (fun f => f.hom x) e).trans hx
end GlobalTheory.CompanionTheory.Ar.Flat.ZLat
