-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ZLat.isFractionRing_regAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:34:20.183336+00:00
-- url     : https://prove2.me/submissions/e0b5324b-f26b-4106-8d37-4d36febc174a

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
import Theorems.hex_3b.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZLat_mem_regAt_gp
import Theorems.hex_05.hex_23.Thm_GlobalTheory_CompanionTheory_Ar_RegAtMono_regAt_mono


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
theorem _root_.solution (h : IsCptGen ξ) (p : Cpt ξ) : IsFractionRing (regAt ξ p) Ω := by
  refine IsFractionRing.of_field _ _ fun a => ?_
  obtain ⟨s, hs, hu, hsa⟩ :=
    (RegAtMono.regAt_mono X Ω ξ p (gp ξ) p.2).2 h a (mem_regAt_gp h a)
  refine ⟨⟨s * a, hsa⟩, ⟨s, hs⟩, ?_⟩
  show a = s * a / s
  field_simp [hu.1]
end GlobalTheory.CompanionTheory.Ar.Flat.ZLat
