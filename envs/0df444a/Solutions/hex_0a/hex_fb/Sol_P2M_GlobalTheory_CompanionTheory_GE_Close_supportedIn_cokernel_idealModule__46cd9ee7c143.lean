-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_GE_Close_supportedIn_cokernel_idealModule__46cd9ee7c143
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:35:43.074476+00:00
-- url     : https://prove2.me/submissions/5a28875f-9518-4b23-916e-3c4f8ba348e5

import Mathlib
import Definitions.hex_b2.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PowSubSuccLe
import Definitions.hex_9b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsGloballyGeneratedIffGeneratingSections
import Definitions.hex_9a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsFiniteLengthOfIsArtinianRingAnnihilator
import Definitions.hex_85.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedImmersionPullbackKernelSup
import Definitions.hex_96.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPullbackOfKernelSup
import Definitions.hex_1b.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeIffAffineSections
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_73.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeClosedOfStatement
import Theorems.hex_f6.hex_16.Thm_GlobalTheory_CompanionTheory_GE_Close_mono_cokernel_desc_of_exact
import Theorems.hex_82.hex_a4.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_mono
import Theorems.hex_58.hex_31.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_of_mono
import Theorems.hex_67.hex_d6.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_pushforward
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE MonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening GlobalTheory.QCoh
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Close
variable {X : Scheme.{0}}
theorem solution (J : X.IdealSheafData) :
    Scheme.Modules.SupportedIn (cokernel (idealModuleι J)) (J.support : Set X) := by
  have hpush : Scheme.Modules.SupportedIn
      ((Scheme.Modules.pushforward J.subschemeι).obj (_root_.GlobalTheory.structureModule J.subscheme))
      (J.support : Set X) := by
    refine ((Scheme.Modules.SupportedIn.univ _).pushforward J.subschemeι).mono ?_
    rintro _ ⟨z, -, rfl⟩
    exact J.range_subschemeι.le ⟨z, rfl⟩
  let S : ShortComplex X.Modules := ShortComplex.mk (idealModuleι J) (toSubscheme J) (kernel.condition _)
  have hex : S.Exact := ShortComplex.exact_kernel _
  have hm : Mono (cokernel.desc S.f S.g S.zero) := mono_cokernel_desc_of_exact S hex
  exact Scheme.Modules.SupportedIn.of_mono (cokernel.desc S.f S.g S.zero) hpush
