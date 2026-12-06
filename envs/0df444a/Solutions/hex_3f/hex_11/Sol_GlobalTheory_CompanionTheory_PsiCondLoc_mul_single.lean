-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PsiCondLoc.mul_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:31:46.864721+00:00
-- url     : https://prove2.me/submissions/d794a3a3-414f-4a91-8ec3-31e07ff7ca70

import Mathlib
import Definitions.hex_c6.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_BasisSet
import Definitions.hex_0e.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CompactCovering_NCovAd
import Definitions.hex_09.hex_82.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraMore
import Definitions.hex_82.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterConductorCondition
import Theorems.hex_59.hex_86.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_single_self
import Theorems.hex_65.hex_56.Thm_GlobalTheory_CompanionTheory_PsiCondLoc_single_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PsiCondLoc
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain Filter Topology Metric
open Formalism.L2.SG.Pf.RescaleCore.NCov.AdCocptW
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PsiCondLoc
theorem _root_.solution (u : Af F) (v : HeightOneSpectrum (𝓞 F)) (y : Fv F v) :
    u * singleV F v y = singleV F v (u v * y) := by
  refine Subtype.ext (funext fun w => ?_)
  show u w * (singleV F v y) w = (singleV F v (u v * y)) w
  by_cases h : w = v
  · subst h
    rw [single_self, single_self]
  · rw [single_ne v _ h, single_ne v _ h, mul_zero]
end GlobalTheory.CompanionTheory.PsiCondLoc
