-- Prove2me | Definitions.hex_67.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IndicatorMemSBOfIsClopen
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:52:20.714477+00:00
-- url     : https://prove2.me/theorems/6709e0c5-de48-58fd-8fa8-1e4a7fb039ea
-- title:
--   Indicator Mem SBOf Is Clopen
-- statement:
--   Definitions and structural lemmas for Indicator Mem SBOf Is Clopen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IndicatorMemSBOfIsClopen.lean

import Mathlib
import Definitions.hex_e9.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDom
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaSumAdmissibility
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GlobalTheory.WeilM Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory GlobalTheory.CompanionTheory.ThetaCoord
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ContDiff
namespace GlobalTheory.CompanionTheory.ThetaCoord.Cont
variable {F : Type} [Field F] [NumberField F] {κ : Type}
def ratA (ξ : κ → F) : κ → AF F := fun i => algebraMap F (AF F) (ξ i)
end GlobalTheory.CompanionTheory.ThetaCoord.Cont
end


