-- Prove2me | Definitions.hex_4e.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductProperSmooth
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductProperSmooth
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:44:47.283361+00:00
-- url     : https://prove2.me/theorems/4e170aea-31d6-5a41-b7be-518e531265f3
-- title:
--   Kuenneth Product Proper Smooth
-- statement:
--   Definitions and structural lemmas for Kuenneth Product Proper Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KuennethProductProperSmooth.lean

import Mathlib
import Definitions.hex_12.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethProductLocalGlobalStatement
import Definitions.hex_d6.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethMayerVietorisRightStatement
import Definitions.hex_34.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KuennethOfRestrictBijectiveStatement
import Definitions.hex_65.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictSelfPullCEqStatement
import Definitions.hex_f0.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FormUniq
import Definitions.hex_1f.hex_24.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_NLeA
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_8e.hex_06.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ChartGrConst
import Definitions.hex_6e.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeXD
import Theorems.hex_68.hex_15.Thm_P2M_UpperTheory_Reformulated_B_Qn17_tensor_sub_right__20d7dad48d50

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct DirectSum GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Onto CrystallineSemistableComparison.Pb CrystallineSemistableComparison.HT GlobalTheory.CompanionTheory.KunGlue
namespace GlobalTheory.CompanionTheory.KunGlue
section Site
variable {K : Type} [CommRing K] {Z Y : Scheme.{0}}
end Site
end GlobalTheory.CompanionTheory.KunGlue


