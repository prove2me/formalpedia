-- Prove2me | Definitions.hex_c7.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupFiniteVolume
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongruenceSubgroupFiniteVolume
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:47:14.992451+00:00
-- url     : https://prove2.me/theorems/c79902f5-b24f-4e3e-88f2-fd31476482fc
-- title:
--   Congruence Subgroup Finite Volume
-- statement:
--   Definitions and structural lemmas for Congruence Subgroup Finite Volume, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CongruenceSubgroupFiniteVolume.lean

import Mathlib
import Definitions.hex_10.hex_bb.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CentredSegments_IrreducibleUnif
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
namespace GlobalTheory.CompanionTheory.KmVol
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.KmVol


