-- Prove2me | Definitions.hex_36.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalTwistInjective
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T05:16:37.806872+00:00
-- url     : https://prove2.me/theorems/36f3efe7-e551-55c3-841d-ae930d1666f5
-- title:
--   Cuspidal Twist Injective
-- statement:
--   Definitions and structural lemmas for Cuspidal Twist Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalTwistInjective.lean

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg Matrix
namespace GlobalTheory.CompanionTheory.SegNu
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.SegNu


