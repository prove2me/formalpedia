-- Prove2me | Definitions.hex_88.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTail
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetCountTail
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:21:15.91538+00:00
-- url     : https://prove2.me/theorems/88209711-165e-54a3-a21a-ced2f1f4a40c
-- title:
--   Coset Count Tail
-- statement:
--   Definitions and structural lemmas for Coset Count Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetCountTail.lean

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_ab.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriTraceOfBorelCasselman
import Definitions.hex_9d.hex_dd.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideExtra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.IwahoriTraceProof
namespace GlobalTheory.CompanionTheory.IwahoriCount
section Abstract
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Abstract
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
end GlobalTheory.CompanionTheory.IwahoriCount
end


