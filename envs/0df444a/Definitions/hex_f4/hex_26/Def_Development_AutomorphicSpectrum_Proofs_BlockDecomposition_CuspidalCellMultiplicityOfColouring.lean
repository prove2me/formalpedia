-- Prove2me | Definitions.hex_f4.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCellMultiplicityOfColouring
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspidalCellMultiplicityOfColouring
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:54:00.98241+00:00
-- url     : https://prove2.me/theorems/f4264886-bc10-54d0-8acc-ff188d056e94
-- title:
--   Cuspidal Cell Multiplicity Of Colouring
-- statement:
--   Definitions and structural lemmas for Cuspidal Cell Multiplicity Of Colouring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CuspidalCellMultiplicityOfColouring.lean

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_ef.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProductSingleNonzeroFactorEquivStatement
import Definitions.hex_cb.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySublistPaddingStatement
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_2d.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSubquotientCompMulSingle
import Definitions.hex_a6.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SubsingletonIrrClZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
namespace GlobalTheory.CompanionTheory.FineProdCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end GlobalTheory.CompanionTheory.FineProdCell


