-- Prove2me | Definitions.hex_0e.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegralStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T00:48:27.877168+00:00
-- url     : https://prove2.me/theorems/0e409db6-0dfb-5bc8-80b4-075772162737
-- title:
--   Cm Level Hermitian Integral Statement
-- statement:
--   Definitions and structural lemmas for Cm Level Hermitian Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CmLevelHermitianIntegralStatement.lean

import Mathlib
import Definitions.hex_e2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmLevelHermitianIntegral
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_0f.hex_89.Def_Formalism_LocalToGlobal_Columns_RowFormsGood
import Definitions.hex_dc.hex_3a.Def_Formalism_LocalToGlobal_Divisibility_ClassSumBridge
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_e2.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SlopeStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Col
open scoped Matrix ComplexOrder


