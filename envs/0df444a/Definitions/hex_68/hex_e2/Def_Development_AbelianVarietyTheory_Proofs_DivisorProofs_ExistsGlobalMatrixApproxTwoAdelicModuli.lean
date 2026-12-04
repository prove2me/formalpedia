-- Prove2me | Definitions.hex_68.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalMatrixApproxTwoAdelicModuli
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalMatrixApproxTwoAdelicModuli
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:52:59.699482+00:00
-- url     : https://prove2.me/theorems/68e2e4dc-e646-5d80-8436-2d7d8a7abdc7
-- title:
--   Exists Global Matrix Approx Two Adelic Moduli
-- statement:
--   Definitions and structural lemmas for Exists Global Matrix Approx Two Adelic Moduli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalMatrixApproxTwoAdelicModuli.lean

import Mathlib
import Definitions.hex_d5.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FinitePrimesUnder
import Definitions.hex_8f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjSmulNeBot
import Definitions.hex_bc.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_VacuumUnderAdelicPairModulusOne
import Definitions.hex_c6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedStandardAdelicLatticeProperties
import Definitions.hex_1f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsNormMulMemHatId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open Formalism.BasicNotions Formalism.IndefR.Links IsDedekindDomain NumberField
open Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3
open Formalism.L2.Host (HChar)
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
namespace GlobalTheory.BotPairSmall.CongApprox
end GlobalTheory.BotPairSmall.CongApprox


