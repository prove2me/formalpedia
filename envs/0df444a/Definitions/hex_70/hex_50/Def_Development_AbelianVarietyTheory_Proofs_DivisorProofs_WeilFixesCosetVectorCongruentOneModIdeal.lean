-- Prove2me | Definitions.hex_70.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdeal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilFixesCosetVectorCongruentOneModIdeal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T14:17:02.10987+00:00
-- url     : https://prove2.me/theorems/7050ab23-abc1-5cc7-8a23-b7d3bde54735
-- title:
--   Weil Fixes Coset Vector Congruent One Mod Ideal
-- statement:
--   Definitions and structural lemmas for Weil Fixes Coset Vector Congruent One Mod Ideal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilFixesCosetVectorCongruentOneModIdeal.lean

import Mathlib
import Definitions.hex_3f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetVecEq
import Definitions.hex_67.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilOperatorRationalTranslateMemThetaFunctions
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitInertFactorizationUnitaryLatticeStabiStatement
import Definitions.hex_9c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCongruentOneDetSubOneMemIdealMulConjStatement
import Definitions.hex_7a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSupportedUnitaryMovingToSelfDualSkewLStatement
import Definitions.hex_6a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdealMatrixApproxCongruentOneTranslateStatement
import Definitions.hex_af.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPointMemStandardAndSkewLatticeOfEntriesMemStatement
import Definitions.hex_00.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerStandardToSkewMemThetaSpaceStatement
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
open GlobalTheory.ChiGrid GlobalTheory.LeafRestExamples GlobalTheory.FunObj.SqNum GlobalTheory.NormSum GlobalTheory.FunObj.StdDatum
open GlobalTheory.Mem.Col2.SplitChar (finIdl)
noncomputable section
namespace GlobalTheory.FunObj.FixKey
end GlobalTheory.FunObj.FixKey


