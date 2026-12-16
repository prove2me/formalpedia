-- Prove2me | Definitions.hex_05.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRowOfDictionaryDepth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRowOfDictionaryDepth
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:50:15.782982+00:00
-- url     : https://prove2.me/theorems/05399f9c-98b9-54f5-9f33-384870e80ae5
-- title:
--   Finite Row Of Dictionary Depth
-- statement:
--   Definitions and structural lemmas for Finite Row Of Dictionary Depth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteRowOfDictionaryDepth.lean

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_8d.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntAt
import Definitions.hex_e0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairIntegralRatioOfHyp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat
open GlobalTheory.SumSize
namespace GlobalTheory.SumSize
end GlobalTheory.SumSize
end


