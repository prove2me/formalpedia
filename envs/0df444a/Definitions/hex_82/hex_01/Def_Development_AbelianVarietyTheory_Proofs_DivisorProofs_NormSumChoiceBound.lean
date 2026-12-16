-- Prove2me | Definitions.hex_82.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumChoiceBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormSumChoiceBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:07:21.770118+00:00
-- url     : https://prove2.me/theorems/8201ecce-7cba-5b41-ae69-adf5f824e0ef
-- title:
--   Norm Sum Choice Bound
-- statement:
--   Definitions and structural lemmas for Norm Sum Choice Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormSumChoiceBound.lean

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VwNatCastNonneg
import Definitions.hex_e6.hex_07.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_Imports
import Definitions.hex_c6.hex_ec.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_ImportsTer
import Definitions.hex_75.hex_4e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_ImportsBis
import Definitions.hex_fb.hex_0d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_RatMove
import Definitions.hex_ba.hex_13.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_KerStd
import Definitions.hex_3a.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_MatLat
import Definitions.hex_61.hex_b7.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_LatMove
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
open Formalism.DivisionValues (vw lw)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


