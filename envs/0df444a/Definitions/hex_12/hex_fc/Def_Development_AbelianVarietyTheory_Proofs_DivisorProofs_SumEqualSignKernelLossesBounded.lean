-- Prove2me | Definitions.hex_12.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumEqualSignKernelLossesBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumEqualSignKernelLossesBounded
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:20:57.330634+00:00
-- url     : https://prove2.me/theorems/12fc2ab8-1e8b-5a3a-bbf2-d1637fbf3661
-- title:
--   Sum Equal Sign Kernel Losses Bounded
-- statement:
--   Definitions and structural lemmas for Sum Equal Sign Kernel Losses Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumEqualSignKernelLossesBounded.lean

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_96.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VwNatCastNonneg
import Definitions.hex_dc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParameterSizeConditionsNumericBounds
import Definitions.hex_41.hex_51.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_KerLe
import Definitions.hex_b0.hex_48.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_ExpLoss
import Definitions.hex_56.hex_a2.Def_Development_AutomorphicArithmetic_CyclotomicBounds_WildJets_LogSum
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


