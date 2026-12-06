-- Prove2me | Definitions.hex_09.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowArgumentConjugateMoveLeftMulInvComponentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowArgumentConjugateMoveLeftMulInvComponentStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:04:05.818265+00:00
-- url     : https://prove2.me/theorems/09d181f8-02e1-51f6-8ea6-c227b2aa698e
-- title:
--   First Row Argument Conjugate Move Left Mul Inv Component Statement
-- statement:
--   Definitions and structural lemmas for First Row Argument Conjugate Move Left Mul Inv Component Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/FirstRowArgumentConjugateMoveLeftMulInvComponentStatement.lean

import Mathlib
import Definitions.hex_57.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstRowArgumentConjugateMoveLeftMulInvComponent
import Mathlib
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_StepUnfold
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_83.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairPtsClasses
import Definitions.hex_af.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowMapVUpdateZero
import Definitions.hex_67.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EdgeFactorNeZero
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw


