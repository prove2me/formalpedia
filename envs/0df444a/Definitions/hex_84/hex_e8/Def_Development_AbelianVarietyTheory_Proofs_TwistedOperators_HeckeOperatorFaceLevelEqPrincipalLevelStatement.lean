-- Prove2me | Definitions.hex_84.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeOperatorFaceLevelEqPrincipalLevelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeOperatorFaceLevelEqPrincipalLevelStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T15:34:51.845667+00:00
-- url     : https://prove2.me/theorems/84e81061-0b7b-5d35-811d-7358dfe9baa2
-- title:
--   Hecke Operator Face Level Eq Principal Level Statement
-- statement:
--   Definitions and structural lemmas for Hecke Operator Face Level Eq Principal Level Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeOperatorFaceLevelEqPrincipalLevelStatement.lean

import Mathlib
import Definitions.hex_56.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeOperatorFaceLevelEqPrincipalLevel
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_1a.hex_db.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartW
import Definitions.hex_39.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLeviFlagOfMemParabolic
import Definitions.hex_f7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelOperatorsAtPrimeOffLevelDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


