-- Prove2me | Definitions.hex_82.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftEigenvalueLowerBoundBasePlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftEigenvalueLowerBoundBasePlaceStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:17:41.954516+00:00
-- url     : https://prove2.me/theorems/82994caa-75a3-57bf-933d-536cc06a8a15
-- title:
--   Log Lift Eigenvalue Lower Bound Base Place Statement
-- statement:
--   Definitions and structural lemmas for Log Lift Eigenvalue Lower Bound Base Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogLiftEigenvalueLowerBoundBasePlaceStatement.lean

import Mathlib
import Definitions.hex_cb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLiftEigenvalueLowerBoundBasePlace
import Definitions.hex_c5.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalDegreeUpperC
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
import Definitions.hex_7f.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RealisedChainTorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Formalism.L2.Pj Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows GlobalTheory.LowRow
open Formalism.IndefR.Cx GlobalTheory.BigOn


