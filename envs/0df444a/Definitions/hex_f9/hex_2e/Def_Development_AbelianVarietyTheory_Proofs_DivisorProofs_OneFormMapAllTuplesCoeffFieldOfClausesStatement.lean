-- Prove2me | Definitions.hex_f9.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormMapAllTuplesCoeffFieldOfClausesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormMapAllTuplesCoeffFieldOfClausesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-10T11:51:44.033814+00:00
-- url     : https://prove2.me/theorems/f92e7918-6ddb-5b48-a2fb-01eeb94c4fa4
-- title:
--   One Form Map All Tuples Coeff Field Of Clauses Statement
-- statement:
--   Definitions and structural lemmas for One Form Map All Tuples Coeff Field Of Clauses Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OneFormMapAllTuplesCoeffFieldOfClausesStatement.lean

import Mathlib
import Definitions.hex_c0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormMapAllTuplesCoeffFieldOfClauses
import Definitions.hex_c8.hex_01.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NormalFam
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsSpanOfOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


