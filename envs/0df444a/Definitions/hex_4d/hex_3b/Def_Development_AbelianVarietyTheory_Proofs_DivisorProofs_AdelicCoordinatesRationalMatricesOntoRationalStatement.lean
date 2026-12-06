-- Prove2me | Definitions.hex_4d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCoordinatesRationalMatricesOntoRationalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCoordinatesRationalMatricesOntoRationalStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T21:04:14.605463+00:00
-- url     : https://prove2.me/theorems/4d3b89dc-9137-57ed-b9f3-9397c6110ad9
-- title:
--   Adelic Coordinates Rational Matrices Onto Rational Statement
-- statement:
--   Definitions and structural lemmas for Adelic Coordinates Rational Matrices Onto Rational Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicCoordinatesRationalMatricesOntoRationalStatement.lean

import Mathlib
import Definitions.hex_1a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicCoordinatesRationalMatricesOntoRational
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (incM)
open GlobalTheory.ThetaTransform
attribute [local instance] Formalism.BasicNotions.Host.cmStar


