-- Prove2me | Definitions.hex_d9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagThetaProductEqScalarSmulStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagThetaProductEqScalarSmulStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:07.037662+00:00
-- url     : https://prove2.me/theorems/d93438d4-c416-5bd9-8248-1ebbc9d1ec97
-- title:
--   Doubled Weil Datum Diag Theta Product Eq Scalar Smul Statement
-- statement:
--   Definitions and structural lemmas for Doubled Weil Datum Diag Theta Product Eq Scalar Smul Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilDatumDiagThetaProductEqScalarSmulStatement.lean

import Mathlib
import Definitions.hex_8c.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagThetaProductEqScalarSmul
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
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
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


