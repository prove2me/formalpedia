-- Prove2me | Definitions.hex_87.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilOperatorGroupVariableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilOperatorGroupVariableStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T21:57:27.890947+00:00
-- url     : https://prove2.me/theorems/87787f5e-c6e4-5584-84fa-0a8ffaab811d
-- title:
--   Continuous Transported Weil Operator Group Variable Statement
-- statement:
--   Definitions and structural lemmas for Continuous Transported Weil Operator Group Variable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousTransportedWeilOperatorGroupVariableStatement.lean

import Mathlib
import Definitions.hex_53.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilOperatorGroupVariable
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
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
open scoped Classical


