-- Prove2me | Definitions.hex_ce.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumDoubledTargetRestrictBoxTensStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumDoubledTargetRestrictBoxTensStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T10:21:00.280258+00:00
-- url     : https://prove2.me/theorems/ce99e54d-69dc-5c9c-86d7-fcff9add7bc7
-- title:
--   Transported Weil Datum Doubled Target Restrict Box Tens Statement
-- statement:
--   Definitions and structural lemmas for Transported Weil Datum Doubled Target Restrict Box Tens Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumDoubledTargetRestrictBoxTensStatement.lean

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumDoubledTargetRestrictBoxTens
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


