-- Prove2me | Definitions.hex_bb.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleTransportedWeilDatumDoubledTargetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleTransportedWeilDatumDoubledTargetStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:54:44.483476+00:00
-- url     : https://prove2.me/theorems/bb764dc4-f943-5708-901e-dd3d26796801
-- title:
--   Siegel Rule Transported Weil Datum Doubled Target Statement
-- statement:
--   Definitions and structural lemmas for Siegel Rule Transported Weil Datum Doubled Target Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelRuleTransportedWeilDatumDoubledTargetStatement.lean

import Mathlib
import Definitions.hex_8b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelRuleTransportedWeilDatumDoubledTarget
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_cb.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUgReindex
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


