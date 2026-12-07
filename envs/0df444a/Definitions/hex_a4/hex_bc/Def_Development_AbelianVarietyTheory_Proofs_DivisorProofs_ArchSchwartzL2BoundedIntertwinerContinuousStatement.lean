-- Prove2me | Definitions.hex_a4.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchSchwartzL2BoundedIntertwinerContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchSchwartzL2BoundedIntertwinerContinuousStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:58:20.074089+00:00
-- url     : https://prove2.me/theorems/a4bcbd47-3c5a-5380-bf14-992b2cfb36b5
-- title:
--   Arch Schwartz L2 Bounded Intertwiner Continuous Statement
-- statement:
--   Definitions and structural lemmas for Arch Schwartz L2 Bounded Intertwiner Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArchSchwartzL2BoundedIntertwinerContinuousStatement.lean

import Mathlib
import Definitions.hex_e8.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchSchwartzL2BoundedIntertwinerContinuous
import Mathlib
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedSpaceVecPairAsAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open IsDedekindDomain NumberField MeasureTheory
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix ENNReal Classical
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chr incM)
attribute [local instance] Formalism.BasicNotions.Host.cmStar


