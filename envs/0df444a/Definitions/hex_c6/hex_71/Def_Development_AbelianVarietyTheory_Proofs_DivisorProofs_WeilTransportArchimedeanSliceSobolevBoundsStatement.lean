-- Prove2me | Definitions.hex_c6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilTransportArchimedeanSliceSobolevBoundsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilTransportArchimedeanSliceSobolevBoundsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-10T10:57:56.968961+00:00
-- url     : https://prove2.me/theorems/c6717c6c-41eb-5b87-b32d-7773918d7c81
-- title:
--   Weil Transport Archimedean Slice Sobolev Bounds Statement
-- statement:
--   Definitions and structural lemmas for Weil Transport Archimedean Slice Sobolev Bounds Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilTransportArchimedeanSliceSobolevBoundsStatement.lean

import Mathlib
import Definitions.hex_51.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilTransportArchimedeanSliceSobolevBounds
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


