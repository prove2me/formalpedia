-- Prove2me | Definitions.hex_24.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProductStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProductStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T06:22:42.354899+00:00
-- url     : https://prove2.me/theorems/24d0e6aa-0378-5512-b8b8-ba3c043a1e74
-- title:
--   Doubled Weil Datum Diag Acts On External Product Statement
-- statement:
--   Definitions and structural lemmas for Doubled Weil Datum Diag Acts On External Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledWeilDatumDiagActsOnExternalProductStatement.lean

import Mathlib
import Definitions.hex_70.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledWeilDatumDiagActsOnExternalProduct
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


