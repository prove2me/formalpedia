-- Prove2me | Definitions.hex_e8.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitarySplittingTransportedDoubledWeilDatumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitarySplittingTransportedDoubledWeilDatumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:30:23.827064+00:00
-- url     : https://prove2.me/theorems/e8063b01-0d08-5a6e-a2a2-7976f0a37ff4
-- title:
--   Is Unitary Splitting Transported Doubled Weil Datum Statement
-- statement:
--   Definitions and structural lemmas for Is Unitary Splitting Transported Doubled Weil Datum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitarySplittingTransportedDoubledWeilDatumStatement.lean

import Mathlib
import Definitions.hex_7b.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitarySplittingTransportedDoubledWeilDatum
import Mathlib
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_11.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ImportsBis
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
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


