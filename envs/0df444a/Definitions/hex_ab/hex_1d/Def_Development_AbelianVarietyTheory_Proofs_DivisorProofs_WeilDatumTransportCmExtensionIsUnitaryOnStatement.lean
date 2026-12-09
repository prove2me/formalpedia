-- Prove2me | Definitions.hex_ab.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportCmExtensionIsUnitaryOnStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportCmExtensionIsUnitaryOnStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T18:59:58.751389+00:00
-- url     : https://prove2.me/theorems/ab1d4888-4baa-52ef-b58f-69f584e8b198
-- title:
--   Weil Datum Transport Cm Extension Is Unitary On Statement
-- statement:
--   Definitions and structural lemmas for Weil Datum Transport Cm Extension Is Unitary On Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilDatumTransportCmExtensionIsUnitaryOnStatement.lean

import Mathlib
import Definitions.hex_58.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportCmExtensionIsUnitaryOn
import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


