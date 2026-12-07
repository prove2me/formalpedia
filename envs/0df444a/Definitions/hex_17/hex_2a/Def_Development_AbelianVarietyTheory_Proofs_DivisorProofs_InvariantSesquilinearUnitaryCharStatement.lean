-- Prove2me | Definitions.hex_17.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearUnitaryCharStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearUnitaryCharStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:07:45.216633+00:00
-- url     : https://prove2.me/theorems/172a2cfa-cf9a-5bf9-846e-a9069ca10806
-- title:
--   Invariant Sesquilinear Unitary Char Statement
-- statement:
--   Definitions and structural lemmas for Invariant Sesquilinear Unitary Char Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSesquilinearUnitaryCharStatement.lean

import Mathlib
import Definitions.hex_75.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearUnitaryChar
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


