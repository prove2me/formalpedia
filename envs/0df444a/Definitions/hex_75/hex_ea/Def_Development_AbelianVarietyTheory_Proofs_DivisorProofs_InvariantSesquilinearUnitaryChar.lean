-- Prove2me | Definitions.hex_75.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearUnitaryChar
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantSesquilinearUnitaryChar
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T11:05:36.97687+00:00
-- url     : https://prove2.me/theorems/75ea6b42-7a79-56f6-bd0e-01bebaf91b98
-- title:
--   Invariant Sesquilinear Unitary Char
-- statement:
--   Definitions and structural lemmas for Invariant Sesquilinear Unitary Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantSesquilinearUnitaryChar.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_b1.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankZeta
import Definitions.hex_f6.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInvariantFormTransportStatement
import Definitions.hex_20.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankFormLinearExtensionStatement
import Definitions.hex_32.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankInSpanSmallFProductsStatement
import Definitions.hex_fc.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFConjProductMemFullRankStatement
import Definitions.hex_12.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInvariantFunctionalDetPowerStatement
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
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory.SplitFlip


