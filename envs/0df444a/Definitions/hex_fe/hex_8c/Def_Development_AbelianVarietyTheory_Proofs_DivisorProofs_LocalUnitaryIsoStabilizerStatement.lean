-- Prove2me | Definitions.hex_fe.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:37:03.816344+00:00
-- url     : https://prove2.me/theorems/fe8cf4d6-2640-50e6-b900-7eb56f648a85
-- title:
--   Local Unitary Iso Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Local Unitary Iso Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalUnitaryIsoStabilizerStatement.lean

import Mathlib
import Definitions.hex_7f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryIsoStabilizer
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_21.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocKLeLocU
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvMemDoubleCosetAndComm
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine


