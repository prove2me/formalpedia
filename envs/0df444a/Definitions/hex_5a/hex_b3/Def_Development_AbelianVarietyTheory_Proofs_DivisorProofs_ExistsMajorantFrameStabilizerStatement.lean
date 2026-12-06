-- Prove2me | Definitions.hex_5a.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMajorantFrameStabilizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMajorantFrameStabilizerStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:42.343485+00:00
-- url     : https://prove2.me/theorems/5ab34de4-ca61-5a85-a2b3-bf1bc242b8fb
-- title:
--   Exists Majorant Frame Stabilizer Statement
-- statement:
--   Definitions and structural lemmas for Exists Majorant Frame Stabilizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMajorantFrameStabilizerStatement.lean

import Mathlib
import Definitions.hex_6c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMajorantFrameStabilizer
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)


