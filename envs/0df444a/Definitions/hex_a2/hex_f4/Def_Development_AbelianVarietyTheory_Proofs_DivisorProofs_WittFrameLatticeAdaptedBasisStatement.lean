-- Prove2me | Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasisStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T06:06:27.111893+00:00
-- url     : https://prove2.me/theorems/a2f403c0-c1dc-5fef-8d7e-ab83c345cdd6
-- title:
--   Witt Frame Lattice Adapted Basis Statement
-- statement:
--   Definitions and structural lemmas for Witt Frame Lattice Adapted Basis Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WittFrameLatticeAdaptedBasisStatement.lean

import Mathlib
import Definitions.hex_c1.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasis
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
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


