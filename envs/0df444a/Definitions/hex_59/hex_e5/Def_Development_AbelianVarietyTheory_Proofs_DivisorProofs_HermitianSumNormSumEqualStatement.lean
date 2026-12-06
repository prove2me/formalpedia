-- Prove2me | Definitions.hex_59.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSumNormSumEqualStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSumNormSumEqualStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:50:18.980863+00:00
-- url     : https://prove2.me/theorems/59e55b2d-d8ed-520d-98f5-5db840a8d76f
-- title:
--   Hermitian Sum Norm Sum Equal Statement
-- statement:
--   Definitions and structural lemmas for Hermitian Sum Norm Sum Equal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSumNormSumEqualStatement.lean

import Mathlib
import Definitions.hex_0a.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSumNormSumEqual
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_fd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLatticeZeroTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes GlobalTheory.EisRestrict
open GlobalTheory.Doubling (absE)


