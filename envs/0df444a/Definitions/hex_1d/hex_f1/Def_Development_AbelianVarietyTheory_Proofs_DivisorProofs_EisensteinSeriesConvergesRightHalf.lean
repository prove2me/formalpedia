-- Prove2me | Definitions.hex_1d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesConvergesRightHalf
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinSeriesConvergesRightHalf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T05:52:25.896811+00:00
-- url     : https://prove2.me/theorems/1df183b0-d2a1-524d-a272-1349bf2846b1
-- title:
--   Eisenstein Series Converges Right Half
-- statement:
--   Definitions and structural lemmas for Eisenstein Series Converges Right Half, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinSeriesConvergesRightHalf.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_2c.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFirstColumnPositiveStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariantStatement
import Definitions.hex_2d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsExistStatement
import Definitions.hex_c2.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightLowerBoundStatement
import Definitions.hex_44.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.EisMidHt
end GlobalTheory.EisMidHt
end


