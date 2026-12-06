-- Prove2me | Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumns
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumns
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:56:14.618373+00:00
-- url     : https://prove2.me/theorems/0b7e88e9-449b-56d8-81ac-7d6af001861f
-- title:
--   Exists Rational Point Swapping First Columns
-- statement:
--   Definitions and structural lemmas for Exists Rational Point Swapping First Columns, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalPointSwappingFirstColumns.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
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
noncomputable section
namespace GlobalTheory.EisCT
section Swap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Swap
end GlobalTheory.EisCT
end


