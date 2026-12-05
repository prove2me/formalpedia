-- Prove2me | Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T22:49:05.587415+00:00
-- url     : https://prove2.me/theorems/6a354942-2d18-5ce2-b11b-e33054a1d12c
-- title:
--   Subgroup Average Linear Translate Const
-- statement:
--   Definitions and structural lemmas for Subgroup Average Linear Translate Const, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubgroupAverageLinearTranslateConst.lean

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_ed.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliserStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
namespace GlobalTheory.AvgLin
end GlobalTheory.AvgLin


