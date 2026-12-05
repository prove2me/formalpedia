-- Prove2me | Definitions.hex_8b.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMul
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageProdMulEqMul
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T22:52:28.358494+00:00
-- url     : https://prove2.me/theorems/8beff9c7-0239-5bef-96fa-c7b4cfcc647b
-- title:
--   Subgroup Average Prod Mul Eq Mul
-- statement:
--   Definitions and structural lemmas for Subgroup Average Prod Mul Eq Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SubgroupAverageProdMulEqMul.lean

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
namespace GlobalTheory.AvgProd
end GlobalTheory.AvgProd


