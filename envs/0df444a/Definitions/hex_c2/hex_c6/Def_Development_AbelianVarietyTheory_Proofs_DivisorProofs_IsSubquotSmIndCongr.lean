-- Prove2me | Definitions.hex_c2.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubquotSmIndCongr
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T17:44:28.097912+00:00
-- url     : https://prove2.me/theorems/c2c654cc-9c4a-4113-ada5-fb1324e87f95
-- title:
--   Is Subquot Sm Ind Congr
-- statement:
--   Definitions and structural lemmas for Is Subquot Sm Ind Congr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSubquotSmIndCongr.lean

import Mathlib
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_43.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockTriangularOneAddMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.LGrp ValuativeRel
open scoped NNReal
namespace GlobalTheory.LGrp.SatakeCompare
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (n : Type) [Fintype n] [DecidableEq n] [LinearOrder n]
end GlobalTheory.LGrp.SatakeCompare


