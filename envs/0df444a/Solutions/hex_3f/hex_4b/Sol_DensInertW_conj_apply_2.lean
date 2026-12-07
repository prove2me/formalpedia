-- Prove2me | solution 2 for DensInertW.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:44:18.980966+00:00
-- url     : https://prove2.me/submissions/1f035149-7f8f-485e-8f00-fc94a28ad44a

import Mathlib
import Definitions.hex_56.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InertDensity_ExistsTraceNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Polynomial
open DensInertW
variable {K L : Type} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]
omit [Fintype L]
theorem solution (x : L) : conj K x = x ^ Fintype.card K := by 
  rfl
