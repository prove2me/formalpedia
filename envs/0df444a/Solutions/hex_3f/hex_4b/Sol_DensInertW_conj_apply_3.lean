-- Prove2me | solution 3 for DensInertW.conj_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:29:13.420621+00:00
-- url     : https://prove2.me/submissions/c62da82d-7cc8-40bc-8028-b5f0d5a4b26f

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
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold conj; try unfold Fintype.card; first | rfl | simp_all | ring | omega | grind | aesop)
