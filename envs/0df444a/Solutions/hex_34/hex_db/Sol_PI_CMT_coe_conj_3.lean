-- Prove2me | solution 3 for PI.CMT.coe_conj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:45:59.286645+00:00
-- url     : https://prove2.me/submissions/c853eb88-1bf2-4eac-b52c-b1cf24418c05

import Mathlib
import Definitions.hex_cb.hex_86.Def_Formalism_PeriodIntegrals_CMTraceOnto
import Definitions.hex_bf.hex_53.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CMTraceSurjective_IsTrMulConjOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CMT
open NumberField
variable {K : Type*} [Field K] [StarRing K]
theorem solution (x : 𝓞 K) : ((conj x : 𝓞 K) : K) = star (x : K) := by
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
