-- Prove2me | solution 2 for PI.Dv.Tr.mem_zl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:38:48.641482+00:00
-- url     : https://prove2.me/submissions/7567f831-3fca-4f44-bec3-1006206c8783

import Mathlib
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_b4.hex_97.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdempotentTransfer_DegGeOfInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.Tr
open Formalism.HN
variable {R : Type} [Ring R] {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
theorem solution {ρ : V →+ E} {L : Submodule R V} {u : E} : u ∈ zl ρ L ↔ ∃ x ∈ L, ρ x = u := by 
  exact Iff.rfl
