-- Prove2me | solution 2 for PI.BeDiagZp.SubstW.deg_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:23:49.043512+00:00
-- url     : https://prove2.me/submissions/c459558c-b8fd-4b9d-a149-4f2d9461f9f2

import Definitions.hex_61.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOps
import Definitions.hex_3f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_PowerSeriesDiagonalLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BeDiagZp PI.BeDiagZp.SubstW
variable {p : ℕ} [Fact p.Prime]
theorem solution {σ : Type*} (α : σ →₀ ℕ) : (α.sum fun _ k => k) = α.degree := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
