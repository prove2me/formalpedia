-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.Lap.frameE_eq_frameAB
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:00.914412+00:00
-- url     : https://prove2.me/submissions/87c01128-7a9a-4065-854e-79284b293756

import Definitions.hex_54.hex_a0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMC
import Definitions.hex_25.hex_4d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_EvalMD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open Matrix ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap.EvalC
universe u
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
theorem solution {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℂ) (E : Fin n → Fin n → Module.End ℂ M) :
    frameE Q E = EvalC.frameAB (Q⁻¹)ᵀ Qᵀ E := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold frameE; try unfold EvalC.frameAB; first | rfl | omega | ring | norm_num | simp_all | grind)
