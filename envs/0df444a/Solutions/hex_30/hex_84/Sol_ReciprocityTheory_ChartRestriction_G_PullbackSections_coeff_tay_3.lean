-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.PullbackSections.coeff_tay
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:38:28.296042+00:00
-- url     : https://prove2.me/submissions/70d7e853-7ab6-42ca-8d06-c8956a9f63a2

import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.PullbackSections
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open scoped ContDiff
variable {g : ℕ}
theorem solution (θ : (Fin g → ℂ) → ℂ) (s : Multiset (Fin g → ℂ)) (n : Fin 1 × Fin g →₀ ℕ) :
    coeff n (tay θ s) = mD θ 0 (dirs n + s) / fct n := by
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
  | (try unfold coeff; try unfold tay; try unfold dirs; first | rfl | omega | ring | norm_num | simp_all | grind)
