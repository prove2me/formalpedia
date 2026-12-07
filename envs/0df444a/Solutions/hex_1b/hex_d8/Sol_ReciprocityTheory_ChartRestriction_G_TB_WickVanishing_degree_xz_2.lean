-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.TB.WickVanishing.degree_xz
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:42:08.075983+00:00
-- url     : https://prove2.me/submissions/7b1a6e57-a918-43c2-9d07-455f6025ba56

import Definitions.hex_e5.hex_fa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GaugeBilinearTermEqNegDoubleSum
import Definitions.hex_c8.hex_ad.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_HStable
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
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Finsupp
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB ReciprocityTheory.ChartRestriction.G.TB.WickVanishing
variable {R : Type} [CommRing R] {d : ℕ} {O : Type} [CommRing O] [StarRing O]
  {k : Type} [CommRing k] [Algebra ℚ k] [Algebra R k]
theorem solution (j i : Fin d) : (single ((0 : Fin 2), j) 1 + single ((1 : Fin 2), i) 1).degree = 2 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
