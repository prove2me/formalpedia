-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Pdiv.TL.limJ_lt_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:25:56.582677+00:00
-- url     : https://prove2.me/submissions/2ee01f6a-5e24-4d4c-b901-cd1ea036a53f

import Definitions.hex_4d.hex_aa.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_FmodConst
import Definitions.hex_7a.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_TopLimitModules_LimJMemSmulTop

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
open MvPowerSeries
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Pdiv.TL
variable {T : Type} [CommRing T]
namespace ReciprocityTheory.ChartRestriction.G.Pdiv.TL
theorem _root_.solution {σ : Type} [Finite σ] (i0 : σ) (k : ℕ) (x : σ →₀ ℕ) (hx : x.degree < k + 1) :
    x < Finsupp.equivFunOnFinite.symm (fun _ : σ => k + 1) := by
  classical
  have hle : ∀ i, x i ≤ x.degree := fun i => by
    by_cases hi : i ∈ x.support
    · exact Finset.single_le_sum (f := fun j => x j) (fun _ _ => Nat.zero_le _) hi
    · have h0 : x i = 0 := by
        by_contra h'
        exact hi (Finsupp.mem_support_iff.mpr h')
      rw [h0]
      exact Nat.zero_le _
  refine lt_of_le_of_ne (fun i => ?_) (fun h => ?_)
  · show x i ≤ k + 1
    have := hle i
    omega
  · have h2 : x i0 = k + 1 := by
      rw [h]
      rfl
    have := hle i0
    omega
end ReciprocityTheory.ChartRestriction.G.Pdiv.TL
