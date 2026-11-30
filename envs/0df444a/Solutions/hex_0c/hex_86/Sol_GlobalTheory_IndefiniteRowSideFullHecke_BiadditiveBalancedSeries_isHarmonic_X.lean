-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries.isHarmonic_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:26:25.732907+00:00
-- url     : https://prove2.me/submissions/5cd714ba-1174-427d-a8d4-49c71460b179

import Mathlib
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_21.hex_f5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasSubstEv
import Definitions.hex_95.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_BiadditiveBalancedSeries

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
open MvPowerSeries NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
variable {E : Type} [Field E] [NumberField E]
variable {k : Type} [Field k]
namespace GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
theorem _root_.solution [IsCMField E] (r : (E →+* k) → ℕ) {n : ℕ}
    (p : (Σ τ : E →+* k, Fin (r τ)) × Fin n) :
    IsHarmonic r (MvPolynomial.X p : MvPolynomial _ k) := by
  classical
  intro τ i i'
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp
end GlobalTheory.IndefiniteRowSideFullHecke.BiadditiveBalancedSeries
