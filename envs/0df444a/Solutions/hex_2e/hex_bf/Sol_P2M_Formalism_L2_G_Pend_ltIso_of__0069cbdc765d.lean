-- Prove2me | solution 1 for P2M_Formalism_L2_G_Pend_ltIso_of__0069cbdc765d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:19:12.026032+00:00
-- url     : https://prove2.me/submissions/b220737f-0ce2-4147-a6af-945aa4690d3d

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_ec.hex_8f.Thm_Formalism_L2_G_Pend_ltIso_of
import Theorems.hex_3b.hex_8d.Thm_Formalism_L2_G_Pend_coeff_one_theta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution (g : G1 p) (hOk : g.Ok) {c : ℂ_[p]} (hc1 : ‖c‖ = 1)
    (hΘ : IntegralW (g.pt (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p) : MvPowerSeries Unit ℂ_[p])) : LTIso g := by
  have h1 := coeff_one_theta g hOk c
  have hc : c ∈ Wp p := by
    have : PowerSeries.coeff 1 (g.pt (MvPowerSeries.C c * Formalism.MainNotions.GL3Theta.logF p) : PowerSeries ℂ_[p]) ∈ Wp p :=
      hΘ (Finsupp.single () 1)
    rwa [h1] at this
  exact ltIso_of g hOk hc hc1 hΘ (by rw [h1]; exact hc1)
end Formalism.L2.G.Pend
