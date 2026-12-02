-- Prove2me | solution 2 for Formalism.L2.G.Pend.coefWf_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:14:53.038206+00:00
-- url     : https://prove2.me/submissions/11e1309f-949d-415f-a5c6-64a8056091a2

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_18.hex_30.Thm_Formalism_L2_G_Pend_inWf_iff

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
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}
namespace Formalism.L2.G.Pend
theorem _root_.solution {σ : Type*} (F : MvPowerSeries σ ℂ_[p]) :
    CoefWf F ↔ ∃ b : MvPowerSeries σ (K0 p), map (k0ToC p) b = F := by
  constructor
  · intro h
    choose b hb using fun n => (inWf_iff _).1 (h n)
    exact ⟨b, by ext n; exact hb n⟩
  · rintro ⟨b, rfl⟩ n
    rw [coeff_map]
    exact (inWf_iff _).2 ⟨_, rfl⟩
end Formalism.L2.G.Pend
