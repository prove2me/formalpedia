-- Prove2me | solution 1 for Formalism.L2.G.Pend.dvd_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:36:17.874434+00:00
-- url     : https://prove2.me/submissions/0c4a5484-0428-46c9-abb0-eafd0e807f62

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_a2.hex_30.Thm_Formalism_L2_G_Pend_norm_wToC_unit
import Theorems.hex_2c.hex_7a.Thm_Formalism_L2_G_Pend_r_pos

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
namespace Formalism.L2.G.Pend
theorem _root_.solution {x : WW p} {N : ℕ} (h : ‖wToC p x‖ ≤ ((p : ℝ)⁻¹) ^ N) : (p : WW p) ^ N ∣ x := by
  by_cases hx : x = 0
  · rw [hx]; exact dvd_zero _
  obtain ⟨k, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx (WittVector.irreducible p (k := kb p))
  rw [hu, map_mul, map_pow, map_natCast, norm_mul, norm_wToC_unit, one_mul, norm_pow, norm_p_C] at h
  have hNk : N ≤ k := (pow_le_pow_iff_right_of_lt_one₀ (r_pos p) (r_lt_one p)).1 h
  rw [hu]
  exact Dvd.dvd.mul_left (pow_dvd_pow _ hNk) _
end Formalism.L2.G.Pend
