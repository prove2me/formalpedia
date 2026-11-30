-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.vGeK_of_zpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:52:21.932369+00:00
-- url     : https://prove2.me/submissions/0b5cd118-5fee-4594-82fd-a533c0f60d09

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_34.hex_8e.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_TheoremOfAlternateForm
import Theorems.hex_6f.hex_86.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_piK_ne
import Theorems.hex_08.hex_ce.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vsc_def
import Theorems.hex_a0.hex_2e.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vGeK_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
variable {p : ℕ} [Fact p.Prime] (X : Sys p)
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (hfr : IsFractionRing X.G.O X.G.Kf) {x : X.G.Kf} {g : ℝ} {n : ℤ} (a : X.G.O)
    (hn : g * (X.eO : ℝ) ≤ n) (hx : x = piK X ^ n * algebraMap X.G.O X.G.Kf a) : X.vGeK x g := by
  rw [vGeK_iff]
  have hc : ⌈g * (X.eO : ℝ)⌉ ≤ n := Int.ceil_le.mpr hn
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hc)
  refine ⟨X.vp ^ k * a, ?_⟩
  have hn' : n = ⌈g * (X.eO : ℝ)⌉ + k := by omega
  rw [hx, hn', zpow_add₀ (piK_ne X hfr), zpow_natCast, map_mul, map_pow, vsc_def, mul_assoc]
end Formalism.MainNotions.FormalGroupSystem.Pf
