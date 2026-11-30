-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmplePow_range_mono_8b0a9ce9a67e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:19:24.048403+00:00
-- url     : https://prove2.me/submissions/0afa496f-7440-4334-8b9a-7340ca0b01c7

import Mathlib
import Definitions.hex_1e.hex_4a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_VeryAmplePowSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_d3.hex_23.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PVeryAmplePow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Pointwise
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}
namespace GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
theorem _root_.solution {r j : ℕ} (h : Fin (r + 1) → Ω) :
    Set.range (mono (j := j) h) = Set.range h ^ j := by
  ext a
  rw [Set.mem_pow_iff_prod]
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fun t => h (w t), fun t => ⟨w t, rfl⟩, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    choose w hw using hf
    exact ⟨w, by simp only [mono, hw]⟩
end GroundTheory.Heights₂.Heights.Kleiman.VeryAmplePow
