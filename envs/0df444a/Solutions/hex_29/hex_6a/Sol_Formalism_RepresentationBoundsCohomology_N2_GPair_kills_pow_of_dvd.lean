-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.GPair.kills_pow_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T10:12:06.577362+00:00
-- url     : https://prove2.me/submissions/b52624dc-2281-497e-8afd-cf36a5bdedb9

import Definitions.hex_6d.hex_fa.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_Statement
import Definitions.hex_88.hex_54.Def_Formalism_LagrangeIdealLifts_LiftLagrangeIdealInt
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Theorems.hex_bf.hex_b4.Thm_Formalism_RepresentationBoundsCohomology_N2_GPair_kills_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {A : Type} [CommRing A] [Algebra ℤ_[ℓ] A] {G : GBase ℓ A}
  {D : Type} [AddCommGroup D] [Module A D] [Module ℤ_[ℓ] D] [IsScalarTower ℤ_[ℓ] A D]
namespace Formalism.RepresentationBoundsCohomology.N2
namespace GPair
theorem _root_.solution (P : GPair G D) {c : ℤ_[ℓ]} {v : ℕ} {a : A}
    (hc : c ∣ (ℓ : ℤ_[ℓ]) ^ v) (h : P.Kills (algebraMap ℤ_[ℓ] A c * a)) :
    P.Kills ((ℓ : A) ^ v * a) := by
  obtain ⟨k, hk⟩ := hc
  rw [show (ℓ : A) ^ v = algebraMap ℤ_[ℓ] A ((ℓ : ℤ_[ℓ]) ^ v) by simp, hk, map_mul,
    mul_comm (algebraMap ℤ_[ℓ] A c), mul_assoc]
  exact P.kills_mul _ h
end GPair
end Formalism.RepresentationBoundsCohomology.N2
