-- Prove2me | solution 1 for GlobalTheory.KeyOriginTransport.isUnit_tmul_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:18:14.571471+00:00
-- url     : https://prove2.me/submissions/02639ed0-fd52-4925-8b0d-43c2caed543e

import Mathlib
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_a6.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomExtTensor
import Definitions.hex_57.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapTmulOne
import Theorems.hex_b4.hex_b8.Thm_GlobalTheory_KeyOriginTransport_exists_dvd_pow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginTransport
open GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginTransport
theorem _root_.solution {R₁ B₁ S₁ B DA : Type} [CommRing R₁] [CommRing B₁] [CommRing S₁] [IsDomain S₁]
    [IsDiscreteValuationRing S₁] [CommRing B] [CommRing DA] [Algebra R₁ B₁] [Algebra R₁ S₁]
    [Algebra B DA] (β : B →+* B₁) [Algebra R₁ (BC β DA)]
    (hD : algebraMap R₁ (BC β DA) = (algebraMap B₁ (BC β DA)).comp (algebraMap R₁ B₁))
    (x : R₁) (hx0 : algebraMap R₁ S₁ x ≠ 0) (hxu : ¬ IsUnit (algebraMap R₁ S₁ x))
    (hxB : IsUnit (algebraMap R₁ B₁ x)) :
    ∀ s ∈ nonZeroDivisors S₁, IsUnit (s ⊗ₜ[R₁] (1 : BC β DA)) := by
  intro s hs
  obtain ⟨n, hn⟩ := exists_dvd_pow (nonZeroDivisors.ne_zero hs) hx0 hxu
  have hu : IsUnit ((algebraMap R₁ S₁ x) ⊗ₜ[R₁] (1 : BC β DA)) := by
    rw [algebraMap_tmul_one, hD, RingHom.comp_apply]
    exact (hxB.map (algebraMap B₁ (BC β DA))).map
      (Algebra.TensorProduct.includeRight : BC β DA →ₐ[R₁] S₁ ⊗[R₁] BC β DA)
  have h := map_dvd (Algebra.TensorProduct.includeLeftRingHom : S₁ →+* S₁ ⊗[R₁] BC β DA) hn
  rw [map_pow] at h
  exact isUnit_of_dvd_unit h (hu.pow n)
end GlobalTheory.KeyOriginTransport
