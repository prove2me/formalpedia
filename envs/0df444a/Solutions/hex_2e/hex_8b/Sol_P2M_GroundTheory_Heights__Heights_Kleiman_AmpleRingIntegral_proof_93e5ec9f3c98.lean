-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_AmpleRingIntegral_proof_93e5ec9f3c98
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T03:29:09.315267+00:00
-- url     : https://prove2.me/submissions/570c213e-a2d7-4083-8c1a-c96d551c2f32

import Mathlib
import Definitions.hex_6c.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AmpleRingIntegralSt
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_a9.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleRingIntegral
import Theorems.hex_aa.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_AmpleRingIntegral_mem_valuationSubring_60d82b00b37e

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
open MvPolynomial
namespace GroundTheory.Heights₂.Heights.Kleiman
namespace AmpleRingIntegral
theorem _root_.solution : AmpleRingIntegral.Statement := by
  intro S _ N Ω _ _ x H D j hj f hf
  set B := ampleBase (S := S) D.h j
  rcases (support x).eq_empty_or_nonempty with hne | hne
  ·
    have hI : IsEmpty (Chart x) := ⟨fun I => by
      obtain ⟨i, hi⟩ := I.2.1
      have := I.2.2 hi; rw [hne] at this; exact absurd this (Finset.notMem_empty i)⟩
    obtain ⟨t, ht⟩ := D.finite j hj
    have htop : Submodule.span B (t : Set Ω) = ⊤ :=
      eq_top_iff.mpr fun z _ => ht (by simp [ampleRing])
    refine IsIntegral.of_mem_of_fg (⊤ : Subalgebra B Ω) ?_ f trivial
    rw [Algebra.top_toSubmodule, ← htop]
    exact ⟨t, rfl⟩
  · have key : f ∈ ⨅ V : {V : ValuationSubring Ω // (B : Set Ω) ⊆ V.toSubring}, V.1.toSubring :=
      Subring.mem_iInf.mpr fun V => AmpleRingIntegral.mem_valuationSubring D j hj hne V.1 V.2 hf
    rw [iInf_valuationSubring_superset] at key
    have hcl : Subring.closure (B : Set Ω) = B.toSubring := Subring.closure_eq B.toSubring
    rw [hcl] at key
    exact key
end AmpleRingIntegral
end GroundTheory.Heights₂.Heights.Kleiman
