-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.map_mem_maximalIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:51:35.501486+00:00
-- url     : https://prove2.me/submissions/5ca133b4-25fb-46b9-aaa5-e963edcedfcb

import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_74.hex_1b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraVal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain IsLocalRing
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [CommRing B]
    [IsLocalRing B] (g : A →+* B) (l : ℕ) (hl0 : (l : A) ≠ 0) (hl : (l : B) ∈ maximalIdeal B) (y : A)
    (hy : y ∈ maximalIdeal A) : g y ∈ maximalIdeal B := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  have hne : Ideal.span {(l : A)} ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hne hϖ
  have hyn : y ^ n ∈ Ideal.span {(l : A)} := by
    rw [hn, ← Ideal.span_singleton_pow, ← hϖ.maximalIdeal_eq]
    exact Ideal.pow_mem_pow hy n
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hyn
  have hpow : g y ^ n ∈ maximalIdeal B := by
    rw [← map_pow, ← hc, map_mul, map_natCast]
    exact Ideal.mul_mem_left _ _ hl
  exact (maximalIdeal.isMaximal B).isPrime.mem_of_pow_mem n hpow
end Formalism.MainNotions.Inhab
