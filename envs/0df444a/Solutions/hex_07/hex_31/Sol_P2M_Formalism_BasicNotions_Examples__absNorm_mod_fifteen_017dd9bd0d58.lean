-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__absNorm_mod_fifteen_017dd9bd0d58
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:32:42.633137+00:00
-- url     : https://prove2.me/submissions/52dc160b-0b2b-4290-ad94-f78de6112df5

import Definitions.hex_e5.hex_49.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TwCore
import Definitions.hex_d9.hex_ce.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UrPkgNonempty
import Definitions.hex_0a.hex_e8.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocH
import Definitions.hex_09.hex_b7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NDLocI

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain IsLocalRing Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc LB
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (E : Type) [Field E] [NumberField E] {p : ℕ} (hp : p.Prime) (h15 : p % 15 = 1)
    {v : HeightOneSpectrum (𝓞 E)} (hv : v ∈ placesOver E p) : Ideal.absNorm v.asIdeal % 15 = 1 := by
  haveI := v.isMaximal
  obtain ⟨q, n, -, hqP, hq, hN⟩ := Ideal.exists_prime_and_absNorm_eq_pow v.asIdeal
  have hpP : ((p : ℕ) : 𝓞 E) ∈ v.asIdeal := hv
  have hqp : q = p := by
    by_contra hne
    obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr (Ne.symm hne))
    have h1 := congrArg (Int.cast : ℤ → 𝓞 E) hab
    push_cast at h1
    have hmem : (1 : 𝓞 E) ∈ v.asIdeal := by
      rw [← h1]
      exact v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hpP) (v.asIdeal.mul_mem_left _ hqP)
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hmem)
  rw [hN, hqp, Nat.pow_mod, h15, one_pow]
  all_goals norm_num
end Formalism.BasicNotions.Examples₂
