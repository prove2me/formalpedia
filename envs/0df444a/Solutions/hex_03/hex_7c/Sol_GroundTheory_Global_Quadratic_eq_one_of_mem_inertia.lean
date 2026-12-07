-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.eq_one_of_mem_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:36:32.469079+00:00
-- url     : https://prove2.me/submissions/5331009d-d5ba-4d52-9ede-7398e11914f2

import Mathlib
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Definitions.hex_c1.hex_3a.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticLegendre
import Theorems.hex_91.hex_74.Thm_GroundTheory_Global_Quadratic_eq_one_or_eq_conj
import Theorems.hex_fb.hex_54.Thm_GroundTheory_Global_Quadratic_conj_sqrtDiscr
import Theorems.hex_ec.hex_87.Thm_GroundTheory_Global_Quadratic_intCast_mem_iff
import Theorems.hex_54.hex_60.Thm_GroundTheory_Global_Quadratic_sqrtDiscr_not_mem_of_not_dvd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Module
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
open RationalSymbol
variable (v : HeightOneSpectrum (𝓞 ℚ)) (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver v.asIdeal]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution (hp : prime v ≠ 2) (h : ¬ (prime v : ℤ) ∣ discr K) {σ : Gal(K/ℚ)}
    (hσ : σ ∈ w.asIdeal.inertia Gal(K/ℚ)) : σ = 1 := by
  rcases eq_one_or_eq_conj K σ with hs | hs
  · exact hs
  exfalso
  subst hs
  have hm : conjRing K (sqrtDiscr K) - sqrtDiscr K ∈ w.asIdeal := hσ (sqrtDiscr K)
  rw [conj_sqrtDiscr, show -sqrtDiscr K - sqrtDiscr K = -(((2 : ℤ) : 𝓞 K) * sqrtDiscr K) by
    push_cast; ring, neg_mem_iff] at hm
  rcases w.isPrime.mem_or_mem hm with h2 | h2
  · have hd := (intCast_mem_iff K v w 2).1 h2
    have hpr : (prime v).Prime := Fact.out
    have : prime v ∣ 2 := by exact_mod_cast hd
    exact hp ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).1 this)
  · exact sqrtDiscr_not_mem_of_not_dvd K v w h h2
end GroundTheory.Global.Quadratic
