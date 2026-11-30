-- Prove2me | solution 1 for KStar.Selmer.zmod_baer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:45:35.074506+00:00
-- url     : https://prove2.me/submissions/6a178b96-e00c-4801-8e4d-9700f25e4244

import Definitions.hex_7f.hex_cc.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_H1cEqH1
import Definitions.hex_49.hex_2c.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_SelmerDuality_ZModInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace KStar.Selmer
open Matrix Module
variable {N : ℕ} [NeZero N] {M M' : Type*} [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup M']
  [Module (ZMod N) M']
private theorem zmod_dbl_ann (d y : ZMod N) (h : ∀ r : ZMod N, r * d = 0 → r * y = 0) :
    ∃ c : ZMod N, y = c * d := by
  obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective d
  obtain ⟨b, rfl⟩ := ZMod.natCast_zmod_surjective y
  obtain ⟨m, hm⟩ := Nat.gcd_dvd_right a N
  obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a N
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · exact absurd (by rw [hm, h0, mul_zero]) (NeZero.ne N)
    · exact h0
  have h1 : (m : ZMod N) * a = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨a', ?_⟩
    calc m * a = m * (a.gcd N * a') := by rw [← ha']
      _ = (a.gcd N * m) * a' := by ring
      _ = N * a' := by rw [← hm]
  have h2 := h _ h1
  rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at h2
  have h3 : a.gcd N * m ∣ b * m := by rw [← hm, mul_comm]; exact h2
  obtain ⟨k, hk⟩ := Nat.dvd_of_mul_dvd_mul_right hm0 h3
  have h4 : ((a.gcd N : ℕ) : ZMod N) = (a : ZMod N) * ((Nat.gcdA a N : ℤ) : ZMod N) := by
    have := congrArg (fun t : ℤ => (t : ZMod N)) (Nat.gcd_eq_gcd_ab a N)
    simpa using this
  refine ⟨((Nat.gcdA a N : ℤ) : ZMod N) * k, ?_⟩
  rw [hk, Nat.cast_mul, h4]
  ring
omit [NeZero N] in
private theorem zmod_ideal_gen (I : Ideal (ZMod N)) :
    ∃ d ∈ I, ∀ x ∈ I, ∃ r : ZMod N, x = r * d := by
  have : IsPrincipalIdealRing (ZMod N) :=
    IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod N)) (ZMod.ringHom_surjective _)
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal I).principal
  refine ⟨d, hd ▸ Submodule.mem_span_singleton_self d, fun x hx => ?_⟩
  rw [hd, Submodule.mem_span_singleton] at hx
  obtain ⟨r, rfl⟩ := hx
  exact ⟨r, rfl⟩
end KStar.Selmer
end

set_option autoImplicit false
open KStar KStar.Selmer
open Matrix Module
variable {N : ℕ} [NeZero N] {M M' : Type*} [AddCommGroup M] [Module (ZMod N) M] [AddCommGroup M']
  [Module (ZMod N) M']
namespace KStar.Selmer
theorem _root_.solution : Module.Baer (ZMod N) (ZMod N) := by
  intro I g
  obtain ⟨d, hd, hI⟩ := zmod_ideal_gen I
  obtain ⟨c, hc⟩ := zmod_dbl_ann d (g ⟨d, hd⟩) (fun r hr => by
    have : r • (⟨d, hd⟩ : I) = 0 := Subtype.ext hr
    rw [← smul_eq_mul, ← map_smul, this, map_zero])
  refine ⟨LinearMap.toSpanSingleton _ _ c, fun x hx => ?_⟩
  obtain ⟨r, rfl⟩ := hI x hx
  have : (⟨r * d, hx⟩ : I) = r • (⟨d, hd⟩ : I) := rfl
  rw [this, map_smul, hc, LinearMap.toSpanSingleton_apply, smul_eq_mul, smul_eq_mul]
  ring
end KStar.Selmer
