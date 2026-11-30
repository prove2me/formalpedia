-- Prove2me | solution 1 for GlobalTheory.SepCentralizer.exists_annihilator_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:31:34.794449+00:00
-- url     : https://prove2.me/submissions/fc4fe23c-614e-4476-a65a-4a90efef4246

import Mathlib
import Definitions.hex_83.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqAevalOfCommuteOfSeparable
import Theorems.hex_d7.hex_41.Thm_GlobalTheory_SepCentralizer_exists_ne_zero_aeval_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.SepCentralizer
namespace GlobalTheory.SepCentralizer
theorem _root_.solution {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (g : Module.End K V) (hs : g.charpoly.Separable) (d : K[X]) :
    d ∣ g.charpoly → ∃ e : V, aeval g d e = 0 ∧ ∀ q : K[X], aeval g q e = 0 → d ∣ q := by
  induction d using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 =>
    intro h
    exact absurd (zero_dvd_iff.1 h) g.charpoly_monic.ne_zero
  | h1 hx =>
    intro _
    exact ⟨0, map_zero _, fun q _ => hx.dvd⟩
  | hpr i hp =>
    rename_i p
    intro h
    rcases i with _ | _ | i
    · exact ⟨0, map_zero _, fun q _ => by simp⟩
    · rw [zero_add, pow_one] at h ⊢
      obtain ⟨w, hw0, hw⟩ := exists_ne_zero_aeval_eq_zero g p hp.irreducible h
      refine ⟨w, hw, fun q hq => ?_⟩
      by_contra hnd
      obtain ⟨a, b, hab⟩ := (hp.irreducible.coprime_iff_not_dvd).2 hnd
      apply hw0
      have := congrArg (fun r => aeval g r w) hab
      simp only [map_add, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply, hw, hq,
        map_zero, add_zero, Module.End.one_apply] at this
      exact this.symm
    · exfalso
      have h2 : p * p ∣ g.charpoly := by
        refine dvd_trans ?_ h
        exact ⟨p ^ i, by ring⟩
      exact hp.not_isUnit (hs.squarefree p h2)
  | hcp hxy hx hy =>
    rename_i x y
    intro h
    have hco : IsCoprime x y := hxy.isCoprime
    obtain ⟨e₁, h1, h1'⟩ := hx (dvd_trans (dvd_mul_right x y) h)
    obtain ⟨e₂, h2, h2'⟩ := hy (dvd_trans (dvd_mul_left y x) h)
    refine ⟨e₁ + e₂, ?_, fun q hq => ?_⟩
    · rw [map_add]
      have a1 : aeval g (x * y) e₁ = 0 := by
        rw [mul_comm, map_mul, Module.End.mul_apply, h1, map_zero]
      have a2 : aeval g (x * y) e₂ = 0 := by
        rw [map_mul, Module.End.mul_apply, h2, map_zero]
      rw [a1, a2, add_zero]
    · rw [map_add] at hq
      have b1 : x ∣ q := by
        have : aeval g (q * y) e₁ = 0 := by
          have c := congrArg (aeval g y) hq
          rw [map_add, map_zero, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
            mul_comm y q] at c
          have c2 : aeval g (q * y) e₂ = 0 := by
            rw [map_mul, Module.End.mul_apply, h2, map_zero]
          rwa [c2, add_zero] at c
        exact hco.dvd_of_dvd_mul_right (h1' _ this)
      have b2 : y ∣ q := by
        have : aeval g (q * x) e₂ = 0 := by
          have c := congrArg (aeval g x) hq
          rw [map_add, map_zero, ← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul,
            mul_comm x q] at c
          have c2 : aeval g (q * x) e₁ = 0 := by
            rw [map_mul, Module.End.mul_apply, h1, map_zero]
          rwa [c2, zero_add] at c
        exact hco.symm.dvd_of_dvd_mul_right (h2' _ this)
      exact hco.mul_dvd b1 b2
end GlobalTheory.SepCentralizer
