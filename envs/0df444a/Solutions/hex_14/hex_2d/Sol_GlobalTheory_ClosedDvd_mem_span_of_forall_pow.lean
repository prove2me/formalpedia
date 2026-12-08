-- Prove2me | solution 1 for GlobalTheory.ClosedDvd.mem_span_of_forall_pow
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:42:51.128569+00:00
-- url     : https://prove2.me/submissions/12f08bac-4e9f-4f46-999d-7127debc224f

import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option autoImplicit false

theorem solution {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (c s : A) (I : Ideal A) (hI : I ≠ ⊤)
    (h : ∀ e : ℕ, s ∈ Ideal.span {c} ⊔ I ^ (e + 1)) :
    s ∈ Ideal.span {c} := by
  let J : Ideal A := Ideal.span {c}
  have hs : Ideal.Quotient.mk J s ∈
      (⨅ n : ℕ, I ^ n • ⊤ : Submodule A (A ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro n
    cases n with
    | zero => simp
    | succ n =>
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h n)
      have hbq : Ideal.Quotient.mk J b ∈
          I ^ (n + 1) • (⊤ : Submodule A (A ⧸ J)) := by
        simpa [Algebra.smul_def] using
          (Submodule.smul_mem_smul hb
            (show (1 : A ⧸ J) ∈ (⊤ : Submodule A (A ⧸ J)) from trivial))
      rw [← hab, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr ha, zero_add]
      exact hbq
  have hzero : Ideal.Quotient.mk J s = 0 := by
    simpa only [Ideal.iInf_pow_smul_eq_bot_of_isLocalRing I hI,
      Submodule.mem_bot] using hs
  exact Ideal.Quotient.eq_zero_iff_mem.mp hzero

#print axioms solution

example {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (c s : A) (I : Ideal A) (hI : I ≠ ⊤)
    (h : ∀ e : ℕ, s ∈ Ideal.span {c} ⊔ I ^ (e + 1)) :
    s ∈ Ideal.span {c} := solution c s I hI h
