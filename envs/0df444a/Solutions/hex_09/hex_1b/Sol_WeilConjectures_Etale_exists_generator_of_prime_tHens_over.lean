-- Prove2me | solution 1 for WeilConjectures.Etale.exists_generator_of_prime_tHens_over
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:15.402478+00:00
-- url     : https://prove2.me/submissions/c05a7a17-e731-4b54-a3b7-c976af08d52f

import Mathlib
import Theorems.hex_9e.hex_d6.Thm_WeilConjectures_Etale_eq_of_le_of_comap_eq_of_range_etale
import Theorems.hex_73.hex_44.Thm_WeilConjectures_Etale_exists_generator_of_prime_over_ne_map_C
import Theorems.hex_31.hex_b5.Thm_WeilConjectures_Etale_exists_notMem_mul_mem_map_of_range_etale
import Theorems.hex_d2.hex_91.Thm_WeilConjectures_Etale_tHens_mem_range_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_generator_of_prime_tHens_over`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option linter.style.haveILetI false

noncomputable section

open Polynomial
open WeilConjectures.PoincareDuality.AcycLocal

namespace WeilConjectures.Etale

/-- Primes of $A\{t\}$ over $\mathfrak p$ other than $\mathfrak pA\{t\}$ -/
theorem _root_.solution (A : Type) [CommRing A] (I : Ideal A)
    (p : Ideal A) [p.IsPrime] (hP : (p.map (tBase A I)).IsPrime)
    (Q : Ideal (THens A I)) [Q.IsPrime] (hQ : Q.comap (tBase A I) = p)
    (hne : Q ≠ p.map (tBase A I)) :
    ∃ g ∈ Q, (∀ y ∈ Q, ∃ u, u ∉ Q ∧ u * y ∈ p.map (tBase A I) ⊔ Ideal.span {g}) ∧
      ∀ (Q' : Ideal (THens A I)) [Q'.IsPrime], Q ≤ Q' → Q'.comap (tBase A I) = p → Q' = Q := by
  let φ : A[X] →+* THens A I := algebraMap A[X] (THens A I)
  have htB : tBase A I = φ.comp C := rfl
  let q : Ideal A[X] := Q.comap φ
  haveI : q.IsPrime := Ideal.comap_isPrime _ _
  have hqp : q.comap C = p := by
    rw [← hQ, htB, ← Ideal.comap_comap]
  have hS := tHens_mem_range_etale A I
  have hPQ : p.map (tBase A I) ≤ Q := Ideal.map_le_iff_le_comap.mpr hQ.ge
  have hmapP : (p.map C).map φ = p.map (tBase A I) := by
    rw [Ideal.map_map, htB]
  have hne' : q ≠ p.map C := by
    intro h
    apply hne
    refine le_antisymm (fun y hy ↦ ?_) hPQ
    obtain ⟨u, hu, huy⟩ := exists_notMem_mul_mem_map_of_range_etale hS Q hy
    have h1 : u * y ∈ p.map (tBase A I) := by
      have : (Q.comap (algebraMap A[X] (THens A I))).map (algebraMap A[X] (THens A I)) =
          p.map (tBase A I) := by
        change q.map φ = _
        rw [h, hmapP]
      rwa [this] at huy
    exact (hP.mem_or_mem h1).resolve_left fun h ↦ hu (hPQ h)
  obtain ⟨g₀, hg₀, hgen, hmax⟩ := exists_generator_of_prime_over_ne_map_C p q hqp hne'
  have hgQ : φ g₀ ∈ Q := hg₀
  have hstep : ∀ z ∈ q.map φ, ∃ s : A, s ∉ p ∧
      tBase A I s * z ∈ p.map (tBase A I) ⊔ Ideal.span {φ g₀} := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨f, hf, rfl⟩ := hz
      obtain ⟨s, hs, hsf⟩ := hgen f hf
      refine ⟨s, hs, ?_⟩
      have := Ideal.mem_map_of_mem φ hsf
      rw [Ideal.map_sup, hmapP, Ideal.map_span, Set.image_singleton, map_mul] at this
      exact this
    | zero => exact ⟨1, fun h ↦ (Ideal.IsPrime.ne_top inferInstance)
        ((Ideal.eq_top_iff_one p).mpr h), by simp⟩
    | add z₁ z₂ _ _ h₁ h₂ =>
      obtain ⟨s₁, hs₁, h₁⟩ := h₁
      obtain ⟨s₂, hs₂, h₂⟩ := h₂
      refine ⟨s₁ * s₂, fun h ↦ (Ideal.IsPrime.mem_or_mem inferInstance h).elim hs₁ hs₂, ?_⟩
      have e : tBase A I (s₁ * s₂) * (z₁ + z₂) =
          tBase A I s₂ * (tBase A I s₁ * z₁) + tBase A I s₁ * (tBase A I s₂ * z₂) := by
        rw [map_mul]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h₁) (Ideal.mul_mem_left _ _ h₂)
    | smul a z _ h =>
      obtain ⟨s, hs, h⟩ := h
      refine ⟨s, hs, ?_⟩
      have e : tBase A I s * (a • z) = a * (tBase A I s * z) := by
        rw [smul_eq_mul]; ring
      rw [e]
      exact Ideal.mul_mem_left _ _ h
  refine ⟨φ g₀, hgQ, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨u₀, hu₀, hu₀y⟩ := exists_notMem_mul_mem_map_of_range_etale hS Q hy
    obtain ⟨s, hs, hsz⟩ := hstep _ hu₀y
    refine ⟨tBase A I s * u₀, fun h ↦ ?_, ?_⟩
    · rcases Ideal.IsPrime.mem_or_mem inferInstance h with h | h
      · exact hs (hQ ▸ h)
      · exact hu₀ h
    · rw [mul_assoc]
      exact hsz
  · intro Q' _ hle hQ'
    have hq' : (Q'.comap φ).comap C = p := by
      rw [← hQ', htB, ← Ideal.comap_comap]
    have hqq : Q'.comap φ = q :=
      hmax (Q'.comap φ) (Ideal.comap_mono hle) hq'
    exact (eq_of_le_of_comap_eq_of_range_etale hS Q Q' hle hqq.symm).symm

end WeilConjectures.Etale
end

end
