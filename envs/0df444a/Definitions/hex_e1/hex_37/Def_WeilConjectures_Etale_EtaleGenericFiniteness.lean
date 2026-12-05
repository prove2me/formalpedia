-- Prove2me | Definitions.hex_e1.hex_37.Def_WeilConjectures_Etale_EtaleGenericFiniteness
-- name    : WeilConjectures_Etale_EtaleGenericFiniteness
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T08:51:12.759258+00:00
-- url     : https://prove2.me/theorems/e1378f6e-c300-479e-850b-968d39e3ebcb
-- title:
--   Étale algebras are finite near a minimal prime
-- statement:
--   Let $R$ be a commutative ring and $B$ an $R$-algebra.
--
--   - If $B$ is of finite type and some $s\in R$ has the property that every $b\in B$ becomes integral over $R$ after multiplication by a power of $s$, then $B_s$ is a finite $R_s$-module, and $B\to R_s\otimes_RB$ is a finite ring map. The property is preserved when $s$ is replaced by a multiple.
--   - If $b\in B$ is integral over the localization $R_{\mathfrak p}$ (as an element of $R_{\mathfrak p}\otimes_RB$), then $u\,b$ is integral over $R$ for some $u\notin\mathfrak p$; if $B$ is of finite type and this holds for all $b$, a single $s\notin\mathfrak p$ works for all $b$ up to powers.
--   - **Generic finiteness.** If $R$ is noetherian, $B$ is étale over $R$ and $\mathfrak p$ is a minimal prime of $R$, then every element of $R_{\mathfrak p}\otimes_RB$ coming from $B$ is integral over $R_{\mathfrak p}$, and there is $s\notin\mathfrak p$ such that every $b\in B$ becomes integral over $R$ after multiplication by a power of $s$.
--
--   Together these give: $B_s$ is finite over $R_s$ for some $s\notin\mathfrak p$.
-- source:
--   Elementary commutative algebra; no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale algebras are finite near a minimal prime -/

noncomputable section

open TensorProduct

namespace WeilConjectures.Etale

universe u

variable {R : Type u} [CommRing R] {B : Type u} [CommRing B] [Algebra R B]

theorem isIntegral_pow_smul_mul {s : R} (c : R)
    (h : ∀ b : B, ∃ n : ℕ, IsIntegral R (s ^ n • b)) :
    ∀ b : B, ∃ n : ℕ, IsIntegral R ((c * s) ^ n • b) := by
  intro b
  obtain ⟨n, hn⟩ := h b
  refine ⟨n, ?_⟩
  rw [mul_pow, mul_smul]
  exact hn.smul _

theorem module_finite_away_tensor [Algebra.FiniteType R B] (s : R)
    (h : ∀ b : B, ∃ n : ℕ, IsIntegral R (s ^ n • b)) :
    Module.Finite (Localization.Away s) (Localization.Away s ⊗[R] B) := by
  let T := Localization.Away s
  have hint : Algebra.IsIntegral T (T ⊗[R] B) := by
    constructor
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a b =>
      obtain ⟨n, hn⟩ := h b
      have h1 : IsIntegral T ((1 : T) ⊗ₜ[R] (s ^ n • b)) := by
        have := hn.map (Algebra.TensorProduct.includeRight (R := R) (A := T) (B := B))
        exact this.tower_top
      have hu : IsUnit (algebraMap R T (s ^ n)) := by
        rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit s).pow n
      obtain ⟨v, hv⟩ := hu.exists_left_inv
      have e : a ⊗ₜ[R] b = (a * v) • ((1 : T) ⊗ₜ[R] (s ^ n • b)) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← TensorProduct.smul_tmul,
          Algebra.smul_def, mul_comm, mul_assoc, hv, mul_one]
      rw [e]
      exact h1.smul _
    | add x y hx hy => exact hx.add hy
  have : Algebra.FiniteType T (T ⊗[R] B) := Algebra.FiniteType.baseChange (R := R) (A := B) T
  exact Algebra.IsIntegral.finite

theorem finite_includeRight_away [Algebra.FiniteType R B] (s : R)
    (h : ∀ b : B, ∃ n : ℕ, IsIntegral R (s ^ n • b)) :
    (Algebra.TensorProduct.includeRight (R := R) (A := B)
      (B := Localization.Away s)).toRingHom.Finite := by
  let T := Localization.Away s
  have hT := module_finite_away_tensor s h
  have e : (Algebra.TensorProduct.includeRight (R := R) (A := B) (B := T)).toRingHom =
      ((Algebra.TensorProduct.comm R B T).symm : T ⊗[R] B →+* B ⊗[R] T).comp
        (algebraMap T (T ⊗[R] B)) := by
    ext t
    simp
  rw [e]
  refine RingHom.Finite.comp (RingHom.Finite.of_surjective _ ?_) (RingHom.finite_algebraMap.mpr hT)
  exact (Algebra.TensorProduct.comm R B T).symm.surjective

section Spread

attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem exists_notMem_isIntegral_smul (p : Ideal R) [p.IsPrime] (b : B)
    (hb : IsIntegral (Localization.AtPrime p) ((1 : Localization.AtPrime p) ⊗ₜ[R] b)) :
    ∃ u ∉ p, IsIntegral R (u • b) := by
  let L := Localization.AtPrime p
  obtain ⟨⟨m, hm⟩, hm'⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl _ hb
  have e : (⟨m, hm⟩ : p.primeCompl) • ((1 : L) ⊗ₜ[R] b) =
      algebraMap B (L ⊗[R] B) (m • b) := by
    rw [Submonoid.smul_def]
    change m • ((1 : L) ⊗ₜ[R] b) = (1 : L) ⊗ₜ[R] (m • b)
    rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul]
  rw [e] at hm'
  obtain ⟨m', hm'', h⟩ :=
    IsLocalization.exists_isIntegral_smul_of_isIntegral_map (Sₘ := L ⊗[R] B) p.primeCompl hm'
  exact ⟨m' * m, p.primeCompl.mul_mem hm'' hm, by rwa [mul_smul]⟩

end Spread

theorem exists_notMem_forall_isIntegral_pow_smul [Algebra.FiniteType R B] (p : Ideal R)
    [p.IsPrime]
    (h : ∀ b : B, IsIntegral (Localization.AtPrime p) ((1 : Localization.AtPrime p) ⊗ₜ[R] b)) :
    ∃ s ∉ p, ∀ b : B, ∃ n : ℕ, IsIntegral R (s ^ n • b) := by
  classical
  obtain ⟨G, hG⟩ := Algebra.FiniteType.out (R := R) (A := B)
  choose u hu hint using fun b ↦ exists_notMem_isIntegral_smul p b (h b)
  refine ⟨∏ g ∈ G, u g, ?_, ?_⟩
  · intro hmem
    obtain ⟨g, -, hg⟩ := (Ideal.IsPrime.prod_mem_iff (hp := ‹p.IsPrime›)).1 hmem
    exact hu g hg
  · intro b
    have hb : b ∈ Algebra.adjoin R (G : Set B) := hG ▸ Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      refine ⟨1, ?_⟩
      rw [pow_one, ← Finset.mul_prod_erase G u hx, mul_comm, mul_smul]
      exact (hint x).smul _
    | algebraMap r => exact ⟨0, by simpa using isIntegral_algebraMap⟩
    | add x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      rw [smul_add, pow_add]
      have e1 : ((∏ g ∈ G, u g) ^ n * (∏ g ∈ G, u g) ^ m) • x =
          (∏ g ∈ G, u g) ^ m • ((∏ g ∈ G, u g) ^ n • x) := by
        rw [mul_comm, mul_smul]
      rw [e1, mul_smul]
      exact (hn.smul _).add (hm.smul _)
    | mul x y _ _ hx hy =>
      obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      refine ⟨n + m, ?_⟩
      rw [pow_add, ← smul_mul_smul_comm]
      exact hn.mul hm

theorem isIntegral_tmul_of_etale [IsNoetherianRing R] [Algebra.Etale R B] (p : Ideal R)
    [p.IsPrime] (hp : p ∈ minimalPrimes R) (b : B) :
    IsIntegral (Localization.AtPrime p) ((1 : Localization.AtPrime p) ⊗ₜ[R] b) := by
  have : Ring.KrullDimLE 0 (Localization.AtPrime p) := .of_isLocalization p hp _
  have : IsArtinianRing (Localization.AtPrime p) :=
    IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have : Module.Finite (Localization.AtPrime p) (Localization.AtPrime p ⊗[R] B) :=
    Module.Finite.of_quasiFinite
  exact IsIntegral.of_finite _ _

theorem exists_notMem_forall_isIntegral_of_etale [IsNoetherianRing R] [Algebra.Etale R B]
    (p : Ideal R) (hp : p ∈ minimalPrimes R) :
    ∃ s ∉ p, ∀ b : B, ∃ n : ℕ, IsIntegral R (s ^ n • b) :=
  have : p.IsPrime := hp.1.1
  exists_notMem_forall_isIntegral_pow_smul p (isIntegral_tmul_of_etale p hp)

end WeilConjectures.Etale


