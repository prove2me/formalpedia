-- Prove2me | Definitions.hex_70.hex_aa.Def_WeilConjectures_Etale_StandardEtaleLift
-- name    : WeilConjectures_Etale_StandardEtaleLift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T05:36:51.307806+00:00
-- url     : https://prove2.me/theorems/70aa2178-e620-46a5-a52a-6766f404c29e
-- title:
--   Lifting standard étale algebras along a surjection
-- statement:
--   Let $\pi\colon A\to B$ be a surjective ring homomorphism.
--
--   - **Pairs.** Assume $B\ne0$. Let $P=(f,g)$ be a standard étale pair over $B$: $f\in B[X]$ is monic and $f'$ is invertible in $B[X]_g/(f)$. Then there is a standard étale pair $\tilde P=(\tilde f,\tilde g)$ over $A$ with $\tilde f$ mapping to $f$ and $\tilde g$ mapping to a positive power of $g$; consequently $B\otimes_A A[X]_{\tilde g}/(\tilde f)\cong B[X]_g/(f)$ as $B$-algebras.
--   - **Étale algebras, locally.** Let $S$ be an étale $B$-algebra and $\mathfrak q$ a prime of $S$. Then there are a standard étale pair $P'$ over $A$ and $s\in S\setminus\mathfrak q$ with $B\otimes_A A[X]_{g'}/(f')\cong S_s$ as $B$-algebras.
--
--   The bundle contains the auxiliary equivalences (replacing $g$ by a power, base change of the algebra of a pair) and both theorems.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.10 (tag 04D1), p. 385, in the standard étale case of Section 144. Standard étale pairs: Mathlib, `StandardEtalePair`. A version for standard étale algebras over rings in universe 0 is the theorem `Algebra.IsStandardEtale.exists_isStandardEtale_tensorProduct_algEquiv_of_surjective` of this platform; the statements here are universe-polymorphic and are stated for pairs and locally at a prime. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting standard étale algebras along a surjection -/

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale

variable {R : Type*} [CommRing R]

/-- Replacing `g` by a positive power of `g` in a standard étale pair does not change the associated algebra. -/
def StandardEtalePair.ringEquivPow (P Q : StandardEtalePair R) (hf : Q.f = P.f) (n : ℕ)
    (hg : Q.g = P.g ^ (n + 1)) : Q.Ring ≃ₐ[R] P.Ring :=
  have hQ : Q.HasMap P.X := by
    obtain ⟨h₁, h₂⟩ : P.HasMap P.X := P.hasMap_X
    refine ⟨?_, ?_⟩
    · rw [hf]; exact h₁
    · rw [hg, map_pow]; exact h₂.pow _
  have hP : P.HasMap Q.X := by
    obtain ⟨h₁, h₂⟩ : Q.HasMap Q.X := Q.hasMap_X
    refine ⟨?_, ?_⟩
    · rw [← hf]; exact h₁
    · rw [hg, map_pow] at h₂; exact (isUnit_pow_succ_iff).1 h₂
  AlgEquiv.ofAlgHom (Q.lift P.X hQ) (P.lift Q.X hP)
    (P.hom_ext (by rw [AlgHom.comp_apply, P.lift_X, Q.lift_X]; rfl))
    (Q.hom_ext (by rw [AlgHom.comp_apply, Q.lift_X, P.lift_X]; rfl))

variable {A B : Type*} [CommRing A] [CommRing B] (π : A →+* B) (hπ : Function.Surjective π)

include hπ in

theorem exists_liftPair [Nontrivial B] (P : StandardEtalePair B) :
    ∃ P' : StandardEtalePair A, P'.f.map π = P.f ∧ ∃ n : ℕ, P'.g.map π = P.g ^ (n + 1) := by
  have hl : ∀ q : B[X], q ∈ Polynomial.lifts π := fun q ↦
    (Polynomial.lifts_iff_coeff_lifts q).2 fun n ↦ hπ _
  obtain ⟨f', hf'map, -, hf'monic⟩ := Polynomial.lifts_and_degree_eq_and_monic (hl P.f) P.monic_f
  obtain ⟨p₁, p₂, n, e⟩ := P.cond
  obtain ⟨g', hg'⟩ := hl P.g
  obtain ⟨q₁, hq₁⟩ := hl p₁
  obtain ⟨q₂, hq₂⟩ := hl p₂
  refine ⟨⟨f', hf'monic, g' * (derivative f' * q₁ + f' * q₂),
    ⟨g' * q₁, g' * q₂, 1, by ring⟩⟩, hf'map, n, ?_⟩
  have hg'' : g'.map π = P.g := hg'
  have hq₁' : q₁.map π = p₁ := hq₁
  have hq₂' : q₂.map π = p₂ := hq₂
  simp only [Polynomial.map_mul, Polynomial.map_add, ← Polynomial.derivative_map, hf'map, hg'',
    hq₁', hq₂']
  rw [e, pow_succ, mul_comm]

section BaseChange

variable [Algebra A B]

/-- The standard étale presentation of the algebra attached to a standard étale pair. -/
def StandardEtalePair.presentation (P : StandardEtalePair A) : StandardEtalePresentation A P.Ring :=
  ⟨P, P.X, P.hasMap_X, by simpa [StandardEtalePair.lift_X_left] using Function.bijective_id⟩

/-- The algebra of a standard étale pair over `A`, base changed to `B`, is the algebra of the pair over `B` when the polynomials correspond, `g` up to a positive power. -/
def StandardEtalePair.baseChangeEquiv (P' : StandardEtalePair A) (P : StandardEtalePair B)
    (hf : P'.f.map (algebraMap A B) = P.f) (n : ℕ)
    (hg : P'.g.map (algebraMap A B) = P.g ^ (n + 1)) : B ⊗[A] P'.Ring ≃ₐ[B] P.Ring :=
  ((StandardEtalePair.presentation P').baseChange (T := B)).equivRing.trans
    (StandardEtalePair.ringEquivPow P (P'.map (algebraMap A B)) hf n hg)

theorem exists_liftEtale (R B S : Type*) [CommRing R] [CommRing B] [CommRing S] [Algebra R B]
    (hπ : Function.Surjective (algebraMap R B)) [Algebra B S] [Algebra.Etale B S]
    (Q : Ideal S) [Q.IsPrime] :
    ∃ (P' : StandardEtalePair R) (s : S), s ∉ Q ∧
      Nonempty (B ⊗[R] P'.Ring ≃ₐ[B] Localization.Away s) := by
  have : Algebra.IsEtaleAt B Q := by
    have h := (Algebra.etaleLocus_eq_univ_iff (R := B) (A := S)).2 inferInstance
    have hm : (⟨Q, inferInstance⟩ : PrimeSpectrum S) ∈ Algebra.etaleLocus B S := by
      rw [h]; exact Set.mem_univ _
    exact hm
  obtain ⟨s, hs, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := B) Q
  have : Nontrivial S := ⟨⟨0, 1, fun h ↦ Q.ne_top_iff_one.1 ‹Q.IsPrime›.ne_top (h ▸ Q.zero_mem)⟩⟩
  have : Nontrivial B := (algebraMap B S).domain_nontrivial
  let P₀ := hstd.nonempty_standardEtalePresentation.some
  obtain ⟨P', hf, n, hg⟩ := exists_liftPair (algebraMap R B) hπ P₀.P
  exact ⟨P', s, hs, ⟨(StandardEtalePair.baseChangeEquiv P' P₀.P hf n hg).trans
    P₀.equivRing.symm⟩⟩

end BaseChange

end WeilConjectures.Etale


