-- Prove2me | Definitions.hex_e7.hex_f0.Def_WeilConjectures_ArtinApprox_ReductionCauchy
-- name    : WeilConjectures_ArtinApprox_ReductionCauchy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:28.049628+00:00
-- url     : https://prove2.me/theorems/e7f03bc7-7537-598e-b26b-09b4cf97e8d2
-- title:
--   Approximation of Cauchy approximate solutions
-- statement:
--   `APIdeal A I` (approximation along $I$) says: every solution in the $I$-adic completion $\hat A$ of a finite system of polynomial equations over $A$ is, for every $c$, congruent modulo $I^c\hat A$ to a solution in $A$; `AP A` is `APIdeal A 𝔪_A` for $A$ local. `APCauchy I` says: if $z_k\in A^N$ satisfy $z_{k+1}-z_k\in I^k$ and $f(z_k)\in I^k$ for a finite system $f$, then for every $c$ there is a solution $y$ with $y\equiv z_c$ modulo $I^c$. The file introduces `cauchyOf` (the adic Cauchy sequence of such $z_k$) and `seqOfIncr` (a sequence from its increments), and proves: `APIdeal A I` implies `APCauchy I`, the converse for $I$ finitely generated, invariance under ring isomorphisms, an Artin–Rees statement for coefficients, `AP A` $\Leftrightarrow$ `APCauchy 𝔪_A` for $A$ noetherian local, and the maximal ideal of a local quotient.
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 51.2 (tag 00IN), Artin–Rees, p. 121. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation of Cauchy approximate solutions -/

noncomputable section

open MvPolynomial IsLocalRing

namespace WeilConjectures.ArtinApprox

universe u v w

section Def

variable {A : Type u} [CommRing A]

/-- Approximation of Cauchy approximate solutions along `I`. -/
def APCauchy (I : Ideal A) : Prop :=
  ∀ (N r : ℕ) (f : Fin r → MvPolynomial (Fin N) A) (z : ℕ → Fin N → A),
    (∀ k j, z (k + 1) j - z k j ∈ I ^ k) → (∀ k i, aeval (z k) (f i) ∈ I ^ k) →
    ∀ c : ℕ, ∃ y : Fin N → A, (∀ i, aeval y (f i) = 0) ∧ ∀ j, y j - z c j ∈ I ^ c

theorem sub_mem_pow_of_le {I : Ideal A} {z : ℕ → A} (hz : ∀ k, z (k + 1) - z k ∈ I ^ k)
    {m n : ℕ} (h : m ≤ n) : z n - z m ∈ I ^ m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    rw [show z (n + 1) - z m = (z (n + 1) - z n) + (z n - z m) by ring]
    exact add_mem (Ideal.pow_le_pow_right hmn (hz n)) ih

theorem map_aeval_eq {B : Type v} [CommRing B] (φ : A →+* B) {σ : Type w} (x : σ → A)
    (p : MvPolynomial σ A) : φ (aeval x p) = aeval (φ ∘ x) (MvPolynomial.map φ p) := by
  rw [aeval_def, aeval_def, eval₂_map, MvPolynomial.eval₂_comp_left]
  congr 1

end Def

section General

variable {A : Type u} [CommRing A] {I : Ideal A}

theorem APCauchy.exists (h : APCauchy I) {σ : Type v} [Fintype σ] {ρ : Type w} [Fintype ρ]
    (f : ρ → MvPolynomial σ A) (z : ℕ → σ → A) (hz : ∀ k j, z (k + 1) j - z k j ∈ I ^ k)
    (hf : ∀ k i, aeval (z k) (f i) ∈ I ^ k) (c : ℕ) :
    ∃ y : σ → A, (∀ i, aeval y (f i) = 0) ∧ ∀ j, y j - z c j ∈ I ^ c := by
  let e := Fintype.equivFin σ
  let e' := Fintype.equivFin ρ
  let f' : Fin (Fintype.card ρ) → MvPolynomial (Fin (Fintype.card σ)) A :=
    fun i ↦ rename e (f (e'.symm i))
  let z' : ℕ → Fin (Fintype.card σ) → A := fun k ↦ z k ∘ e.symm
  have hz'f : ∀ (x : Fin (Fintype.card σ) → A) (i : ρ),
      aeval x (rename e (f i)) = aeval (x ∘ e) (f i) := fun x i ↦ by
    rw [aeval_rename]
  have hze : ∀ k, z' k ∘ e = z k := fun k ↦ by
    funext j; simp [z']
  obtain ⟨y', hy', hc⟩ := h _ _ f' z' (fun k j ↦ hz k _) (fun k i ↦ by
      simp only [f']; rw [hz'f, hze]; exact hf k _) c
  refine ⟨y' ∘ e, fun i ↦ ?_, fun j ↦ ?_⟩
  · have := hy' (e' i)
    simp only [f', Equiv.symm_apply_apply] at this
    rwa [hz'f] at this
  · have := hc (e j)
    simpa [z'] using this

end General

section Completion

variable {A : Type u} [CommRing A] {I : Ideal A}

lemma pow_smul_top_eq_pow (k : ℕ) : (I ^ k • ⊤ : Submodule A A) = I ^ k := by
  rw [smul_eq_mul, Ideal.mul_top]

/-- The adic Cauchy sequence defined by a sequence with increments in `I^k`. -/
def cauchyOf (z : ℕ → A) (hz : ∀ k, z (k + 1) - z k ∈ I ^ k) :
    AdicCompletion.AdicCauchySequence I A :=
  AdicCompletion.AdicCauchySequence.mk I A z fun k ↦ by
    rw [SModEq.sub_mem, pow_smul_top_eq_pow, ← neg_sub]
    exact neg_mem (hz k)

lemma evalₐ_cauchyOf (z : ℕ → A) (hz : ∀ k, z (k + 1) - z k ∈ I ^ k) (k : ℕ) :
    AdicCompletion.evalₐ I k (AdicCompletion.mk I A (cauchyOf z hz)) =
      Ideal.Quotient.mk (I ^ k) (z k) :=
  AdicCompletion.evalₐ_mk I k _

lemma evalₐ_aeval {σ : Type v} (k : ℕ) (x : σ → AdicCompletion I A) (p : MvPolynomial σ A) :
    AdicCompletion.evalₐ I k (aeval x p) = aeval (fun j ↦ AdicCompletion.evalₐ I k (x j)) p := by
  exact MvPolynomial.comp_aeval_apply (f := x) (AdicCompletion.evalₐ I k) p

lemma mk_aeval {σ : Type v} (k : ℕ) (x : σ → A) (p : MvPolynomial σ A) :
    Ideal.Quotient.mk (I ^ k) (aeval x p) = aeval (fun j ↦ Ideal.Quotient.mk (I ^ k) (x j)) p := by
  have := MvPolynomial.comp_aeval_apply (f := x) (Ideal.Quotient.mkₐ A (I ^ k)) p
  simpa using this

lemma evalₐ_eq_zero_of_mem_map {c : ℕ} {x : AdicCompletion I A}
    (hx : x ∈ (I ^ c).map (algebraMap A (AdicCompletion I A))) :
    AdicCompletion.evalₐ I c x = 0 := by
  have hle : (I ^ c).map (algebraMap A (AdicCompletion I A)) ≤
      RingHom.ker (AdicCompletion.evalₐ I c).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change AdicCompletion.evalₐ I c (AdicCompletion.of I A a) = 0
    rw [AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  exact hle hx

lemma mem_map_of_evalₐ_eq_zero (hI : I.FG) {c : ℕ} {x : AdicCompletion I A}
    (hx : AdicCompletion.evalₐ I c x = 0) :
    x ∈ (I ^ c).map (algebraMap A (AdicCompletion I A)) := by
  rw [← Submodule.restrictScalars_mem A, ← Ideal.smul_top_eq_map,
    AdicCompletion.pow_smul_top_eq_ker_eval hI, LinearMap.mem_ker]
  have hle : I ^ c ≤ (I ^ c • ⊤ : Ideal A) := by rw [pow_smul_top_eq_pow]
  rw [← AdicCompletion.factor_evalₐ_eq_eval I x hle, hx, map_zero]

theorem APIdeal.apCauchy (h : APIdeal A I) : APCauchy I := by
  intro N r f z hz hf c
  let ŷ : Fin N → AdicCompletion I A := fun j ↦
    AdicCompletion.mk I A (cauchyOf (fun k ↦ z k j) (fun k ↦ hz k j))
  have hŷ : ∀ k j, AdicCompletion.evalₐ I k (ŷ j) = Ideal.Quotient.mk (I ^ k) (z k j) :=
    fun k j ↦ evalₐ_cauchyOf _ _ k
  have hsol : ∀ i, aeval ŷ (f i) = 0 := fun i ↦ by
    refine AdicCompletion.ext_evalₐ fun k ↦ ?_
    rw [evalₐ_aeval, map_zero]
    simp_rw [hŷ]
    rw [← mk_aeval, Ideal.Quotient.eq_zero_iff_mem]
    exact hf k i
  obtain ⟨y, hy, hyc⟩ := h N r f ŷ hsol c
  refine ⟨y, hy, fun j ↦ ?_⟩
  have := evalₐ_eq_zero_of_mem_map (hyc j)
  rw [map_sub, hŷ, sub_eq_zero] at this
  change AdicCompletion.evalₐ I c (AdicCompletion.of I A (y j)) = _ at this
  rw [AdicCompletion.evalₐ_of] at this
  exact Ideal.Quotient.eq.mp this

theorem APCauchy.apIdeal (hI : I.FG) (h : APCauchy I) : APIdeal A I := by
  intro N r f ŷ hŷ c
  choose s hs using fun j ↦ AdicCompletion.mk_surjective I A (ŷ j)
  let z : ℕ → Fin N → A := fun k j ↦ (s j).val k
  have hz : ∀ k j, z (k + 1) j - z k j ∈ I ^ k := fun k j ↦ by
    have := (AdicCompletion.isAdicCauchy_iff I A _).mp (s j).2 k
    rw [SModEq.sub_mem, pow_smul_top_eq_pow, ← neg_sub] at this
    simpa [z] using neg_mem this
  have hev : ∀ k j, AdicCompletion.evalₐ I k (ŷ j) = Ideal.Quotient.mk (I ^ k) (z k j) :=
    fun k j ↦ by rw [← hs j]; exact AdicCompletion.evalₐ_mk I k _
  have hf : ∀ k i, aeval (z k) (f i) ∈ I ^ k := fun k i ↦ by
    have := congrArg (AdicCompletion.evalₐ I k) (hŷ i)
    rw [evalₐ_aeval, map_zero] at this
    simp_rw [hev] at this
    rw [← mk_aeval, Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  obtain ⟨y, hy, hyc⟩ := h N r f z hz hf c
  refine ⟨y, hy, fun j ↦ mem_map_of_evalₐ_eq_zero hI ?_⟩
  rw [map_sub, hev, sub_eq_zero]
  change AdicCompletion.evalₐ I c (AdicCompletion.of I A (y j)) = _
  rw [AdicCompletion.evalₐ_of]
  exact Ideal.Quotient.eq.mpr (hyc j)

end Completion

section Equiv

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B]

theorem APCauchy.of_ringEquiv (e : A ≃+* B) {I : Ideal A} {J : Ideal B}
    (hIJ : I.map (e : A →+* B) = J) (h : APCauchy I) : APCauchy J := by
  have hmem : ∀ (k : ℕ) (x : B), x ∈ J ^ k ↔ e.symm x ∈ I ^ k := fun k x ↦ by
    rw [← hIJ, ← Ideal.map_pow, Ideal.map_comap_of_equiv, Ideal.mem_comap]
  intro N r f z hz hf c
  let f' : Fin r → MvPolynomial (Fin N) A := fun i ↦ MvPolynomial.map (e.symm : B →+* A) (f i)
  let z' : ℕ → Fin N → A := fun k j ↦ e.symm (z k j)
  have hev : ∀ (x : Fin N → B) (i : Fin r),
      aeval (fun j ↦ e.symm (x j)) (f' i) = e.symm (aeval x (f i)) := fun x i ↦
    (map_aeval_eq (e.symm : B →+* A) x (f i)).symm
  obtain ⟨y', hy', hc⟩ := h N r f' z'
    (fun k j ↦ by rw [← map_sub]; exact (hmem k _).mp (hz k j))
    (fun k i ↦ by rw [hev]; exact (hmem k _).mp (hf k i)) c
  refine ⟨fun j ↦ e (y' j), fun i ↦ ?_, fun j ↦ ?_⟩
  · have := hev (fun j ↦ e (y' j)) i
    simp only [RingEquiv.symm_apply_apply] at this
    rw [hy' i] at this
    exact e.symm.injective (this.symm.trans (map_zero _).symm)
  · rw [hmem, map_sub, RingEquiv.symm_apply_apply]
    exact hc j

end Equiv

section Quotient

variable {A : Type u} [CommRing A]

/-- The sequence with initial term `s₀` and increments `d k`. -/
def seqOfIncr {X : Type*} [Add X] (s₀ : X) (d : ℕ → X) : ℕ → X
  | 0 => s₀
  | k + 1 => seqOfIncr s₀ d k + d k

@[simp] lemma seqOfIncr_zero {X : Type*} [Add X] (s₀ : X) (d : ℕ → X) : seqOfIncr s₀ d 0 = s₀ := rfl

@[simp] lemma seqOfIncr_succ {X : Type*} [Add X] (s₀ : X) (d : ℕ → X) (k : ℕ) :
    seqOfIncr s₀ d (k + 1) = seqOfIncr s₀ d k + d k := rfl

theorem exists_artinRees_coeffs [IsNoetherianRing A] (I : Ideal A) {s : ℕ} (a : Fin s → A) :
    ∃ k₀ : ℕ, ∀ n ≥ k₀, ∀ x ∈ I ^ n, x ∈ Ideal.span (Set.range a) →
      ∃ δ : Fin s → A, (∀ l, δ l ∈ I ^ (n - k₀)) ∧ ∑ l, δ l * a l = x := by
  obtain ⟨k₀, hk₀⟩ := Ideal.exists_pow_inf_eq_pow_smul I
    (Ideal.span (Set.range a) : Submodule A A)
  refine ⟨k₀, fun n hn x hxI hxJ ↦ ?_⟩
  have hx : x ∈ I ^ (n - k₀) • Submodule.span A (Set.range a) := by
    have h1 : x ∈ (I ^ n • ⊤ : Submodule A A) ⊓ Ideal.span (Set.range a) :=
      ⟨by rw [pow_smul_top_eq_pow]; exact hxI, hxJ⟩
    rw [hk₀ n hn] at h1
    exact Submodule.smul_mono le_rfl inf_le_right h1
  obtain ⟨δ, hδ, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ a x).mp hx
  refine ⟨fun l ↦ δ l, hδ, ?_⟩
  rw [← hsum, Finsupp.sum_fintype _ _ (fun i ↦ zero_smul A (a i))]
  simp [smul_eq_mul]

end Quotient

section Local

variable {A : Type u} [CommRing A] [IsLocalRing A]

theorem AP.apCauchy (h : AP A) : APCauchy (maximalIdeal A) :=
  APIdeal.apCauchy h

theorem AP.of_apCauchy [IsNoetherianRing A] (h : APCauchy (maximalIdeal A)) : AP A :=
  APCauchy.apIdeal (maximalIdeal A).fg_of_isNoetherianRing h

theorem map_maximalIdeal_of_ringEquiv {B : Type v} [CommRing B] [IsLocalRing B] (e : A ≃+* B) :
    (maximalIdeal A).map (e : A →+* B) = maximalIdeal B :=
  eq_maximalIdeal (Ideal.map_isMaximal_of_equiv e)

theorem AP.of_ringEquiv [IsNoetherianRing A] {B : Type v} [CommRing B] [IsLocalRing B]
    (e : A ≃+* B) (h : AP A) : AP B := by
  have : IsNoetherianRing B := isNoetherianRing_of_ringEquiv A e
  exact AP.of_apCauchy ((h.apCauchy).of_ringEquiv e (map_maximalIdeal_of_ringEquiv e))

theorem maximalIdeal_quotient (J : Ideal A) [IsLocalRing (A ⧸ J)] :
    maximalIdeal (A ⧸ J) = (maximalIdeal A).map (Ideal.Quotient.mk J) := by
  have hJ : J ≤ maximalIdeal A := le_maximalIdeal fun h ↦ by
    have : (1 : A ⧸ J) = 0 := by
      rw [← map_one (Ideal.Quotient.mk J), Ideal.Quotient.eq_zero_iff_mem, h]; trivial
    exact one_ne_zero this
  refine (eq_maximalIdeal ?_).symm
  exact Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
    (by rwa [Ideal.mk_ker])

end Local

end WeilConjectures.ArtinApprox


