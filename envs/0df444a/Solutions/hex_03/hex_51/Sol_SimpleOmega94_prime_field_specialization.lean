-- Prove2me | solution 1 for SimpleOmega94.prime_field_specialization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T09:08:31.631484+00:00
-- url     : https://prove2.me/submissions/f415940f-f463-491f-8e9a-cb43ca3036dc

import Definitions.hex_f6.hex_7f.Def_mme_omega
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.FiniteType
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.PiTensorProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Infinite

set_option autoImplicit false

universe u

open PiTensorProduct BigOperators

namespace SimpleOmega94.PrimeFieldSpec

private def mkMMVec {K : Type*} [Field K] {n : ℕ}
    (u v w : Fin n × Fin n → K) : ∀ s : Fin 3, MME.MMSpace K n n n s
  | ⟨0, _⟩ => u
  | ⟨1, _⟩ => v
  | ⟨2, _⟩ => w

private def unMMVec {K : Type*} [Field K] {n : ℕ}
    (v : ∀ s : Fin 3, MME.MMSpace K n n n s) : Fin 3 → Fin n × Fin n → K
  | ⟨0, _⟩ => v 0
  | ⟨1, _⟩ => v 1
  | ⟨2, _⟩ => v 2

/-- Extract coordinate identity from a pure-tensor decomposition of `MMTensor K n n n`. -/
private lemma coord_of_decomp {K : Type*} [Field K] {n r : ℕ}
    (f : Fin r → ∀ s : Fin 3, MME.MMSpace K n n n s)
    (hf : MME.MMTensor K n n n = ∑ q : Fin r, tprod K (f q))
    (p₁ p₂ p₃ : Fin n × Fin n) :
    ∑ q : Fin r, f q 0 p₁ * f q 1 p₂ * f q 2 p₃ =
      if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
  let proj : ∀ s : Fin 3, MME.MMSpace K n n n s →ₗ[K] K := fun s =>
    match s with
    | ⟨0, _⟩ => LinearMap.proj p₁
    | ⟨1, _⟩ => LinearMap.proj p₂
    | ⟨2, _⟩ => LinearMap.proj p₃
  let φ : PiTensorProduct K (MME.MMSpace K n n n) →ₗ[K] K :=
    (constantBaseRingEquiv (Fin 3) K).toLinearMap ∘ₗ PiTensorProduct.map proj
  have hφ_tprod : ∀ g : ∀ s : Fin 3, MME.MMSpace K n n n s,
      φ (tprod K g) = g 0 p₁ * g 1 p₂ * g 2 p₃ := by
    intro g
    simp [φ, proj, PiTensorProduct.map_tprod, constantBaseRingEquiv_tprod, Fin.prod_univ_three]
  have hL : φ (∑ q : Fin r, tprod K (f q)) =
      ∑ q : Fin r, f q 0 p₁ * f q 1 p₂ * f q 2 p₃ := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun q _ => hφ_tprod (f q)
  have hR : φ (MME.MMTensor K n n n) =
      if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
    rw [MME.MMTensor, map_sum]
    simp_rw [map_sum, hφ_tprod]
    rcases p₁ with ⟨i1, j1⟩
    rcases p₂ with ⟨j2, k2⟩
    rcases p₃ with ⟨k3, i3⟩
    by_cases hcond : i1 = i3 ∧ j1 = j2 ∧ k2 = k3
    · rcases hcond with ⟨h1, h2, h3⟩
      subst h1; subst h2; subst h3
      rw [if_pos ⟨rfl, rfl, rfl⟩]
      rw [Finset.sum_eq_single i1]
      · rw [Finset.sum_eq_single j1]
        · rw [Finset.sum_eq_single k2]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j _ hj
          refine Finset.sum_eq_zero fun k _ => ?_
          simp [Ne.symm hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hcond]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => ?_
      simp only [Pi.single_apply, Prod.mk.injEq]
      by_cases hi : i1 = i <;> by_cases hj : j1 = j <;> by_cases hk : k2 = k <;>
        by_cases hj2 : j2 = j <;> by_cases hk3 : k3 = k <;> by_cases hi3 : i3 = i <;>
        simp [hi, hj, hk, hj2, hk3, hi3]
      exfalso; apply hcond
      exact ⟨hi.trans hi3.symm, hj.trans hj2.symm, hk.trans hk3.symm⟩
  rw [← hL, ← hf, hR]

/-- Build a pure-tensor decomposition of `MMTensor K n n n` from a coordinate identity. -/
private lemma decomp_of_coord {K : Type*} [Field K] {n r : ℕ}
    (u v w : Fin r → Fin n × Fin n → K)
    (hcoord : ∀ p₁ p₂ p₃ : Fin n × Fin n,
      ∑ q : Fin r, u q p₁ * v q p₂ * w q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0) :
    MME.tensorRank (MME.MMTensor K n n n) ≤ r := by
  have hexpand : ∀ (a b c : Fin n × Fin n → K),
      tprod K (mkMMVec a b c) =
      ∑ p₁ : Fin n × Fin n, ∑ p₂ : Fin n × Fin n, ∑ p₃ : Fin n × Fin n,
        (a p₁ * b p₂ * c p₃) •
          tprod K (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) := by
    intro a b c
    have ha : a = ∑ p₁ : Fin n × Fin n, a p₁ • (Pi.single p₁ 1 : Fin n × Fin n → K) := by
      ext p; simp [Pi.single_apply]
    have hb : b = ∑ p₂ : Fin n × Fin n, b p₂ • (Pi.single p₂ 1 : Fin n × Fin n → K) := by
      ext p; simp [Pi.single_apply]
    have hc : c = ∑ p₃ : Fin n × Fin n, c p₃ • (Pi.single p₃ 1 : Fin n × Fin n → K) := by
      ext p; simp [Pi.single_apply]
    let f := mkMMVec a b c
    have s0 : tprod K f = ∑ p₁, a p₁ • tprod K (Function.update f 0 (Pi.single p₁ 1)) := by
      have hf0 : f = Function.update f 0 (∑ p₁, a p₁ • (Pi.single p₁ 1 : Fin n × Fin n → K)) := by
        funext s; fin_cases s
        · simpa [f, mkMMVec] using ha
        · simp [f, mkMMVec]
        · simp [f, mkMMVec]
      conv_lhs => rw [hf0]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun p₁ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s0]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    let f₁ := Function.update f 0 (Pi.single p₁ 1)
    have s1 : tprod K f₁ = ∑ p₂, b p₂ • tprod K (Function.update f₁ 1 (Pi.single p₂ 1)) := by
      have hf1 : f₁ = Function.update f₁ 1 (∑ p₂, b p₂ • (Pi.single p₂ 1 : Fin n × Fin n → K)) := by
        funext s; fin_cases s
        · simp [f₁]
        · simpa [f₁, f, mkMMVec] using hb
        · simp [f₁]
      conv_lhs => rw [hf1]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun p₂ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s1, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    let f₂ := Function.update f₁ 1 (Pi.single p₂ 1)
    have s2 : tprod K f₂ = ∑ p₃, c p₃ • tprod K (Function.update f₂ 2 (Pi.single p₃ 1)) := by
      have hf2 : f₂ = Function.update f₂ 2 (∑ p₃, c p₃ • (Pi.single p₃ 1 : Fin n × Fin n → K)) := by
        funext s; fin_cases s
        · simp [f₂]
        · simp [f₂]
        · simpa [f₂, f₁, f, mkMMVec] using hc
      conv_lhs => rw [hf2]
      rw [MultilinearMap.map_update_sum]
      exact Finset.sum_congr rfl fun p₃ _ => MultilinearMap.map_update_smul _ _ _ _ _
    rw [s2, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [smul_smul, smul_smul]
    congr 1; congr 1
    funext s; fin_cases s <;> simp [f₂, f₁, mkMMVec]
  apply Nat.sInf_le
  refine ⟨fun q => mkMMVec (u q) (v q) (w q), ?_⟩
  have hsum : ∑ q : Fin r, tprod K (mkMMVec (u q) (v q) (w q)) =
      ∑ p₁, ∑ p₂, ∑ p₃, (∑ q : Fin r, u q p₁ * v q p₂ * w q p₃) •
        tprod K (mkMMVec (Pi.single p₁ 1) (Pi.single p₂ 1) (Pi.single p₃ 1)) := by
    rw [Finset.sum_congr rfl fun q _ => hexpand (u q) (v q) (w q)]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₃ _ => ?_
    rw [← Finset.sum_smul]
  rw [hsum]
  simp_rw [hcoord]
  symm
  rw [MME.MMTensor, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single i]
      · simp only [and_self, ↓reduceIte, one_smul]; rfl
      · intro i' _ hi'; simp [Ne.symm hi']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun i' _ => ?_
      simp [Ne.symm hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun p₃ _ => ?_
    simp [Ne.symm hj']
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Taking the `k`-th Kronecker power of a coordinate rank-`r` decomposition of `MM(n,n,n)`
yields a coordinate rank-`r^k` decomposition of `MM(n^k, n^k, n^k)`. -/
private lemma coord_kronPow {K : Type*} [Field K] {n r : ℕ}
    (u v w : Fin r → Fin n × Fin n → K)
    (hcoord : ∀ p₁ p₂ p₃ : Fin n × Fin n,
      ∑ q : Fin r, u q p₁ * v q p₂ * w q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0)
    (k : ℕ) :
    ∃ u' v' w' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K,
      ∀ p₁ p₂ p₃ : Fin (n ^ k) × Fin (n ^ k),
        ∑ q : Fin (r ^ k), u' q p₁ * v' q p₂ * w' q p₃ =
          if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
  let en : (Fin k → Fin n) ≃ Fin (n ^ k) := (Fintype.equivFinOfCardEq (by simp))
  let er : (Fin k → Fin r) ≃ Fin (r ^ k) := (Fintype.equivFinOfCardEq (by simp))
  let u' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K := fun q p =>
    ∏ t : Fin k, u (er.symm q t) (en.symm p.1 t, en.symm p.2 t)
  let v' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K := fun q p =>
    ∏ t : Fin k, v (er.symm q t) (en.symm p.1 t, en.symm p.2 t)
  let w' : Fin (r ^ k) → Fin (n ^ k) × Fin (n ^ k) → K := fun q p =>
    ∏ t : Fin k, w (er.symm q t) (en.symm p.1 t, en.symm p.2 t)
  refine ⟨u', v', w', fun p₁ p₂ p₃ => ?_⟩
  rw [← Equiv.sum_comp er]
  have hterm : ∀ Q : Fin k → Fin r,
      u' (er Q) p₁ * v' (er Q) p₂ * w' (er Q) p₃ =
        ∏ t : Fin k, (u (Q t) (en.symm p₁.1 t, en.symm p₁.2 t) *
          v (Q t) (en.symm p₂.1 t, en.symm p₂.2 t) *
          w (Q t) (en.symm p₃.1 t, en.symm p₃.2 t)) := by
    intro Q
    simp only [u', v', w', Equiv.symm_apply_apply, ← Finset.prod_mul_distrib]
  simp_rw [hterm]
  have hps : (∑ x : Fin k → Fin r,
      ∏ t : Fin k, (u (x t) (en.symm p₁.1 t, en.symm p₁.2 t) *
        v (x t) (en.symm p₂.1 t, en.symm p₂.2 t) *
        w (x t) (en.symm p₃.1 t, en.symm p₃.2 t))) =
      ∏ t : Fin k, ∑ q : Fin r,
        u q (en.symm p₁.1 t, en.symm p₁.2 t) *
        v q (en.symm p₂.1 t, en.symm p₂.2 t) *
        w q (en.symm p₃.1 t, en.symm p₃.2 t) :=
    (Fintype.prod_sum (fun (t : Fin k) (q : Fin r) =>
      u q (en.symm p₁.1 t, en.symm p₁.2 t) *
      v q (en.symm p₂.1 t, en.symm p₂.2 t) *
      w q (en.symm p₃.1 t, en.symm p₃.2 t))).symm
  rw [hps]
  have hprod : (∏ t : Fin k, ∑ q : Fin r,
        u q (en.symm p₁.1 t, en.symm p₁.2 t) *
        v q (en.symm p₂.1 t, en.symm p₂.2 t) *
        w q (en.symm p₃.1 t, en.symm p₃.2 t)) =
      ∏ t : Fin k, (if en.symm p₁.1 t = en.symm p₃.2 t ∧
          en.symm p₁.2 t = en.symm p₂.1 t ∧ en.symm p₂.2 t = en.symm p₃.1 t then (1 : K) else 0) :=
    Finset.prod_congr rfl fun t _ => hcoord _ _ _
  rw [hprod]
  by_cases hcond : p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1
  · rcases hcond with ⟨h1, h2, h3⟩
    rw [if_pos ⟨h1, h2, h3⟩]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [h1, h2, h3]; simp
  · rw [if_neg hcond]
    have hex : ∃ t : Fin k, ¬ (en.symm p₁.1 t = en.symm p₃.2 t ∧
        en.symm p₁.2 t = en.symm p₂.1 t ∧ en.symm p₂.2 t = en.symm p₃.1 t) := by
      by_contra hall
      push Not at hall
      apply hcond
      refine ⟨en.symm.injective (funext fun t => (hall t).1),
              en.symm.injective (funext fun t => (hall t).2.1),
              en.symm.injective (funext fun t => (hall t).2.2)⟩
    obtain ⟨t₀, ht₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (if_neg ht₀)

/-- Restrict scalars from any finite field extension `L / k` (with a `k`-basis of size `d`)
down to `k`, multiplying the tensor rank of `MM(m,m,m)` by at most `d^3`. -/
private lemma rank_descent_finite_ext {k : Type*} {L : Type*} [Field k] [Field L]
    [Algebra k L] [Module.Finite k L] {m R : ℕ}
    (u v w : Fin R → Fin m × Fin m → L)
    (hcoord : ∀ p₁ p₂ p₃ : Fin m × Fin m,
      ∑ q : Fin R, u q p₁ * v q p₂ * w q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0) :
    MME.tensorRank (MME.MMTensor k m m m) ≤ Module.finrank k L ^ 3 * R := by
  set d := Module.finrank k L
  let b : Module.Basis (Fin d) k L := Module.finBasis k L
  -- Choose a `k`-linear functional `π : L →ₗ[k] k` with `π 1 = 1` (since `1 ≠ 0` in `L`).
  have h1_ne : (1 : L) ≠ 0 := one_ne_zero
  have hrepr_ne : b.repr 1 ≠ 0 := fun h => h1_ne (by
    have := b.sum_repr 1; rw [h] at this; simpa using this.symm)
  obtain ⟨α₀, hα₀⟩ := Finsupp.ne_iff.mp hrepr_ne
  rw [Finsupp.coe_zero, Pi.zero_apply] at hα₀
  let π : L →ₗ[k] k := (b.repr 1 α₀)⁻¹ • b.coord α₀
  have hπ1 : π 1 = 1 := by
    simp only [π, LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, inv_mul_cancel₀ hα₀]
  let idxEquiv : (Fin d × Fin d × Fin d) × Fin R ≃ Fin (d ^ 3 * R) :=
    Fintype.equivFinOfCardEq (by simp [pow_three, mul_assoc])
  let uk : Fin (d ^ 3 * R) → Fin m × Fin m → k := fun idx x =>
    let t := idxEquiv.symm idx
    π (b t.1.1 * b t.1.2.1 * b t.1.2.2) * b.repr (u t.2 x) t.1.1
  let vk : Fin (d ^ 3 * R) → Fin m × Fin m → k := fun idx x =>
    let t := idxEquiv.symm idx
    b.repr (v t.2 x) t.1.2.1
  let wk : Fin (d ^ 3 * R) → Fin m × Fin m → k := fun idx x =>
    let t := idxEquiv.symm idx
    b.repr (w t.2 x) t.1.2.2
  refine decomp_of_coord uk vk wk fun p₁ p₂ p₃ => ?_
  rw [← Equiv.sum_comp idxEquiv]
  simp only [uk, vk, wk, Equiv.symm_apply_apply]
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ q : Fin R,
      (∑ t : Fin d × Fin d × Fin d,
        π (b t.1 * b t.2.1 * b t.2.2) * b.repr (u q p₁) t.1 *
          b.repr (v q p₂) t.2.1 * b.repr (w q p₃) t.2.2) =
      π (u q p₁ * v q p₂ * w q p₃) := by
    intro q
    have hu : u q p₁ = ∑ α : Fin d, b.repr (u q p₁) α • b α := (b.sum_repr _).symm
    have hv : v q p₂ = ∑ β : Fin d, b.repr (v q p₂) β • b β := (b.sum_repr _).symm
    have hw : w q p₃ = ∑ γ : Fin d, b.repr (w q p₃) γ • b γ := (b.sum_repr _).symm
    have hprod : u q p₁ * v q p₂ * w q p₃ =
        ∑ α : Fin d, ∑ β : Fin d, ∑ γ : Fin d,
          (b.repr (u q p₁) α * b.repr (v q p₂) β * b.repr (w q p₃) γ) •
            (b α * b β * b γ) := by
      conv_lhs => rw [hu, hv, hw]
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      have h1 : (b.repr (u q p₁) α • b α * ∑ β : Fin d, b.repr (v q p₂) β • b β) =
          ∑ β : Fin d, b.repr (u q p₁) α • b α * (b.repr (v q p₂) β • b β) :=
        Finset.mul_sum ..
      rw [h1, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      congr 1; ring
    rw [hprod, map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  simp_rw [hterm, ← map_sum, hcoord p₁ p₂ p₃]
  split_ifs
  · exact hπ1
  · exact map_zero π

private lemma one_le_tensorRank_MMTensor {K : Type*} [Field K] {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ MME.tensorRank (MME.MMTensor K n n n) := by
  by_contra h
  have h0 : MME.tensorRank (MME.MMTensor K n n n) = 0 := by omega
  have hne : { r | ∃ f : Fin r → ∀ s : Fin 3, MME.MMSpace K n n n s,
      MME.MMTensor K n n n = ∑ j, tprod K (f j) }.Nonempty := by
    let e : Fin (n * n * n) ≃ (Fin n × Fin n) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin n × Fin n) × Fin n → ∀ s : Fin 3, MME.MMSpace K n n n s := fun idx =>
      mkMMVec (Pi.single (idx.1.1, idx.1.2) 1) (Pi.single (idx.1.2, idx.2) 1)
        (Pi.single (idx.2, idx.1.1) 1)
    refine ⟨n * n * n, fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod K (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  have hmem : ∃ f : Fin (MME.tensorRank (MME.MMTensor K n n n)) → ∀ s : Fin 3, MME.MMSpace K n n n s,
      MME.MMTensor K n n n = ∑ j, tprod K (f j) := Nat.sInf_mem hne
  rw [h0] at hmem
  obtain ⟨f, hf⟩ := hmem
  let z0 : Fin n := ⟨0, hn⟩
  have hc := coord_of_decomp f hf (z0, z0) (z0, z0) (z0, z0)
  simp only [Fin.sum_univ_zero, and_self, ↓reduceIte] at hc
  exact zero_ne_one hc

/-- `ℤ` is a Jacobson ring: every nonzero prime ideal is maximal, and the intersection of all
maximal ideals `(p)` is `⊥` since there are infinitely many primes. -/
private lemma isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_sInf_maximal]
  intro I hI
  by_cases hbot : I = ⊥
  · subst hbot
    refine ⟨{ J : Ideal ℤ | J.IsMaximal }, fun J hJ => Or.inl hJ, ?_⟩
    apply le_antisymm
    · exact bot_le
    · intro x hx
      rw [Ideal.mem_bot]
      by_contra hx0
      obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
      have hmax : (Ideal.span {(p : ℤ)}).IsMaximal := by
        rw [Ideal.isMaximal_iff]
        refine ⟨?_, ?_⟩
        · intro h1
          rw [Ideal.mem_span_singleton] at h1
          have hdvd : p ∣ 1 := Int.natCast_dvd_natCast.mp h1
          exact hp_prime.not_dvd_one hdvd
        · intro J a hJ hnot ha
          have hndvd : ¬ p ∣ a.natAbs := fun hdvd =>
            hnot (Ideal.mem_span_singleton.mpr (Int.natCast_dvd.mpr hdvd))
          have hcop : IsCoprime (p : ℤ) a := by
            have hcopN : Nat.Coprime p a.natAbs := hp_prime.coprime_iff_not_dvd.mpr hndvd
            have hgcd : Int.gcd (p : ℤ) a = 1 := by simpa [Int.gcd] using hcopN
            have hab := Int.gcd_eq_gcd_ab (p : ℤ) a
            rw [hgcd, Nat.cast_one] at hab
            exact ⟨Int.gcdA (p : ℤ) a, Int.gcdB (p : ℤ) a, by linarith⟩
          rcases hcop with ⟨u, v, huv⟩
          rw [← huv]
          exact J.add_mem (J.mul_mem_left u (hJ (Ideal.subset_span rfl))) (J.mul_mem_left v ha)
      have hx_mem : x ∈ Ideal.span {(p : ℤ)} := (Submodule.mem_sInf.mp hx) _ hmax
      rw [Ideal.mem_span_singleton] at hx_mem
      have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp hx_mem
      have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
      omega
  · -- Nonzero prime ideal in the PID `ℤ` is maximal!
    have : I.IsPrincipal := IsPrincipalIdealRing.principal I
    let g : ℤ := Submodule.IsPrincipal.generator I
    have hspan : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
    have hg0 : g ≠ 0 := by
      intro h0
      apply hbot
      rw [← hspan, h0, Ideal.span_singleton_zero]
    have hg_prime : Prime g :=
      (Ideal.span_singleton_prime hg0).mp (by rwa [hspan])
    have hmax : I.IsMaximal := by
      rw [← hspan]
      exact PrincipalIdealRing.isMaximal_of_irreducible hg_prime.irreducible
    refine ⟨{I}, fun J hJ => Or.inl (by rwa [Set.mem_singleton_iff.mp hJ]), ?_⟩
    rw [sInf_singleton]

/-- A field that is finite as a `ℤ`-module has prime characteristic `p > 0`. -/
private lemma ringChar_prime_of_module_finite_int (L : Type*) [Field L] [Module.Finite ℤ L] :
    Nat.Prime (ringChar L) := by
  rcases CharP.char_is_prime_or_zero L (ringChar L) with hp | h0
  · exact hp
  · exfalso
    have : CharP L 0 := by rw [← h0]; exact ringChar.charP L
    have : CharZero L := CharP.charP_to_charZero L
    -- `ℚ` embeds into `L`, so `ℚ` would be a finitely generated `ℤ`-module, contradiction!
    have hfinQ : Module.Finite ℤ ℚ := by
      let f : ℚ →ₗ[ℤ] L := (Rat.castHom L).toIntLinearMap
      exact Module.Finite.of_injective f (Rat.castHom L).injective
    obtain ⟨s, hs⟩ := hfinQ.fg_top
    let D : ℕ := ∏ x ∈ s, x.den
    have hD_pos : 0 < D := Finset.prod_pos fun x _ => x.pos
    have hmul_int : ∀ y : ℚ, y ∈ Submodule.span ℤ (s : Set ℚ) → ∃ m : ℤ, (D : ℚ) * y = (m : ℚ) := by
      intro y hy
      refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hy
      · intro x hx
        have hdvd : x.den ∣ D := Finset.dvd_prod_of_mem _ hx
        obtain ⟨k, hk⟩ := hdvd
        refine ⟨(k : ℤ) * x.num, ?_⟩
        have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt x.pos)
        calc (D : ℚ) * x
            = (x.den : ℚ) * (k : ℚ) * (x.num / x.den) := by
                rw [hk, Nat.cast_mul, Rat.num_div_den]
          _ = (k : ℚ) * (x.num : ℚ) := by field_simp [hden_ne]
          _ = (((k : ℤ) * x.num : ℤ) : ℚ) := by push_cast; rfl
      · rintro a b _ _ ⟨ma, hma⟩ ⟨mb, hmb⟩
        exact ⟨ma + mb, by rw [mul_add, hma, hmb]; push_cast; rfl⟩
      · rintro c a _ ⟨ma, hma⟩
        exact ⟨c * ma, by
          rw [zsmul_eq_mul, ← mul_assoc, mul_comm (D : ℚ) (c : ℚ), mul_assoc, hma]
          push_cast; rfl⟩
    have hmem : (1 / (2 * (D : ℚ)) : ℚ) ∈ Submodule.span ℤ (s : Set ℚ) := by
      rw [hs]; trivial
    obtain ⟨m, hm⟩ := hmul_int _ hmem
    have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hD_pos)
    have hhalf : (1 : ℚ) / 2 = (m : ℚ) := by
      have : (D : ℚ) * (1 / (2 * (D : ℚ))) = 1 / 2 := by field_simp [hD_ne]
      linarith
    have h2m : (2 * m : ℤ) = 1 := by
      have : ((2 * m : ℤ) : ℚ) = (1 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega

end SimpleOmega94.PrimeFieldSpec

open SimpleOmega94.PrimeFieldSpec in
theorem solution (F : Type u) [Field F]
    (h : MME.matMulExp F < 9 / 4) :
    ∃ p : ℕ, ∃ (_ : Fact (Nat.Prime p)), MME.matMulExp (ZMod p) < 9 / 4 := by
  -- Extract `n > 1` with `log (rank MM(n,n,n)) / log n < 9/4`.
  have hne_iInf : ∃ n : ℕ,
      (if 1 < n then Real.log (MME.tensorRank (MME.MMTensor F n n n) : ℝ) / Real.log (n : ℝ) else 3) <
        (9 : ℝ) / 4 := by
    by_contra hall
    push Not at hall
    have hge : (9 : ℝ) / 4 ≤ MME.matMulExp F := le_ciInf hall
    linarith
  obtain ⟨n, hn_lt⟩ := hne_iInf
  have hn : 1 < n := by
    by_contra hle
    rw [if_neg hle] at hn_lt
    norm_num at hn_lt
  rw [if_pos hn] at hn_lt
  set r := MME.tensorRank (MME.MMTensor F n n n)
  have hne : { m | ∃ f : Fin m → ∀ s : Fin 3, MME.MMSpace F n n n s,
      MME.MMTensor F n n n = ∑ j, tprod F (f j) }.Nonempty := by
    let e : Fin (n * n * n) ≃ (Fin n × Fin n) × Fin n :=
      finProdFinEquiv.symm.trans (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl _))
    let G : (Fin n × Fin n) × Fin n → ∀ s : Fin 3, MME.MMSpace F n n n s := fun idx =>
      mkMMVec (Pi.single (idx.1.1, idx.1.2) 1) (Pi.single (idx.1.2, idx.2) 1)
        (Pi.single (idx.2, idx.1.1) 1)
    refine ⟨n * n * n, fun idx => G (e idx), ?_⟩
    rw [Equiv.sum_comp e (fun p => tprod F (G p)), MME.MMTensor,
      ← Finset.sum_product', ← Finset.sum_product', Finset.univ_product_univ,
      Finset.univ_product_univ]
    rfl
  obtain ⟨f, hf⟩ := Nat.sInf_mem hne
  -- Form the finitely generated `ℤ`-subalgebra `A ⊆ F` generated by all entries of `f`.
  let S : Set F := Set.range (fun (t : Fin r × Fin 3 × (Fin n × Fin n)) =>
    unMMVec (f t.1) t.2.1 t.2.2)
  let A : Subalgebra ℤ F := Algebra.adjoin ℤ S
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  have : Nontrivial A := ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  -- Pick a maximal ideal `m ⊂ A`; then `L := A ⧸ m` is a field finitely generated as a `ℤ`-algebra.
  obtain ⟨m, hm_max⟩ := Ideal.exists_maximal A
  let L := A ⧸ m
  let : Field L := Ideal.Quotient.field m
  have : IsJacobsonRing ℤ := isJacobsonRing_int
  have : Algebra.FiniteType ℤ L :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  have : Module.Finite ℤ L := finite_of_finite_type_of_isJacobsonRing ℤ L
  -- Hence `L` has prime characteristic `p` and is a finite-dimensional `ZMod p`-vector space!
  let p : ℕ := ringChar L
  have hp_prime : Nat.Prime p := ringChar_prime_of_module_finite_int L
  have : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have : CharP L p := ringChar.charP L
  let : Algebra (ZMod p) L := ZMod.algebra L p
  have : Module.Finite (ZMod p) L := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) L
  -- Lift entries of `f` into `A`, then reduce modulo `m` into `L`.
  have hmemA : ∀ (q : Fin r) (s : Fin 3) (x : Fin n × Fin n), unMMVec (f q) s x ∈ A := fun q s x =>
    Algebra.subset_adjoin ⟨(q, s, x), rfl⟩
  let uL : Fin r → Fin n × Fin n → L := fun q x => Ideal.Quotient.mk m ⟨unMMVec (f q) 0 x, hmemA q 0 x⟩
  let vL : Fin r → Fin n × Fin n → L := fun q x => Ideal.Quotient.mk m ⟨unMMVec (f q) 1 x, hmemA q 1 x⟩
  let wL : Fin r → Fin n × Fin n → L := fun q x => Ideal.Quotient.mk m ⟨unMMVec (f q) 2 x, hmemA q 2 x⟩
  have hcoordL : ∀ p₁ p₂ p₃ : Fin n × Fin n,
      ∑ q : Fin r, uL q p₁ * vL q p₂ * wL q p₃ =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then 1 else 0 := by
    intro p₁ p₂ p₃
    have hA_id : (∑ q : Fin r,
        (⟨unMMVec (f q) 0 p₁, hmemA q 0 p₁⟩ : A) *
        (⟨unMMVec (f q) 1 p₂, hmemA q 1 p₂⟩ : A) *
        (⟨unMMVec (f q) 2 p₃, hmemA q 2 p₃⟩ : A)) =
        if p₁.1 = p₃.2 ∧ p₁.2 = p₂.1 ∧ p₂.2 = p₃.1 then (1 : A) else 0 := by
      apply Subtype.ext
      push_cast
      have hc := coord_of_decomp f hf p₁ p₂ p₃
      simp only [unMMVec, apply_ite Subtype.val, ZeroMemClass.coe_zero, OneMemClass.coe_one]
      exact hc
    have hmap := congrArg (Ideal.Quotient.mk m) hA_id
    simp only [map_sum, map_mul, apply_ite (Ideal.Quotient.mk m), map_one, map_zero] at hmap
    exact hmap
  -- Use Kronecker powers + descent from `L` to `ZMod p` to get `matMulExp (ZMod p) ≤ log r / log n < 9/4`!
  refine ⟨p, ⟨hp_prime⟩, ?_⟩
  set d := Module.finrank (ZMod p) L
  have hd_pos : 1 ≤ d := Module.finrank_pos (R := ZMod p) (M := L)
  have hr_ge1 : 1 ≤ r := one_le_tensorRank_MMTensor (K := F) (by omega)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hbnd : BddBelow (Set.range (fun m : ℕ =>
      if 1 < m then Real.log (MME.tensorRank (MME.MMTensor (ZMod p) m m m) : ℝ) / Real.log (m : ℝ) else 3)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨m, rfl⟩
    dsimp only
    split_ifs with hm
    · exact div_nonneg
        (Real.log_nonneg (by exact_mod_cast one_le_tensorRank_MMTensor (K := ZMod p) (by omega)))
        (le_of_lt (Real.log_pos (by exact_mod_cast hm)))
    · norm_num
  have hle_log : MME.matMulExp (ZMod p) ≤ Real.log (r : ℝ) / Real.log (n : ℝ) := by
    have hforall : ∀ k : ℕ, 1 ≤ k →
        MME.matMulExp (ZMod p) ≤ Real.log ((d ^ 3 : ℕ) : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) +
          Real.log (r : ℝ) / Real.log (n : ℝ) := by
      intro k hk
      obtain ⟨uk, vk, wk, hck⟩ := coord_kronPow uL vL wL hcoordL k
      have hrank_k : MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)) ≤ d ^ 3 * r ^ k :=
        rank_descent_finite_ext uk vk wk hck
      have hnk_gt1 : 1 < n ^ k := one_lt_pow₀ hn (by omega)
      have h1 := ciInf_le hbnd (n ^ k)
      have hexp_k : MME.matMulExp (ZMod p) ≤
          Real.log (MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)) : ℝ) /
            Real.log ((n ^ k : ℕ) : ℝ) := by
        simpa [MME.matMulExp, hnk_gt1] using h1
      have hrank_pos : (0 : ℝ) < (MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)) : ℝ) := by
        exact_mod_cast (by
          have := one_le_tensorRank_MMTensor (K := ZMod p) (n := n ^ k) (by omega)
          omega : 0 < MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)))
      have hd3_pos : (0 : ℝ) < ((d ^ 3 : ℕ) : ℝ) := by
        exact_mod_cast (pow_pos (by omega : 0 < d) 3)
      have hrk_pos : (0 : ℝ) < ((r ^ k : ℕ) : ℝ) := by
        exact_mod_cast (pow_pos (by omega : 0 < r) k)
      have hlog_num : Real.log (MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)) : ℝ) ≤
          Real.log ((d ^ 3 : ℕ) : ℝ) + (k : ℝ) * Real.log (r : ℝ) := by
        calc Real.log (MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)) : ℝ)
            ≤ Real.log ((d ^ 3 * r ^ k : ℕ) : ℝ) :=
              Real.log_le_log hrank_pos (by exact_mod_cast hrank_k)
          _ = Real.log (((d ^ 3 : ℕ) : ℝ) * ((r ^ k : ℕ) : ℝ)) := by push_cast; rfl
          _ = Real.log ((d ^ 3 : ℕ) : ℝ) + Real.log ((r ^ k : ℕ) : ℝ) :=
              Real.log_mul (ne_of_gt hd3_pos) (ne_of_gt hrk_pos)
          _ = Real.log ((d ^ 3 : ℕ) : ℝ) + (k : ℝ) * Real.log (r : ℝ) := by
              congr 1; rw [Nat.cast_pow, Real.log_pow]
      have hlog_den : Real.log ((n ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log (n : ℝ) := by
        rw [Nat.cast_pow, Real.log_pow]
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hden_pos : 0 < (k : ℝ) * Real.log (n : ℝ) := mul_pos hk_pos hlogn_pos
      calc MME.matMulExp (ZMod p)
          ≤ Real.log (MME.tensorRank (MME.MMTensor (ZMod p) (n ^ k) (n ^ k) (n ^ k)) : ℝ) /
              ((k : ℝ) * Real.log (n : ℝ)) := by rwa [hlog_den] at hexp_k
        _ ≤ (Real.log ((d ^ 3 : ℕ) : ℝ) + (k : ℝ) * Real.log (r : ℝ)) /
              ((k : ℝ) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hlog_num (le_of_lt hden_pos)
        _ = Real.log ((d ^ 3 : ℕ) : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) +
              Real.log (r : ℝ) / Real.log (n : ℝ) := by
            field_simp [ne_of_gt hk_pos, ne_of_gt hlogn_pos]
    by_contra hlt
    push Not at hlt
    set δ : ℝ := MME.matMulExp (ZMod p) - Real.log (r : ℝ) / Real.log (n : ℝ)
    have hδ_pos : 0 < δ := by linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (max 1 (Real.log ((d ^ 3 : ℕ) : ℝ) / (δ * Real.log (n : ℝ))))
    have hk1 : 1 ≤ k := by
      have : (1 : ℝ) < (k : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk
      have : (1 : ℕ) < k := by exact_mod_cast this
      omega
    have hstep := hforall k hk1
    have hk_gt : Real.log ((d ^ 3 : ℕ) : ℝ) / (δ * Real.log (n : ℝ)) < (k : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hsmall : Real.log ((d ^ 3 : ℕ) : ℝ) / ((k : ℝ) * Real.log (n : ℝ)) < δ := by
      rw [div_lt_iff₀ (mul_pos hk_pos hlogn_pos)]
      have h1 := (div_lt_iff₀ (mul_pos hδ_pos hlogn_pos)).mp hk_gt
      linarith
    linarith
  exact lt_of_le_of_lt hle_log hn_lt
