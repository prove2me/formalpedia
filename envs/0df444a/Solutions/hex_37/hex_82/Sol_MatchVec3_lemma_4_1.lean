-- Prove2me | solution 1 for MatchVec3.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-18T00:29:31.031115+00:00
-- url     : https://prove2.me/submissions/7206aad1-507d-4f57-bb0e-84c17052d42e

import Mathlib
import Definitions.hex_3c.hex_e4.Def_MatchVec3_ResidueStructure
import Definitions.hex_b2.hex_96.Def_MatchVec3_tensorVec

namespace MatchVec3Proof

open scoped BigOperators Matrix

/-! ### Part 1: Combinatorial & Binomial Helpers for Lemma 4.1 -/

lemma choose_modEq_mod_pow {p a S r : ℕ} [Fact p.Prime] (hr : r < p ^ a) :
    (S.choose r : ZMod p) = ((S % p ^ a).choose r : ZMod p) := by
  have h1 := Choose.choose_modEq_choose_mul_prod_range_choose (n := S) (k := r) (p := p) a
  have h2 := Choose.choose_modEq_choose_mul_prod_range_choose (n := S % p ^ a) (k := r) (p := p) a
  rw [Nat.div_eq_of_lt hr, Nat.choose_zero_right, Nat.cast_one, one_mul] at h1 h2
  rw [← ZMod.intCast_eq_intCast_iff] at h1 h2
  push_cast at h1 h2
  rw [h1, h2]
  have hprod : (∏ i ∈ Finset.range a, ((S / p ^ i % p).choose (r / p ^ i % p) : ZMod p)) =
      ∏ i ∈ Finset.range a, (((S % p ^ a) / p ^ i % p).choose (r / p ^ i % p) : ZMod p) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hpow : p ^ a = p ^ i * p ^ (a - i) := by
      rw [← pow_add, Nat.add_sub_of_le hi.le]
    have hp_dvd : p ∣ p ^ (a - i) := dvd_pow_self p (by omega)
    have hdiv_eq : (S % p ^ a) / p ^ i = (S / p ^ i) % p ^ (a - i) := by
      rw [hpow, Nat.mod_mul_right_div_self]
    rw [hdiv_eq, Nat.mod_mod_of_dvd _ hp_dvd]
  rw [hprod]

lemma choose_mod_p_of_dvd {p a S : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hdvd : p ^ a ∣ S) :
    (S.choose (p ^ (a - 1)) : ZMod p) = 0 := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hpos : 0 < p ^ (a - 1) := Nat.pow_pos (Fact.out : p.Prime).pos
  have hr : p ^ (a - 1) < p ^ a := Nat.pow_lt_pow_right hp (by omega)
  rw [choose_modEq_mod_pow hr, Nat.mod_eq_zero_of_dvd hdvd,
    Nat.choose_eq_zero_of_lt hpos, Nat.cast_zero]

lemma choose_mod_p_of_dvd_not_dvd {p a S : ℕ} [Fact p.Prime] (ha : 1 ≤ a)
    (hdvd : p ^ (a - 1) ∣ S) (hndvd : ¬ p ^ a ∣ S) :
    (S.choose (p ^ (a - 1)) : ZMod p) ≠ 0 := by
  obtain ⟨t, ht⟩ := hdvd
  have h1 := Choose.choose_pow_mul_pow_mul_modEq_choose (p := p) (k := a - 1) (a := t) (b := 1)
  rw [mul_one, ← ht, Nat.choose_one_right] at h1
  rw [← ZMod.intCast_eq_intCast_iff] at h1
  push_cast at h1
  rw [h1]
  intro htz
  rw [ZMod.natCast_eq_zero_iff] at htz
  apply hndvd
  obtain ⟨u, hu⟩ := htz
  refine ⟨u, ?_⟩
  calc S = p ^ (a - 1) * (p * u) := by rw [ht, hu]
    _ = (p ^ (a - 1) * p) * u := by ring
    _ = p ^ a * u := by rw [← pow_succ, Nat.sub_add_cancel ha]

lemma sum_subtype_eq_sum_ite {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (f : α → R) :
    (∑ x : {x : α // P x}, f x.1) = ∑ x : α, if P x then f x else 0 := by
  rw [← Finset.sum_filter (s := Finset.univ)]
  refine Finset.sum_bij (fun x _ => x.1) (fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

lemma choose_sum_nat {n : ℕ} :
    ∀ (r : ℕ) (f : Fin n → ℕ),
      (∑ k : Fin n, f k).choose r =
        ∑ c : {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r},
          ∏ k : Fin n, (f k).choose (c.1 k : ℕ) := by
  induction n with
  | zero =>
    intro r f
    cases r with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_zero_right]
      have : Unique {c : Fin 0 → Fin 1 // ∑ k, (c k : ℕ) = 0} :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun x => Subtype.ext (funext fun i => Fin.elim0 i)⟩
      simp
    | succ r =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.choose_zero_succ]
      have : IsEmpty {c : Fin 0 → Fin (r + 2) // ∑ k, (c k : ℕ) = r + 1} :=
        ⟨fun x => by simpa using x.2⟩
      simp
  | succ n ih =>
    intro r f
    rw [Fin.sum_univ_succ, Nat.add_choose_eq]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (r + 1), (f 0).choose i * (∑ k : Fin n, f k.succ).choose (r - i) =
        ∑ i : Fin (r + 1),
          ∑ c : {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r},
            (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => (f 0).choose i * (∑ k : Fin n, f k.succ).choose (r - i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ih (r - i.val) (fun k => f k.succ), Finset.mul_sum]
      let G : {c : Fin n → Fin (r - i.val + 1) // ∑ k, (c k : ℕ) = r - i.val} ≃
          {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r} :=
        { toFun := fun c => ⟨fun k => ⟨(c.1 k).val, by have := (c.1 k).isLt; omega⟩, by
            have h1 : ∑ k : Fin n, (⟨(c.1 k).val, by have := (c.1 k).isLt; omega⟩ : Fin (r + 1)).val =
                ∑ k : Fin n, (c.1 k).val := rfl
            rw [h1, c.2]
            have := i.isLt
            omega⟩
          invFun := fun c => ⟨fun k => ⟨(c.1 k).val, by
            have hc := c.2
            have hk : (c.1 k).val ≤ ∑ j : Fin n, (c.1 j).val :=
              Finset.single_le_sum (f := fun j : Fin n => (c.1 j).val)
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
            omega⟩, by
            have h1 : ∑ k : Fin n, (⟨(c.1 k).val, by
                have hc := c.2
                have hk : (c.1 k).val ≤ ∑ j : Fin n, (c.1 j).val :=
                  Finset.single_le_sum (f := fun j : Fin n => (c.1 j).val)
                    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
                omega⟩ : Fin (r - i.val + 1)).val = ∑ k : Fin n, (c.1 k).val := rfl
            rw [h1]
            have := c.2
            omega⟩
          left_inv := fun c => by ext k; rfl
          right_inv := fun c => by ext k; rfl }
      exact Fintype.sum_equiv G
        (fun c => (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ))
        (fun c => (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ))
        (fun _ => rfl)
    rw [hsum]
    have hsigma :
        (∑ i : Fin (r + 1), ∑ c : {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r},
          (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ)) =
        ∑ p : {p : Fin (r + 1) × (Fin n → Fin (r + 1)) // p.1.val + ∑ k, (p.2 k : ℕ) = r},
          (f 0).choose p.1.1.val * ∏ k : Fin n, (f k.succ).choose (p.1.2 k : ℕ) := by
      have hinner : ∀ i : Fin (r + 1),
          (∑ c : {c : Fin n → Fin (r + 1) // i.val + ∑ k, (c k : ℕ) = r},
            (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c.1 k : ℕ)) =
          ∑ c : Fin n → Fin (r + 1),
            if i.val + ∑ k, (c k : ℕ) = r then
              (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c k : ℕ)
            else 0 := fun i =>
        sum_subtype_eq_sum_ite (fun c : Fin n → Fin (r + 1) => i.val + ∑ k, (c k : ℕ) = r)
          (fun c => (f 0).choose i.val * ∏ k : Fin n, (f k.succ).choose (c k : ℕ))
      simp_rw [hinner]
      rw [← Fintype.sum_prod_type']
      symm
      exact sum_subtype_eq_sum_ite
        (fun p : Fin (r + 1) × (Fin n → Fin (r + 1)) => p.1.val + ∑ k, (p.2 k : ℕ) = r)
        (fun p => (f 0).choose p.1.val * ∏ k : Fin n, (f k.succ).choose (p.2 k : ℕ))
    rw [hsigma]
    let F : {p : Fin (r + 1) × (Fin n → Fin (r + 1)) // p.1.val + ∑ k, (p.2 k : ℕ) = r} ≃
        {c : Fin (n + 1) → Fin (r + 1) // ∑ k, (c k : ℕ) = r} :=
      { toFun := fun p => ⟨Fin.cons p.1.1 p.1.2, by
          rw [Fin.sum_univ_succ]; simp [Fin.cons_zero, Fin.cons_succ, p.2]⟩
        invFun := fun c => ⟨(c.1 0, fun k => c.1 k.succ), by
          have := c.2; rw [Fin.sum_univ_succ] at this; exact this⟩
        left_inv := fun p => Subtype.ext (Prod.ext rfl rfl)
        right_inv := fun c => Subtype.ext (funext (Fin.cases rfl (fun _ => rfl))) }
    exact Fintype.sum_equiv F
      (fun p => (f 0).choose p.1.1.val * ∏ k : Fin n, (f k.succ).choose (p.1.2 k : ℕ))
      (fun c => ∏ k : Fin (n + 1), (f k).choose (c.1 k : ℕ))
      (fun p => by dsimp [F]; rw [Fin.prod_univ_succ]; rfl)

lemma card_tuple_sum_le {n : ℕ} :
    ∀ r : ℕ, 0 < n → Fintype.card {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} ≤ n ^ r
  | 0, hn => by
    have : Subsingleton {c : Fin n → Fin 1 // ∑ k, (c k : ℕ) = 0} :=
      ⟨fun a b => Subtype.ext (funext fun k => Fin.ext (by omega))⟩
    calc Fintype.card {c : Fin n → Fin 1 // ∑ k, (c k : ℕ) = 0} ≤ 1 :=
          Fintype.card_le_one_iff_subsingleton.mpr this
      _ = n ^ 0 := (pow_zero n).symm
  | r + 1, hn => by
    have ih := card_tuple_sum_le r hn
    let stepFn (k₀ : Fin n) (c : Fin n → Fin (r + 1)) (k : Fin n) : Fin (r + 2) :=
      if k = k₀ then ⟨(c k).val + 1, by omega⟩ else ⟨(c k).val, by omega⟩
    have hstepFn_val : ∀ k₀ c k, (stepFn k₀ c k : ℕ) = if k = k₀ then (c k).val + 1 else (c k).val :=
      fun k₀ c k => by by_cases hk : k = k₀ <;> simp [stepFn, hk]
    let step : Fin n × {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} →
        {c : Fin n → Fin (r + 2) // ∑ k, (c k : ℕ) = r + 1} :=
      fun ⟨k₀, c⟩ => ⟨stepFn k₀ c.1, by
        simp_rw [hstepFn_val]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), if_pos rfl]
        have hrest : (∑ k ∈ Finset.univ.erase k₀, if k = k₀ then (c.1 k).val + 1 else (c.1 k).val) =
            ∑ k ∈ Finset.univ.erase k₀, (c.1 k).val :=
          Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
        rw [hrest]
        have hsum := c.2
        rw [← Finset.add_sum_erase Finset.univ (fun k => (c.1 k).val) (Finset.mem_univ k₀)] at hsum
        omega⟩
    have hsurj : Function.Surjective step := by
      rintro ⟨c, hc⟩
      have hne : ∃ k₀ : Fin n, (c k₀).val ≠ 0 := by
        by_contra h0
        push Not at h0
        have hsum0 : ∑ k : Fin n, (c k).val = 0 := Finset.sum_eq_zero fun k _ => h0 k
        omega
      obtain ⟨k₀, hk₀⟩ := hne
      let predFn (k : Fin n) : Fin (r + 1) :=
        if hk : k = k₀ then ⟨(c k).val - 1, by
          have hc0 : (c k₀).val ≤ ∑ j : Fin n, (c j).val :=
            Finset.single_le_sum (f := fun j : Fin n => (c j).val) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k₀)
          subst hk; omega⟩
        else ⟨(c k).val, by
          have hc_sum := hc
          rw [← Finset.add_sum_erase Finset.univ (fun j => (c j).val) (Finset.mem_univ k₀)] at hc_sum
          have hk_le : (c k).val ≤ ∑ j ∈ Finset.univ.erase k₀, (c j).val :=
            Finset.single_le_sum (f := fun j : Fin n => (c j).val) (fun _ _ => Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
          omega⟩
      have hpredFn_val : ∀ k : Fin n, (predFn k : ℕ) = if k = k₀ then (c k).val - 1 else (c k).val :=
        fun k => by by_cases hk : k = k₀ <;> simp [predFn, hk]
      let c' : {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} :=
        ⟨predFn, by
          simp_rw [hpredFn_val]
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), if_pos rfl]
          have hrest : ∑ k ∈ Finset.univ.erase k₀, (if k = k₀ then (c k).val - 1 else (c k).val) =
              ∑ k ∈ Finset.univ.erase k₀, (c k).val :=
            Finset.sum_congr rfl fun k hk => if_neg (Finset.ne_of_mem_erase hk)
          rw [hrest]
          have hc_sum := hc
          rw [← Finset.add_sum_erase Finset.univ (fun j => (c j).val) (Finset.mem_univ k₀)] at hc_sum
          omega⟩
      refine ⟨⟨k₀, c'⟩, Subtype.ext (funext fun k => Fin.ext ?_)⟩
      change (stepFn k₀ c'.1 k : ℕ) = (c k).val
      rw [hstepFn_val]
      change (if k = k₀ then (predFn k : ℕ) + 1 else (predFn k : ℕ)) = (c k).val
      rw [hpredFn_val]
      by_cases hk : k = k₀
      · subst hk; simp; omega
      · simp [hk]
    calc Fintype.card {c : Fin n → Fin (r + 2) // ∑ k, (c k : ℕ) = r + 1}
        ≤ Fintype.card (Fin n × {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r}) :=
          Fintype.card_le_of_surjective step hsurj
      _ = n * Fintype.card {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r} := by
          rw [Fintype.card_prod, Fintype.card_fin]
      _ ≤ n * n ^ r := Nat.mul_le_mul_left n ih
      _ = n ^ (r + 1) := (pow_succ' n r).symm

theorem lemma_4_1 (m p q a b : ℕ) : ∃ d : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ α β : ZMod m,
    MatchVec3.ResidueStructure m p q a b α β →
    ∃ (Δ : (Fin n → ZMod m) → (Fin n → ZMod m) → ZMod p) (R : ℕ)
      (Φ Ψ : (Fin n → ZMod m) → Fin R → ZMod p),
      (∀ x y, x ⬝ᵥ y = β → Δ x y = 1) ∧
      (∀ x y, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = α → Δ x y = 0) ∧
      R ≤ n ^ d ∧
      (∀ x y, Δ x y = Φ x ⬝ᵥ Ψ y) ∧
      (∀ (h : ℕ), 1 ≤ h →
        R ^ h ≤ n ^ (d * h) ∧
        (∀ x y : Fin h → Fin n → ZMod m,
          ∏ ℓ, Δ (x ℓ) (y ℓ) =
            MatchVec3.tensorVec (fun ℓ => Φ (x ℓ)) ⬝ᵥ MatchVec3.tensorVec (fun ℓ => Ψ (y ℓ))) ∧
        (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
          (x : Fin h → ι → Fin n → ZMod m) (y : Fin h → κ → Fin n → ZMod m),
          (Matrix.of fun i j => ∏ ℓ, Δ (x ℓ i) (y ℓ j)).rank ≤ n ^ (d * h))) := by
  let r : ℕ := p ^ (a - 1)
  refine ⟨r * (m + 1), fun n hn α β hRes => ?_⟩
  have : Fact p.Prime := ⟨hRes.p_prime⟩
  have hm_pos : 0 < m := by
    rw [hRes.m_eq]
    exact Nat.mul_pos (pow_pos hRes.p_prime.pos a) (pow_pos hRes.q_prime.pos b)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hpa_dvd_m : p ^ a ∣ m := ⟨q ^ b, hRes.m_eq⟩
  have hβ_choose_ne : ((β.val.choose r : ZMod p)) ≠ 0 :=
    choose_mod_p_of_dvd_not_dvd hRes.a_pos
      ((dvd_mul_right (p ^ (a - 1)) (q ^ b)).trans hRes.β_dvd) hRes.β_not_dvd
  let c₀ : ZMod p := ((β.val.choose r : ZMod p))⁻¹
  let S_nat (x y : Fin n → ZMod m) : ℕ := ∑ k : Fin n, (x k).val * (y k).val
  have hS_cast : ∀ x y : Fin n → ZMod m, (S_nat x y : ZMod m) = x ⬝ᵥ y := fun x y => by
    simp [S_nat, dotProduct, Nat.cast_sum, Nat.cast_mul]
  let Δ : (Fin n → ZMod m) → (Fin n → ZMod m) → ZMod p := fun x y =>
    c₀ * ((S_nat x y).choose r : ZMod p)
  let CType := {c : Fin n → Fin (r + 1) // ∑ k, (c k : ℕ) = r}
  let supp (c : CType) := {k : Fin n // 0 < (c.1 k : ℕ)}
  let Idx := Σ c : CType, (supp c → Fin m)
  let e := Fintype.equivFin Idx
  let R := Fintype.card Idx
  let Φ_idx (x : Fin n → ZMod m) (idx : Idx) : ZMod p :=
    c₀ * ∏ k : supp idx.1, if (x k.1).val = (idx.2 k).val then (1 : ZMod p) else 0
  let Ψ_idx (y : Fin n → ZMod m) (idx : Idx) : ZMod p :=
    ∏ k : supp idx.1, (((idx.2 k).val * (y k.1).val).choose (idx.1.1 k.1 : ℕ) : ZMod p)
  let Φ : (Fin n → ZMod m) → Fin R → ZMod p := fun x j => Φ_idx x (e.symm j)
  let Ψ : (Fin n → ZMod m) → Fin R → ZMod p := fun y j => Ψ_idx y (e.symm j)
  have hΔ_eq : ∀ x y, Δ x y = Φ x ⬝ᵥ Ψ y := by
    intro x y
    rw [dotProduct, ← Fintype.sum_equiv e (fun idx => Φ_idx x idx * Ψ_idx y idx)
      (fun j => Φ x j * Ψ y j) (fun idx => by simp [Φ, Ψ])]
    rw [Fintype.sum_sigma]
    have hterm : ∀ c : CType,
        (∑ u : supp c → Fin m, Φ_idx x ⟨c, u⟩ * Ψ_idx y ⟨c, u⟩) =
        c₀ * ∏ k : Fin n, (((x k).val * (y k).val).choose (c.1 k : ℕ) : ZMod p) := by
      intro c
      let u₀ : supp c → Fin m := fun k => ⟨(x k.1).val, ZMod.val_lt (x k.1)⟩
      rw [Finset.sum_eq_single u₀]
      · have hprod1 : (∏ k : supp c, if (x k.1).val = (u₀ k).val then (1 : ZMod p) else 0) = 1 :=
          Finset.prod_eq_one fun k _ => if_pos rfl
        have hprod2 : (∏ k : supp c, (((u₀ k).val * (y k.1).val).choose (c.1 k.1 : ℕ) : ZMod p)) =
            ∏ k : Fin n, (((x k).val * (y k).val).choose (c.1 k : ℕ) : ZMod p) := by
          have hsub : (∏ k : supp c, (((x k.1).val * (y k.1).val).choose (c.1 k.1 : ℕ) : ZMod p)) =
              ∏ k : Fin n, if 0 < (c.1 k : ℕ) then
                (((x k).val * (y k).val).choose (c.1 k : ℕ) : ZMod p) else 1 := by
            rw [← Finset.prod_filter (s := Finset.univ)]
            refine Finset.prod_bij (fun k _ => k.1)
              (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
              (fun _ _ => rfl)
          rw [hsub]
          refine Finset.prod_congr rfl fun k _ => ?_
          by_cases hk : 0 < (c.1 k : ℕ)
          · rw [if_pos hk]
          · have hk0 : (c.1 k : ℕ) = 0 := by omega
            rw [if_neg hk, hk0, Nat.choose_zero_right, Nat.cast_one]
        dsimp [Φ_idx, Ψ_idx]
        rw [hprod1, mul_one]
        exact congrArg (c₀ * ·) hprod2
      · intro u _ hu
        have hne : ∃ k : supp c, (x k.1).val ≠ (u k).val := by
          by_contra hall
          push Not at hall
          apply hu
          funext k
          exact Fin.ext (hall k).symm
        obtain ⟨k, hk⟩ := hne
        have hzero : (∏ j : supp c, if (x j.1).val = (u j).val then (1 : ZMod p) else 0) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
        simp [Φ_idx, hzero]
      · intro h; exact False.elim (h (Finset.mem_univ u₀))
    simp_rw [hterm, ← Finset.mul_sum]
    dsimp [Δ, S_nat]
    rw [choose_sum_nat]
    congr 1
    push_cast
    rfl
  have hR_le : R ≤ n ^ (r * (m + 1)) := by
    have hcard_c : Fintype.card CType ≤ n ^ r := card_tuple_sum_le r (by omega)
    have hcard_supp : ∀ c : CType, Fintype.card (supp c) ≤ r := fun c => by
      have h1 : Fintype.card (supp c) = ∑ _k : supp c, 1 := by simp
      have h2 : ∑ _k : supp c, 1 ≤ ∑ k : supp c, (c.1 k.1 : ℕ) :=
        Finset.sum_le_sum fun k _ => k.2
      have h3 : ∑ k : supp c, (c.1 k.1 : ℕ) ≤ ∑ k : Fin n, (c.1 k : ℕ) := by
        rw [sum_subtype_eq_sum_ite (fun k : Fin n => 0 < (c.1 k : ℕ)) (fun k => (c.1 k : ℕ))]
        refine Finset.sum_le_sum fun k _ => by split_ifs <;> omega
      omega
    have hcard_u : ∀ c : CType, Fintype.card (supp c → Fin m) ≤ m ^ r := fun c => by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact Nat.pow_le_pow_right hm_pos (hcard_supp c)
    have hm_le_pow : m ≤ n ^ m := by
      have hm_lt : m < 2 ^ m := Nat.lt_pow_self (by norm_num)
      exact hm_lt.le.trans (Nat.pow_le_pow_left hn m)
    have hmr : m ^ r ≤ n ^ (m * r) := by
      calc m ^ r ≤ (n ^ m) ^ r := Nat.pow_le_pow_left hm_le_pow r
        _ = n ^ (m * r) := (pow_mul n m r).symm
    calc R = ∑ c : CType, Fintype.card (supp c → Fin m) := Fintype.card_sigma
      _ ≤ ∑ _c : CType, m ^ r := Finset.sum_le_sum fun c _ => hcard_u c
      _ = Fintype.card CType * m ^ r := by simp
      _ ≤ n ^ r * n ^ (m * r) := Nat.mul_le_mul hcard_c hmr
      _ = n ^ (r + m * r) := (pow_add n _ _).symm
      _ = n ^ (r * (m + 1)) := by congr 1; ring
  refine ⟨Δ, R, Φ, Ψ, ?_, ?_, hR_le, hΔ_eq, ?_⟩
  · intro x y hxy
    have hmod : S_nat x y % p ^ a = β.val % p ^ a := by
      have hcast : (S_nat x y : ZMod m) = (β.val : ZMod m) := by
        rw [hS_cast, hxy, ZMod.natCast_zmod_val]
      rw [ZMod.natCast_eq_natCast_iff] at hcast
      have hmodm : S_nat x y ≡ β.val [MOD m] := hcast
      exact hmodm.of_dvd hpa_dvd_m
    have hch : ((S_nat x y).choose r : ZMod p) = (β.val.choose r : ZMod p) := by
      have hr_lt : r < p ^ a := Nat.pow_lt_pow_right hRes.p_prime.one_lt (by have := hRes.a_pos; omega)
      rw [choose_modEq_mod_pow hr_lt, hmod, ← choose_modEq_mod_pow hr_lt]
    dsimp [Δ]
    rw [hch]
    exact inv_mul_cancel₀ hβ_choose_ne
  · intro x y hxy
    have hdvd : p ^ a ∣ S_nat x y := by
      rcases hxy with h0 | hα
      · have hcast : (S_nat x y : ZMod m) = 0 := by rw [hS_cast, h0]
        rw [ZMod.natCast_eq_zero_iff] at hcast
        exact hpa_dvd_m.trans hcast
      · have hcast : (S_nat x y : ZMod m) = (α.val : ZMod m) := by
          rw [hS_cast, hα, ZMod.natCast_zmod_val]
        rw [ZMod.natCast_eq_natCast_iff] at hcast
        have hpa_mod : S_nat x y ≡ α.val [MOD p ^ a] := hcast.of_dvd hpa_dvd_m
        have hα_pa : p ^ a ∣ α.val :=
          (dvd_mul_right (p ^ a) (q ^ (b - 1))).trans hRes.α_dvd
        exact (Nat.dvd_iff_mod_eq_zero).mpr (by rw [hpa_mod, Nat.mod_eq_zero_of_dvd hα_pa])
    dsimp [Δ]
    rw [choose_mod_p_of_dvd hRes.a_pos hdvd, mul_zero]
  · intro h _
    refine ⟨?_, ?_, ?_⟩
    · calc R ^ h ≤ (n ^ (r * (m + 1))) ^ h := Nat.pow_le_pow_left hR_le h
        _ = n ^ (r * (m + 1) * h) := (pow_mul n _ _).symm
    · intro x y
      simp_rw [hΔ_eq, dotProduct]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp [MatchVec3.tensorVec, Finset.prod_mul_distrib]
    · intro ι κ _ _ x y
      let A : Matrix ι (Fin h → Fin R) (ZMod p) :=
        Matrix.of fun i idx => MatchVec3.tensorVec (fun ℓ => Φ (x ℓ i)) idx
      let B : Matrix (Fin h → Fin R) κ (ZMod p) :=
        Matrix.of fun idx j => MatchVec3.tensorVec (fun ℓ => Ψ (y ℓ j)) idx
      have hM : (Matrix.of fun i j => ∏ ℓ, Δ (x ℓ i) (y ℓ j)) = A * B := by
        ext i j
        rw [Matrix.of_apply, Matrix.mul_apply]
        have hprod : ∏ ℓ : Fin h, Δ (x ℓ i) (y ℓ j) =
            MatchVec3.tensorVec (fun ℓ => Φ (x ℓ i)) ⬝ᵥ
              MatchVec3.tensorVec (fun ℓ => Ψ (y ℓ j)) := by
          simp_rw [hΔ_eq, dotProduct]
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun idx _ => ?_
          simp [MatchVec3.tensorVec, Finset.prod_mul_distrib]
        exact hprod
      rw [hM]
      have hA_rank : A.rank ≤ R ^ h := by
        let eι := (Fintype.equivFin ι).symm
        let ec := (Fintype.equivFin (Fin h → Fin R)).symm
        have hA_eq : A = (A.submatrix eι ec).submatrix (Fintype.equivFin ι)
            (Fintype.equivFin (Fin h → Fin R)) := by
          ext i j
          simp [eι, ec]
        rw [hA_eq]
        calc ((A.submatrix eι ec).submatrix (Fintype.equivFin ι)
              (Fintype.equivFin (Fin h → Fin R))).rank
            ≤ (A.submatrix eι ec).rank := Matrix.rank_submatrix_le _ _ _
          _ ≤ Fintype.card (Fin h → Fin R) := Matrix.rank_le_width _
          _ = R ^ h := by simp
      calc (A * B).rank ≤ A.rank := Matrix.rank_mul_le_left A B
        _ ≤ R ^ h := hA_rank
        _ ≤ n ^ (r * (m + 1) * h) := by
          calc R ^ h ≤ (n ^ (r * (m + 1))) ^ h := Nat.pow_le_pow_left hR_le h
            _ = n ^ (r * (m + 1) * h) := (pow_mul n _ _).symm

end MatchVec3Proof

theorem solution (m p q a b : ℕ) : ∃ d : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ α β : ZMod m,
    MatchVec3.ResidueStructure m p q a b α β →
    ∃ (Δ : (Fin n → ZMod m) → (Fin n → ZMod m) → ZMod p) (R : ℕ)
      (Φ Ψ : (Fin n → ZMod m) → Fin R → ZMod p),
      (∀ x y, x ⬝ᵥ y = β → Δ x y = 1) ∧
      (∀ x y, x ⬝ᵥ y = 0 ∨ x ⬝ᵥ y = α → Δ x y = 0) ∧
      R ≤ n ^ d ∧
      (∀ x y, Δ x y = Φ x ⬝ᵥ Ψ y) ∧
      (∀ (h : ℕ), 1 ≤ h →
        R ^ h ≤ n ^ (d * h) ∧
        (∀ x y : Fin h → Fin n → ZMod m,
          ∏ ℓ, Δ (x ℓ) (y ℓ) =
            MatchVec3.tensorVec (fun ℓ => Φ (x ℓ)) ⬝ᵥ MatchVec3.tensorVec (fun ℓ => Ψ (y ℓ))) ∧
        (∀ (ι κ : Type) [Fintype ι] [Fintype κ]
          (x : Fin h → ι → Fin n → ZMod m) (y : Fin h → κ → Fin n → ZMod m),
          (Matrix.of fun i j => ∏ ℓ, Δ (x ℓ i) (y ℓ j)).rank ≤ n ^ (d * h))) :=
  MatchVec3Proof.lemma_4_1 m p q a b
