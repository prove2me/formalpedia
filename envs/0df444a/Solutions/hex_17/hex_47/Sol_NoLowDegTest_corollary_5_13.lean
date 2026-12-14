-- Prove2me | solution 1 for NoLowDegTest.corollary_5_13
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T06:30:27.452416+00:00
-- url     : https://prove2.me/submissions/a8a69912-4d81-4a26-92fd-a63d001a8b25

import Mathlib
import Definitions.hex_45.hex_90.Def_NoLowDegTest_ReedMuller
import Theorems.hex_e1.hex_b0.Thm_NoLowDegTest_lemma_5_12

set_option autoImplicit false

open Matrix ComplexOrder

open NoLowDegTest

namespace P2M_1747d5ab

variable {m q : ℕ} [Fact q.Prime]

def red (q n : ℕ) : ℕ := if n < q then n else n - (q - 1)

lemma red_lt {a b : ℕ} (ha : a < q) (hb : b < q) : red q (a + b) < q := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  unfold red; split_ifs with h <;> omega

omit [Fact q.Prime] in
lemma red_le (n : ℕ) : red q n ≤ n := by unfold red; split_ifs <;> omega

lemma pow_red (x : ZMod q) {a b : ℕ} (ha : a < q) (hb : b < q) :
    x ^ a * x ^ b = x ^ red q (a + b) := by
  rw [← pow_add]
  unfold red
  split_ifs with h
  · rfl
  · have h1 : a + b = (a + b - q) + q := by omega
    rw [h1, pow_add, ZMod.pow_card, ← pow_succ]
    congr 1
    omega

lemma monomial_mul (α β : Fin m → Fin q) :
    (monomial α : (Fin m → ZMod q) → ZMod q) * monomial β =
      monomial (fun i => (⟨red q (α i + β i), red_lt (α i).2 (β i).2⟩ : Fin q)) := by
  funext x
  simp only [Pi.mul_apply, monomial]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact pow_red (x i) (α i).2 (β i).2

lemma mul_mem {d e : ℤ} {g h : (Fin m → ZMod q) → ZMod q} (hg : g ∈ polySpace m q d)
    (hh : h ∈ polySpace m q e) : g * h ∈ polySpace m q (d + e) := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    induction hh using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨β, rfl⟩ := hy
      rw [monomial_mul]
      apply Submodule.subset_span
      refine ⟨⟨_, ?_⟩, rfl⟩
      have h1 : (∑ i, ((⟨red q ((α.1 i : ℕ) + (β.1 i : ℕ)), red_lt (α.1 i).2 (β.1 i).2⟩ : Fin q) : ℕ))
          ≤ (∑ i, (α.1 i : ℕ)) + ∑ i, (β.1 i : ℕ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => red_le _
      have h2 := α.2
      have h3 := β.2
      push_cast at h1 h2 h3 ⊢
      linarith
    | zero => simp
    | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx

lemma one_mem : (1 : (Fin m → ZMod q) → ZMod q) ∈ polySpace m q 1 := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have h : (1 : (Fin m → ZMod q) → ZMod q) = monomial (fun _ => (⟨0, by omega⟩ : Fin q)) := by
    funext x; simp [monomial]
  rw [h]
  exact Submodule.subset_span ⟨⟨_, by simp⟩, rfl⟩

lemma coord_mem (k : Fin m) : (fun x : Fin m → ZMod q => x k) ∈ polySpace m q 1 := by
  have hq : 1 < q := (Fact.out : q.Prime).one_lt
  have h : (fun x : Fin m → ZMod q => x k) =
      monomial (fun i => (⟨if i = k then 1 else 0, by split_ifs <;> omega⟩ : Fin q)) := by
    funext x
    simp only [monomial]
    rw [Finset.prod_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  rw [h]
  refine Submodule.subset_span ⟨⟨_, ?_⟩, rfl⟩
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end P2M_1747d5ab

namespace P2M_1747d5ab
variable {m q : ℕ} [Fact q.Prime]

lemma sum_monomial_eq_zero (α : Fin m → Fin q) (hα : ∑ i, (α i : ℕ) < m * (q - 1)) :
    ∑ x : Fin m → ZMod q, monomial α x = 0 := by
  simp only [monomial]
  have hps := Fintype.prod_sum (fun (i : Fin m) (y : ZMod q) => y ^ (α i : ℕ))
  rw [← hps]
  obtain ⟨i, hi⟩ : ∃ i, (α i : ℕ) < q - 1 := by
    by_contra h
    push Not at h
    have h2 : m * (q - 1) ≤ ∑ i, (α i : ℕ) := by
      calc m * (q - 1) = ∑ _i : Fin m, (q - 1) := by simp
        _ ≤ ∑ i, (α i : ℕ) := Finset.sum_le_sum fun i _ => h i
    omega
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  exact FiniteField.sum_pow_lt_card_sub_one (K := ZMod q) (α i : ℕ) (by rw [ZMod.card]; exact hi)

lemma sum_eq_zero_of_mem {D : ℤ} (hD : D < (m : ℤ) * ((q : ℤ) - 1))
    {f : (Fin m → ZMod q) → ZMod q} (hf : f ∈ polySpace m q D) : ∑ x, f x = 0 := by
  have hq : 1 ≤ q := (Fact.out : q.Prime).one_lt.le
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    apply sum_monomial_eq_zero
    have h1 := α.2
    have h2 : ((m * (q - 1) : ℕ) : ℤ) = (m : ℤ) * ((q : ℤ) - 1) := by
      push_cast [Nat.cast_sub hq]; ring
    omega
  | zero => simp
  | add x y _ _ hx hy => simp [Finset.sum_add_distrib, hx, hy]
  | smul c x _ hx => simp [← Finset.mul_sum, hx]

end P2M_1747d5ab

open P2M_1747d5ab in
theorem solution {m q : ℕ} [Fact q.Prime] (d : ℕ) (U : Finset (Fin m → ZMod q))
    (hU : LinearIndependent (ZMod q) (fun u : U => column m q d (u : Fin m → ZMod q))) :
    ∀ e : (Fin m → ZMod q) → ZMod q, (∀ x, x ∉ U → e x = 0) →
      ∀ e' : (Fin m → ZMod q) → ZMod q,
        e' - e ∈ RM q m ((m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2)) → e' ≠ e → wt e < wt e' := by
  intro e he e' hdiff hne
  by_contra hlt
  push Not at hlt
  have hsim : simD m q ((2 * d + 1 : ℕ) : ℤ) e' e := by
    intro f hf
    have hprod := mul_mem hdiff hf
    have hdeg : (m : ℤ) * ((q : ℤ) - 1) - (2 * (d : ℤ) + 2) + ((2 * d + 1 : ℕ) : ℤ) =
        (m : ℤ) * ((q : ℤ) - 1) - 1 := by push_cast; ring
    rw [hdeg] at hprod
    have h0 := sum_eq_zero_of_mem (by omega) hprod
    simp only [Pi.mul_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at h0
    exact sub_eq_zero.mp h0
  set S := Finset.univ.filter (fun x => e x ≠ 0) with hS
  have hSU : S ⊆ U := by
    intro x hx; by_contra h; simp [S, he x h] at hx
  set t := S.card with ht
  let eqv := S.equivFin
  let u : Fin t ↪ (Fin m → ZMod q) := ⟨fun i => (eqv.symm i : Fin m → ZMod q), by
    intro i j h; exact eqv.symm.injective (Subtype.ext h)⟩
  have huS : ∀ i, u i ∈ S := fun i => (eqv.symm i).2
  have hune : ∀ i, e (u i) ≠ 0 := fun i => by
    have := huS i
    simpa [S] using this
  let c : Fin t → (ZMod q)ˣ := fun i => Units.mk0 (e (u i)) (hune i)
  have hUu : LinearIndependent (ZMod q) (fun i => column m q d (u i)) := by
    let ι : Fin t → U := fun i => ⟨u i, hSU (huS i)⟩
    have hι : Function.Injective ι := by
      intro i j h
      have h' : u i = u j := congrArg (fun z : U => (z : Fin m → ZMod q)) h
      exact u.injective h'
    exact hU.comp ι hι
  have he_eq : e = ∑ i, Pi.single (u i) (c i : ZMod q) := by
    funext x
    by_cases hx : x ∈ S
    · obtain ⟨i, hi⟩ : ∃ i, u i = x := ⟨eqv ⟨x, hx⟩, by
        show ((eqv.symm (eqv ⟨x, hx⟩) : S) : Fin m → ZMod q) = x
        rw [Equiv.symm_apply_apply]⟩
      subst hi
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp [c]
      · intro j _ hji
        rw [Pi.single_apply, if_neg]
        intro h; exact hji (u.injective h).symm
      · simp
    · have hx0 : e x = 0 := by simpa [S] using hx
      rw [hx0, Finset.sum_apply]; symm
      apply Finset.sum_eq_zero; intro i _
      rw [Pi.single_apply, if_neg]
      intro h; exact hx (h ▸ huS i)
  have hwt : wt e' ≤ t := hlt
  rw [he_eq] at hsim
  have h5 := NoLowDegTest.lemma_5_12 d t u c hUu e' hwt hsim
  exact hne (h5.trans he_eq.symm)
