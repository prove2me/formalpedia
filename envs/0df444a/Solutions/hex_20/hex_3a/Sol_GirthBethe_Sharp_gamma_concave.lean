-- Prove2me | solution 1 for GirthBethe.Sharp.gamma_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:34:57.088127+00:00
-- url     : https://prove2.me/submissions/5e966482-4ada-421b-a988-3b9853d9c70c

import Mathlib
import Definitions.hex_52.hex_e2.Def_GirthBethe_Sharp_LocalFunctionals
import Theorems.hex_92.hex_28.Thm_GirthBethe_Sharp_gamma_deletion_identity
import Theorems.hex_36.hex_b3.Thm_GirthBethe_Sharp_local_bethe_nonnegative_concave
import Theorems.hex_4a.hex_a5.Thm_GirthBethe_Sharp_localFun_embedding_invariant

open Finset GirthBethe.Sharp

namespace GBx_CONC

lemma concave_sum {E α : Type*} [AddCommMonoid E] [Module ℝ E] {D : Set E} (hD : Convex ℝ D)
    (s : Finset α) (f : α → E → ℝ) (hf : ∀ i ∈ s, ConcaveOn ℝ D (f i)) :
    ConcaveOn ℝ D (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using concaveOn_const (0 : ℝ) hD
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    refine (h1.add h2).congr fun x _ => ?_
    simp [Finset.sum_insert hi]

lemma sum_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℝ) (a : ι) :
    ∑ i : {i // i ≠ a}, q i = (∑ i, q i) - q a := by
  have h : ∑ i ∈ univ.erase a, q i = ∑ i : {i // i ≠ a}, q i :=
    Finset.sum_subtype _ (by simp) q
  rw [← h, ← Finset.add_sum_erase univ q (Finset.mem_univ a)]
  ring

lemma le_one_of_mem {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : q ∈ stdSimplex ℝ ι) (a : ι) :
    q a ≤ 1 := by
  rw [← hq.2]; exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ a)

lemma deletion_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ}
    (hq : q ∈ stdSimplex ℝ ι) (a : ι) (hs : 0 < 1 - q a) :
    deletion q a ∈ stdSimplex ℝ {i // i ≠ a} := by
  refine ⟨fun i => div_nonneg (hq.1 i) hs.le, ?_⟩
  unfold deletion
  rw [← Finset.sum_div, sum_ne q a, hq.2]
  exact div_self hs.ne'

lemma zero_of_one {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℝ}
    (hq : q ∈ stdSimplex ℝ ι) {a : ι} (h : q a = 1) (i : ι) (hi : i ≠ a) : q i = 0 := by
  have hs : ∑ j : {j // j ≠ a}, q j = 0 := by rw [sum_ne q a, hq.2, h]; ring
  have := (Fintype.sum_eq_zero_iff_of_nonneg (fun j : {j // j ≠ a} => hq.1 j)).1 hs
  exact congrFun this ⟨i, hi⟩

/-- perspective of a concave function -/
lemma wd_concave {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι)
    (hG : ConcaveOn ℝ (stdSimplex ℝ {i // i ≠ a}) gammaFun) :
    ConcaveOn ℝ (stdSimplex ℝ ι) (fun q => weightedDeletion q a) := by
  refine ⟨convex_stdSimplex ℝ ι, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  have hm : α • x + β • y ∈ stdSimplex ℝ ι := (convex_stdSimplex ℝ ι) hx hy hα hβ hαβ
  set m := α • x + β • y with hmdef
  have hma : m a = α * x a + β * y a := by simp [hmdef]
  have hx1 := le_one_of_mem hx a
  have hy1 := le_one_of_mem hy a
  set s := 1 - x a with hsdef
  set t := 1 - y a with htdef
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := by linarith
  have hsm : 1 - m a = α * s + β * t := by
    rw [hma, hsdef, htdef]; have : α = 1 - β := by linarith
    subst this; ring
  simp only [smul_eq_mul]
  unfold weightedDeletion
  rcases (add_nonneg (mul_nonneg hα hs0) (mul_nonneg hβ ht0)).lt_or_eq with hpos | hzero
  · have hmne : m a ≠ 1 := by intro h; rw [h] at hsm; linarith
    rw [if_neg hmne]
    rw [hsm]
    have hpos' : 0 < 1 - m a := by linarith
    rcases hs0.lt_or_eq with hs | hs
    · rcases ht0.lt_or_eq with ht | ht
      · -- generic case
        have hxne : x a ≠ 1 := by intro h; rw [hsdef, h] at hs; linarith
        have hyne : y a ≠ 1 := by intro h; rw [htdef, h] at ht; linarith
        rw [if_neg hxne, if_neg hyne]
        set c := α * s + β * t with hc
        have hcpos : 0 < c := hpos
        have hdel : deletion m a = (α * s / c) • deletion x a + (β * t / c) • deletion y a := by
          funext i
          simp only [deletion, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [hsm, ← hsdef, ← htdef]
          have : m i = α * x i + β * y i := by simp [hmdef]
          rw [this]
          field_simp
        have hconc := hG.2 (deletion_mem hx a (by linarith)) (deletion_mem hy a (by linarith))
          (div_nonneg (mul_nonneg hα hs0) hcpos.le) (div_nonneg (mul_nonneg hβ ht0) hcpos.le)
          (by rw [← add_div]; exact div_self hcpos.ne')
        rw [← hdel] at hconc
        simp only [smul_eq_mul] at hconc
        have := mul_le_mul_of_nonneg_left hconc hcpos.le
        rw [← hsdef, ← htdef]
        calc α * (s * gammaFun (deletion x a)) + β * (t * gammaFun (deletion y a))
            = c * (α * s / c * gammaFun (deletion x a) + β * t / c * gammaFun (deletion y a)) := by
              field_simp
          _ ≤ c * gammaFun (deletion m a) := this
      · -- t = 0 : y = e_a
        have hya : y a = 1 := by linarith
        have hxne : x a ≠ 1 := by intro h; rw [hsdef, h] at hs; linarith
        rw [if_neg hxne, if_pos hya, ← ht]
        have hdel : deletion m a = deletion x a := by
          funext i
          simp only [deletion]
          rw [hsm, ← ht]
          have : m i = α * x i := by
            simp [hmdef, zero_of_one hy hya i i.2]
          rw [this, ← hsdef]
          have hα' : 0 < α := by
            rcases hα.lt_or_eq with h | h
            · exact h
            · rw [← ht] at hpos; rw [← h] at hpos; simp at hpos
          field_simp <;> ring
        rw [hdel, hsdef]; apply le_of_eq; ring
    · -- s = 0 : x = e_a
      have hxa : x a = 1 := by linarith
      rw [if_pos hxa, ← hs]
      have ht : 0 < t := by
        rcases ht0.lt_or_eq with h | h
        · exact h
        · rw [← hs, ← h] at hpos; simp at hpos
      have hyne : y a ≠ 1 := by intro h; rw [htdef, h] at ht; linarith
      rw [if_neg hyne]
      have hβ' : 0 < β := by
        rcases hβ.lt_or_eq with h | h
        · exact h
        · rw [← hs, ← h] at hpos; simp at hpos
      have hdel : deletion m a = deletion y a := by
        funext i
        simp only [deletion]
        rw [hsm, ← hs]
        have : m i = β * y i := by
          simp [hmdef, zero_of_one hx hxa i i.2]
        rw [this, ← htdef]
        field_simp <;> ring
      rw [hdel, htdef]; apply le_of_eq; ring
  · -- 1 - m a = 0
    have h1 : α * s = 0 := by linarith [mul_nonneg hα hs0, mul_nonneg hβ ht0]
    have h2 : β * t = 0 := by linarith [mul_nonneg hα hs0, mul_nonneg hβ ht0]
    have hma1 : m a = 1 := by linarith
    rw [if_pos hma1]
    have e1 : α * (if x a = 1 then 0 else (1 - x a) * gammaFun (deletion x a)) = 0 := by
      split_ifs
      · ring
      · rw [← hsdef, ← mul_assoc, h1, zero_mul]
    have e2 : β * (if y a = 1 then 0 else (1 - y a) * gammaFun (deletion y a)) = 0 := by
      split_ifs
      · ring
      · rw [← htdef, ← mul_assoc, h2, zero_mul]
    rw [e1, e2]; simp

lemma transfer {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (e : Fin n ≃ ι)
    (h : ConcaveOn ℝ (stdSimplex ℝ (Fin n)) gammaFun) :
    ConcaveOn ℝ (stdSimplex ℝ ι) gammaFun := by
  have hinv : ∀ r : ι → ℝ, gammaFun r = gammaFun (r ∘ e) := by
    intro r
    have := (localFun_embedding_invariant e.toEmbedding r
      (fun x hx => absurd ⟨e.symm x, by simp⟩ hx)).2.2.2.2
    simpa using this.symm
  have hmem : ∀ r ∈ stdSimplex ℝ ι, r ∘ e ∈ stdSimplex ℝ (Fin n) := by
    intro r hr
    exact ⟨fun i => hr.1 _, by rw [← hr.2]; exact Equiv.sum_comp e r⟩
  refine ⟨convex_stdSimplex ℝ ι, ?_⟩
  intro x hx y hy α β hα hβ hαβ
  rw [hinv x, hinv y, hinv (α • x + β • y)]
  have : (α • x + β • y) ∘ e = α • (x ∘ e) + β • (y ∘ e) := by
    funext i; simp
  rw [this]
  exact h.2 (hmem x hx) (hmem y hy) hα hβ hαβ

lemma main (k : ℕ) : ConcaveOn ℝ (stdSimplex ℝ (Fin (k + 1))) gammaFun := by
  induction k with
  | zero =>
    refine ⟨convex_stdSimplex ℝ (Fin 1), ?_⟩
    intro x hx y hy α β hα hβ hαβ
    have hone : ∀ z ∈ stdSimplex ℝ (Fin 1), z = fun _ => 1 := by
      intro z hz
      funext i
      have := hz.2
      simp only [Fin.sum_univ_one] at this
      rw [Subsingleton.elim i 0]; exact this
    have hxy : x = y := (hone x hx).trans (hone y hy).symm
    subst hxy
    have hxx : α • x + β • x = x := by rw [← add_smul, hαβ, one_smul]
    rw [hxx, smul_eq_mul, smul_eq_mul, ← add_mul, hαβ, one_mul]
  | succ k ih =>
    have hS := (local_bethe_nonnegative_concave (k + 2) (by omega)).2
    have hW : ∀ a ∈ (univ : Finset (Fin (k + 2))),
        ConcaveOn ℝ (stdSimplex ℝ (Fin (k + 2))) (fun q => weightedDeletion q a) :=
      fun a _ => wd_concave a (transfer (finSuccAboveEquiv a) ih)
    have hsum := concave_sum (convex_stdSimplex ℝ _) univ (fun a q => weightedDeletion q a) hW
    have hR := (hS.add hsum).smul (c := 1 / ((k + 2 : ℕ) : ℝ)) (by positivity)
    refine hR.congr fun q hq => ?_
    have hid := gamma_deletion_identity (k + 2) q hq
    have hd : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [← hid]
    field_simp

end GBx_CONC

theorem solution (d : ℕ) (hd : 1 ≤ d) :
    ConcaveOn ℝ (stdSimplex ℝ (Fin d)) gammaFun := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  exact GBx_CONC.main k
