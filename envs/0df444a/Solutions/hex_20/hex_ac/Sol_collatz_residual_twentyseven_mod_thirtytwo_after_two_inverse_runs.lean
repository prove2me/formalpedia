-- Prove2me | solution 1 for collatz_residual_twentyseven_mod_thirtytwo_after_two_inverse_runs
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-11-30T21:45:01.950987+00:00
-- url     : https://prove2.me/submissions/dd8994fc-0f09-40ec-b1e7-f202c3c5037a
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_47.hex_4a.Thm_collatz_three_inverse_runs_at_zero_precede_two_run_time_175
import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Theorems.hex_23.hex_02.Thm_collatz_inverse_run_chain_reach_and_height
import Theorems.hex_1e.hex_c5.Thm_collatz_all_27_mod_32_reaches_one_below_1358954496
import Theorems.hex_96.hex_4e.Thm_collatz_27_mod32_escaping_residual_after_three_inverse_runs
import Theorems.hex_1a.hex_aa.Thm_collatz_nonmerging_distinct_syracuse_prefix_drift_count
import Theorems.hex_27.hex_35.Thm_syracuse_coprime_to_six_reaches_one_below_1291845632
import Theorems.hex_9e.hex_e8.Thm_collatz_reaches_syracuse_iterate
import Theorems.hex_29.hex_fe.Thm_collatz_iterate_halving

import Theorems.hex_e1.hex_08.Thm_syracuse_periodic_ge_seven_eq_one
import Theorems.hex_f2.hex_73.Thm_collatz_cycle_gives_syracuse_cycle


private theorem collatz_reaches_one_of_small_dyadic_visit (n t e q : ℕ)
    (hq : 0 < q) (hlt : q < 1291845632) (ho : ¬ 2 ∣ q) (h3 : ¬ 3 ∣ q)
    (hvisit : collatzStep^[t] n = 2^e*q) : ∃ a : ℕ, collatzStep^[a] n = 1 := by
  obtain ⟨s, hs⟩ := syracuse_coprime_to_six_reaches_one_below_1291845632 q hq hlt ho h3
  obtain ⟨b, hb⟩ := collatz_reaches_syracuse_iterate q (by
    rintro ⟨u, hu⟩
    exact ho ⟨u, by omega⟩) s
  have hpow : 0 < (2:ℕ)^e := Nat.pow_pos (by decide : 0 < (2 : ℕ))
  have hhalf : collatzStep^[e] (2^e*q) = q := by
    rw [collatz_iterate_halving e (2^e*q) (dvd_mul_right _ _)]
    exact Nat.mul_div_cancel_left q hpow
  exact ⟨b+(e+t), by
    rw [Function.iterate_add_apply, Function.iterate_add_apply, hvisit, hhalf, hb, hs]⟩

private theorem positiveOrdinaryIterates (n : ℕ) (hn : 0 < n) (t : ℕ) :
    0 < collatzStep^[t] n := by
  induction t with
  | zero => exact hn
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp only [collatzStep, Nat.even_iff]
    split <;> omega

private theorem ordinaryOrbitInjectiveOfNoMerger (n : ℕ) (hn : 1 < n)
    (hmiss : ¬ ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k) :
    Function.Injective (fun t : ℕ => collatzStep^[t] n) := by
  have hDistinct : ∀ i j : ℕ, i < j → collatzStep^[i] n ≠ collatzStep^[j] n := by
    intro i j hij heq
    have hret : collatzStep^[j-i] (collatzStep^[i] n) = collatzStep^[i] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ j)]
      exact heq.symm
    obtain ⟨z, r, t, hz, hr, hcyc, hvisit⟩ := collatz_cycle_gives_syracuse_cycle
      _ (j-i) (positiveOrdinaryIterates n (by omega) i) (by omega) hret
    have hcyc' : syracuseStep^[r*7] z = z := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hcyc 7
    have hone := syracuse_periodic_ge_seven_eq_one z (r*7) hz (by omega) hcyc'
    apply hmiss
    refine ⟨1, t+i, 0, by decide, hn, ?_⟩
    rw [Function.iterate_add_apply, hvisit, hone]
    rfl
  intro i j heq
  rcases lt_trichotomy i j with hlt | h | hgt
  · exact False.elim (hDistinct i j hlt heq)
  · exact h
  · exact False.elim (hDistinct j i hgt heq.symm)

private theorem injectiveNatOrbitEscapes (f : ℕ → ℕ) (hf : Function.Injective f) :
    ∀ H : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → H < f t := by
  have hstage : ∀ b : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → b ≤ f t := by
    intro b
    induction b with
    | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
    | succ b ih =>
      obtain ⟨T, hT⟩ := ih
      by_cases hhit : ∃ u : ℕ, f u = b
      · obtain ⟨u, hu⟩ := hhit
        refine ⟨T+u+1, ?_⟩
        intro t ht
        have hb := hT t (by omega)
        have hneq : f t ≠ b := by
          intro heq
          have := hf (heq.trans hu.symm)
          omega
        omega
      · refine ⟨T, ?_⟩
        intro t ht
        have hb := hT t ht
        have hneq : f t ≠ b := fun heq => hhit ⟨t, heq⟩
        omega
  intro H
  exact hstage (H+1)

private theorem threeRunPowerBound (v k n d : ℕ) (hd : 0 < d) (hmax : d ≤ 3)
    (hn : 1 < n) (hk : k < n) (h : v^(29^d) ≤ (k+1)^(46^d)) : v < n^(d+1) := by
  have hExp : 46^d < (d+1)*29^d := by
    rcases (show d=1 ∨ d=2 ∨ d=3 by omega) with rfl | rfl | rfl <;> decide
  have hlt : v^(29^d) < (n^(d+1))^(29^d) := calc
    v^(29^d) ≤ (k+1)^(46^d) := h
    _ ≤ n^(46^d) := Nat.pow_le_pow_left (by omega) _
    _ < n^((d+1)*29^d) := Nat.pow_lt_pow_right hn hExp
    _ = _ := pow_mul _ _ _
  by_contra! hneg
  exact (Nat.not_le_of_lt hlt) (Nat.pow_le_pow_left hneg _)

private theorem threeRunSearchBounds (x e h q : ℕ → ℕ) (n : ℕ) (hn : 1 < n)
    (hk : x 3 < n)
    (hchain : ∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
      x (i+1)+1 = 2^(h i)*q i) :
    ∀ i < 3, 2^(e i)*x i+1 < n^((3-i)+1) := by
  have hBounds := (collatz_inverse_run_chain_reach_and_height 3 29 46 x e h q (by decide) (by decide) hchain).2
  intro i hi
  exact threeRunPowerBound _ _ _ _ (by omega) (by omega) hn hk (hBounds i hi)


private theorem syracuseInjectiveOfNoMerger (n : ℕ) (hn : 1 < n) (ho : ¬ Even n)
    (hno : ¬ ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k) :
    Function.Injective (fun i : ℕ => syracuseStep^[i] n) := by
  have hDistinct : ∀ i j : ℕ, i < j → syracuseStep^[i] n ≠ syracuseStep^[j] n := by
    intro i j hij heq
    obtain ⟨b, hb⟩ := collatz_reaches_syracuse_iterate n ho i
    have hz : 0 < syracuseStep^[i] n := hb ▸ positiveOrdinaryIterates n (by omega) b
    have hret : syracuseStep^[j-i] (syracuseStep^[i] n) = syracuseStep^[i] n := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : i ≤ j)]
      exact heq.symm
    have h7 : syracuseStep^[(j-i)*7] (syracuseStep^[i] n) = syracuseStep^[i] n := by
      rw [Function.iterate_mul]
      exact Function.iterate_fixed hret 7
    have hone := syracuse_periodic_ge_seven_eq_one (syracuseStep^[i] n) ((j-i)*7) hz (by omega) h7
    exact hno ⟨1, b, 0, by decide, hn, hb.trans hone⟩
  intro i j heq
  rcases lt_trichotomy i j with hlt | heq' | hgt
  · exact False.elim (hDistinct i j hlt heq)
  · exact heq'
  · exact False.elim (hDistinct j i hgt heq.symm)

private theorem syracuseWindowInjOnOfNoMerger (n : ℕ) (hn : 1 < n) (ho : ¬ Even n)
    (hno : ¬ ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k) :
    ∀ s L : ℕ, Set.InjOn (fun i : ℕ => syracuseStep^[i] (syracuseStep^[s+1] n))
      {i | i<L} := by
  intro s L i _ j _ heq
  change syracuseStep^[i] (syracuseStep^[s+1] n) = syracuseStep^[j] (syracuseStep^[s+1] n) at heq
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply] at heq
  have hoff := syracuseInjectiveOfNoMerger n hn ho hno heq
  omega


private theorem threeRunWindow (n T : ℕ) (hn : 1 < n)
    (hT : ∀ t, T ≤ t → n^4 < collatzStep^[t] n) :
    (∃ t : ℕ, ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧ (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i)) ↔ (∃ t : ℕ, t < T ∧ ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧
      (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i) ∧
      (∀ i < 3, 2^(e i)*x i+1 < n^((3-i)+1))) := by
  constructor
  · rintro ⟨t,x,e,h,q,hx,hpos,hlt,hcert⟩
    have hbounds := threeRunSearchBounds x e h q n hn hlt hcert
    have hstart := hbounds 0 (by decide)
    have hp : 0 < 2^(e 0) := Nat.pow_pos (by decide)
    have he := Nat.le_mul_of_pos_left (x 0) hp
    have hsmall : collatzStep^[t] n < n^4 := by simpa only [hx] using
      (show x 0 < n^4 by change 2^(e 0)*x 0+1 < n^4 at hstart; omega)
    have ht : t < T := by
      by_contra! hgt
      exact (Nat.not_lt_of_ge (Nat.le_of_lt (hT t hgt))) hsmall
    exact ⟨t,ht,x,e,h,q,hx,hpos,hlt,hcert,hbounds⟩
  · rintro ⟨t,_,x,e,h,q,hx,hpos,hlt,hcert,_⟩
    exact ⟨t,x,e,h,q,hx,hpos,hlt,hcert⟩


theorem solution (n : ℕ)
    (hlarge : 2310000 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1)
    (_hmiss : ¬ (∃ t e h d : ℕ,
      let y := collatzStep^[t] n
      let z := 2^e*y+1
      let x := 2^h*(z/3^h)-1
      let w := 2^d*x+1
      let r := w.factorization 3
      3^h ∣ z ∧ 2^r*(w/3^r)-1<n)) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by
  classical
  by_cases hquick : n % 17006112 = 1823131
  · let j := n / 17006112
    have hn : n = 17006112*j+1823131 := by dsimp [j]; omega
    have hr := collatz_three_inverse_runs_at_zero_precede_two_run_time_175.1 j
    exact ⟨16777216*j+1798591, 0, 31, by omega, by omega, hn.trans hr.symm⟩
  by_contra hno
  have hmin : 1 < n := by omega
  have hodd : ¬ Even n := by simp only [Nat.even_iff]; omega
  have hbig : 1358954496 ≤ n := by
    by_contra! hsmall
    obtain ⟨i, hi⟩ := collatz_all_27_mod_32_reaches_one_below_1358954496 n hclass hsmall
    exact hno ⟨1,i,0,by decide,hmin,by simpa using hi⟩
  have hfloor : ∀ t e q : ℕ, 0 < q → ¬ 2 ∣ q → ¬ 3 ∣ q →
      collatzStep^[t] n = 2^e*q → 1291845632 ≤ q := by
    intro t e q hq h2 h3 hhit
    by_contra! hlow
    obtain ⟨i, hi⟩ := collatz_reaches_one_of_small_dyadic_visit n t e q hq hlow h2 h3 hhit
    exact hno ⟨1,i,0,by decide,hmin,by simpa using hi⟩
  have hescape := injectiveNatOrbitEscapes _ (ordinaryOrbitInjectiveOfNoMerger n hmin hno)
  obtain ⟨T,hT⟩ := hescape (n^4)
  have hglobal : ¬ (∃ t : ℕ, ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧ (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i)) := by
    rintro ⟨t,x,e,h,q,hx,hpos,hlt,hcert⟩
    have hpath := (collatz_inverse_run_chain_reach_and_height 3 1 2 x e h q
      (by decide) (by decide) hcert).1
    exact hno ⟨x 3,t,_,hpos,hlt,hx.symm.trans hpath.symm⟩
  have hfinite := (threeRunWindow n T hmin hT).not.mp hglobal
  apply hno
  apply collatz_27_mod32_escaping_residual_after_three_inverse_runs n T hbig hclass hmod9
    hpreimage h81 h9216 havoid hescape hfloor hT hfinite
  intro s L hL
  apply collatz_nonmerging_distinct_syracuse_prefix_drift_count n s L (by omega) hodd hno hL
  exact syracuseWindowInjOnOfNoMerger n hmin hodd hno s L

