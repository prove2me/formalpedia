-- Prove2me | solution 1 for LinMatroidSecretary.Online.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:00:39.623247+00:00
-- url     : https://prove2.me/submissions/2c139a9e-1e85-4a1d-bc74-30dc29126b9e

import Theorems.hex_ef.hex_7d.Thm_LinMatroidSecretary_Online_lemma_3
import Theorems.hex_c0.hex_4a.Thm_LinMatroidSecretary_Online_sel_formula
import Theorems.hex_db.hex_d2.Thm_LinMatroidSecretary_Online_eq_5_harmonic_bound
import Theorems.hex_20.hex_fa.Thm_LinMatroidSecretary_Online_prob_facts
import Theorems.hex_ed.hex_d1.Thm_LinMatroidSecretary_Online_opt_facts

open LinMatroidSecretary.Online

universe u

namespace T1Aux

/-- Accept every arriving element whose vector is nonzero. -/
noncomputable def piNZ (n d : ℕ) (F : Type*) [Field F] : Policy n d F where
  accept t vs _ _ := by
    classical
    exact if vs (Fin.last t) = 0 then 0 else 1

lemma piNZ_valid (n d : ℕ) (F : Type*) [Field F] : (piNZ n d F).Valid := by
  intro t vs cmp b
  unfold piNZ
  dsimp only
  split_ifs <;> norm_num

lemma runProb_nonneg {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (π : Policy n d F) (hπ : π.Valid) (v : R → Fin d → F) (σ : Fin n ≃ R) (b : Fin n → Bool) :
    0 ≤ runProb π v σ b := by
  unfold runProb
  apply Finset.prod_nonneg
  intro t _
  have h := hπ t.val (obsVecs v σ t) (obsCmp σ t) (pastDec b t)
  unfold acceptProb
  split_ifs <;> linarith [h.1, h.2]

lemma prob_nonneg {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (π : Policy n d F) (hπ : π.Valid) (v : R → Fin d → F)
    (A : (Fin n ≃ R) → (Fin n → Bool) → Prop) : 0 ≤ prob π v A := by
  classical
  unfold prob
  apply mul_nonneg (by positivity)
  apply Finset.sum_nonneg; intro σ _
  apply Finset.sum_nonneg; intro b _
  split_ifs
  · exact runProb_nonneg π hπ v σ b
  · exact le_refl 0

lemma expWeight_eq {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (π : Policy n d F) (v : R → Fin d → F) (w : R → ℝ) :
    expWeight π v w = ∑ e, w e * selProb π v e := by
  classical
  unfold expWeight selProb prob
  have hterm : ∀ σ b, runProb π v σ b * ∑ e ∈ alg σ b, w e =
      ∑ e, w e * (if e ∈ alg σ b then runProb π v σ b else 0) := by
    intro σ b
    rw [Finset.mul_sum]
    have : alg σ b = Finset.univ.filter (fun e => e ∈ alg σ b) := by ext; simp
    rw [this, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs <;> ring
  simp_rw [hterm]
  simp_rw [Finset.mul_sum]
  refine (Finset.sum_congr rfl fun σ _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun σ _ =>
    Finset.sum_congr rfl fun b _ => ?_
  ring

/-- From the per-element guarantee to the weight guarantee. -/
lemma weight_of_sel {F : Type*} [Field F] {d n : ℕ} {R : Type*} [Fintype R] [LinearOrder R]
    (π : Policy n d F) (hπ : π.Valid) (v : R → Fin d → F)
    (hsel : ∀ e ∈ OPT F v Finset.univ, Real.exp (-1) ≤ selProb π v e)
    (w : R → ℝ) (hw : ∀ r, 0 ≤ w r) :
    (∑ e ∈ OPT F v Finset.univ, w e) * Real.exp (-1) ≤ expWeight π v w := by
  classical
  rw [expWeight_eq, Finset.sum_mul]
  calc ∑ e ∈ OPT F v Finset.univ, w e * Real.exp (-1)
      ≤ ∑ e ∈ OPT F v Finset.univ, w e * selProb π v e :=
        Finset.sum_le_sum fun e he => mul_le_mul_of_nonneg_left (hsel e he) (hw e)
    _ ≤ ∑ e, w e * selProb π v e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun e _ _ => mul_nonneg (hw e) (prob_nonneg π hπ v _))

lemma exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h := Real.add_one_le_exp (1 : ℝ)
  rw [Real.exp_neg]
  rw [div_eq_mul_inv, one_mul]
  apply inv_anti₀ (by norm_num)
  linarith

/-- The case `n ≥ 2`: Algorithm 1 with a good sample size. -/
lemma good_k (n : ℕ) (hn : 2 ≤ n) : ∃ k, 1 ≤ k ∧ k < n ∧
    Real.exp (-1) ≤ (1 / (n : ℝ)) * ∑ i ∈ Finset.Icc (k + 1) n, (k : ℝ) / ((i : ℝ) - 1) := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · have hn2 : n = 2 := by omega
    subst hn2
    refine ⟨1, le_refl _, by norm_num, ?_⟩
    have : (Finset.Icc (1 + 1) 2 : Finset ℕ) = {2} := by decide
    rw [this, Finset.sum_singleton]
    norm_num
    exact exp_neg_one_le_half
  · set k := ⌊(n : ℝ) / Real.exp 1⌋₊ with hk
    have H := eq_5_harmonic_bound.{0, 0} n h3 k hk
    obtain ⟨h1, -, -, -, -, h6, -⟩ := H
    have hk1 : 1 ≤ k := by
      rw [hk, Nat.one_le_floor_iff]
      rw [one_le_div (Real.exp_pos 1)]
      have := Real.exp_one_lt_d9
      have : (3 : ℝ) ≤ n := by exact_mod_cast h3
      linarith
    have hkn : k < n := by
      have hle : (k : ℝ) ≤ (n : ℝ) / Real.exp 1 := Nat.floor_le (by positivity)
      have he : (1 : ℝ) < Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have : (n : ℝ) / Real.exp 1 < n := by
        rw [div_lt_iff₀ (Real.exp_pos 1)]; nlinarith
      exact_mod_cast (lt_of_le_of_lt hle this)
    refine ⟨k, hk1, hkn, ?_⟩
    rw [h1, Real.exp_neg, ← one_div]
    exact h6

end T1Aux

open T1Aux in
theorem solution (F : Type*) [Field F] [Fintype F] (d n : ℕ) :
    ∃ π : Policy n d F, π.Valid ∧
      ∀ (R : Type u) [Fintype R] [LinearOrder R], Fintype.card R = n →
      ∀ v : R → Fin d → F,
        (∀ (σ : Fin n ≃ R) (b : Fin n → Bool), 0 < runProb π v σ b →
          LinearIndepOn F v (alg σ b : Set R)) ∧
        (∀ e ∈ OPT F v Finset.univ, Real.exp (-1) ≤ selProb π v e) ∧
        (∀ w : R → ℝ, (∀ r, 0 ≤ w r) → (∀ r q, r < q → w r ≤ w q) →
          (∑ e ∈ OPT F v Finset.univ, w e) * Real.exp (-1) ≤ expWeight π v w) := by
  classical
  rcases Nat.lt_or_ge n 2 with hn | hn
  · -- n ≤ 1: accept every nonzero vector
    refine ⟨piNZ n d F, piNZ_valid n d F, ?_⟩
    intro R _ _ hR v
    have hsel : ∀ e ∈ OPT F v Finset.univ, Real.exp (-1) ≤ selProb (piNZ n d F) v e := by
      intro e he
      have hn1 : n = 1 := by
        have : 0 < Fintype.card R := Fintype.card_pos_iff.2 ⟨e⟩
        omega
      subst hn1
      have hve : v e ≠ 0 := by
        have h := ((opt_facts (F := F) v).2.2.1 Finset.univ e).1 he
        intro h0
        exact h.2 (h0 ▸ Submodule.zero_mem _)
      obtain ⟨-, h2, -, h4, -⟩ := prob_facts hR (piNZ 1 d F) v
      have t0 : Fin 1 := 0
      have hev : selProb (piNZ 1 d F) v e =
          prob (piNZ 1 d F) v (fun σ b => σ 0 = e ∧ b 0 = true) := by
        unfold selProb prob
        congr 1
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun b _ => ?_
        have hiff : e ∈ alg σ b ↔ (σ 0 = e ∧ b 0 = true) := by
          unfold alg
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨t, ht, rfl⟩
            have : t = 0 := Subsingleton.elim _ _
            subst this; exact ⟨rfl, ht⟩
          · rintro ⟨h1, h2⟩; exact ⟨0, h2, h1⟩
        by_cases h : σ 0 = e ∧ b 0 = true
        · rw [if_pos (hiff.2 h), if_pos h]
        · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]
      have hA := (h4 0 (fun σ _ => σ 0 = e) (fun _ _ _ _ => Iff.rfl) 1 (by
        intro σ b hσ
        unfold acceptProb piNZ obsVecs
        dsimp only
        rw [if_neg]
        convert hve using 2
        rw [← hσ]; rfl)).1
      rw [hev, hA, h2 0 e]
      rw [one_mul, Nat.cast_one, div_one]
      rw [Real.exp_neg]
      apply inv_le_one_of_one_le₀
      have := Real.add_one_le_exp (1 : ℝ); linarith
    refine ⟨?_, hsel, fun w hw _ => weight_of_sel _ (piNZ_valid n d F) v hsel w hw⟩
    intro σ b hpos
    rcases Nat.lt_or_ge n 1 with h0 | h1
    · have : n = 0 := by omega
      subst this
      have : alg σ b = ∅ := by
        unfold alg; ext x; simp only [Finset.mem_image, Finset.notMem_empty, iff_false]
        rintro ⟨t, _, _⟩; exact t.elim0
      rw [this, Finset.coe_empty]
      exact linearIndepOn_empty F v
    · have hn1 : n = 1 := by omega
      subst hn1
      by_cases hb : b 0 = true
      · have halg : alg σ b = {σ 0} := by
          unfold alg; ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          constructor
          · rintro ⟨t, _, rfl⟩
            have : t = 0 := Subsingleton.elim _ _
            subst this; rfl
          · rintro rfl; exact ⟨0, hb, rfl⟩
        rw [halg, Finset.coe_singleton]
        rw [linearIndepOn_singleton_iff]
        intro h0
        have : runProb (piNZ 1 d F) v σ b = 0 := by
          unfold runProb
          rw [Fin.prod_univ_one]
          have h00 : (0 : Fin 1) = 0 := rfl
          unfold acceptProb piNZ obsVecs
          dsimp only
          simp only [hb, if_true]
          rw [if_pos]
          convert h0 using 2
          rfl
        linarith
      · have halg : alg σ b = ∅ := by
          unfold alg; ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨t, ht, _⟩
          have : t = 0 := Subsingleton.elim _ _
          subst this; exact hb ht
        rw [halg, Finset.coe_empty]
        exact linearIndepOn_empty F v
  · obtain ⟨k, hk1, hkn, hgood⟩ := good_k n hn
    have H := fun (R : Type u) [Fintype R] [LinearOrder R] (hR : Fintype.card R = n)
      (v : R → Fin d → F) => lemma_3 F d n k hk1 hkn hR v (alg1 k) rfl
    refine ⟨alg1 k, ?_, ?_⟩
    · -- validity does not depend on the instance; use the empty-free instance `Fin n`
      exact (H (ULift.{u} (Fin n)) (by simp) (fun _ => 0)).1
    intro R _ _ hR v
    obtain ⟨hval, hind, -⟩ := H R hR v
    have hsel : ∀ e ∈ OPT F v Finset.univ, Real.exp (-1) ≤ selProb (alg1 (n := n) k) v e := by
      intro e he
      rw [sel_formula F d n k hk1 hkn hR v e he]
      exact hgood
    exact ⟨hind, hsel, fun w hw _ => weight_of_sel _ hval v hsel w hw⟩
