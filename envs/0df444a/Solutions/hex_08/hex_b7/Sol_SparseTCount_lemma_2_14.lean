-- Prove2me | solution 1 for SparseTCount.lemma_2_14
-- status  : ACCEPTED   (prove)
-- author  : @Zehao Jin
-- created : 2026-12-08T18:45:37.204506+00:00
-- url     : https://prove2.me/submissions/ba187c52-8d8e-4edd-b4fa-595db158d032

import Mathlib

open Finset

namespace SparseTCountAux

variable {s q : ℕ}

/-- Positions where two words agree. -/
def agree (f g : Fin s → Fin q) : Finset (Fin s) := univ.filter (fun i => f i = g i)

lemma agree_comm (f g : Fin s → Fin q) : agree f g = agree g f := by
  ext i; simp [agree, eq_comm]

/-- Words that agree with `f` in more than half of the positions. -/
def ball (f : Fin s → Fin q) : Finset (Fin s → Fin q) :=
  univ.filter (fun g => s < 2 * (agree f g).card)

lemma ball_card_le (hq : 1 ≤ q) (f : Fin s → Fin q) : (ball f).card ≤ 2 ^ s * q ^ (s / 2) := by
  classical
  let I := (univ : Finset (Fin s)).powerset.filter (fun A => s < 2 * A.card)
  let t : Finset (Fin s) → Fin s → Finset (Fin q) := fun A i => if i ∈ A then {f i} else univ
  have hsub : ball f ⊆ I.biUnion (fun A => Fintype.piFinset (t A)) := by
    intro g hg
    simp only [ball, mem_filter, mem_univ, true_and] at hg
    rw [mem_biUnion]
    refine ⟨agree f g, ?_, ?_⟩
    · simp [I, hg]
    · rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i ∈ agree f g
      · simp only [agree, mem_filter, mem_univ, true_and] at hi
        simp [t, agree, hi]
      · simp [t, hi]
  have hcard : ∀ A ∈ I, (Fintype.piFinset (t A)).card ≤ q ^ (s / 2) := by
    intro A hA
    simp only [I, mem_filter, mem_powerset] at hA
    rw [Fintype.card_piFinset]
    have h1 : ∀ i, (t A i).card = if i ∈ A then 1 else q := by
      intro i; by_cases hi : i ∈ A <;> simp [t, hi]
    simp only [h1]
    rw [Finset.prod_ite]
    simp only [prod_const_one, one_mul, prod_const]
    have h2 : (univ.filter (fun i => i ∉ A)).card = s - A.card := by
      rw [Finset.filter_not, Finset.card_sdiff]
      simp
    rw [h2]
    apply pow_le_pow_right₀ hq
    have : A.card ≤ s := by
      have := card_le_univ A; simpa using this
    omega
  calc (ball f).card ≤ (I.biUnion (fun A => Fintype.piFinset (t A))).card := card_le_card hsub
    _ ≤ ∑ A ∈ I, (Fintype.piFinset (t A)).card := card_biUnion_le
    _ ≤ I.card * q ^ (s / 2) := by
        have := sum_le_card_nsmul I _ _ hcard
        simpa using this
    _ ≤ 2 ^ s * q ^ (s / 2) := by
        apply Nat.mul_le_mul_right
        calc I.card ≤ (univ : Finset (Fin s)).powerset.card := card_filter_le _ _
          _ = 2 ^ s := by simp

lemma mem_ball_self (hs : 1 ≤ s) (f : Fin s → Fin q) : f ∈ ball f := by
  unfold ball
  rw [mem_filter]
  refine ⟨mem_univ _, ?_⟩
  have : agree f f = univ := by ext i; simp [agree]
  rw [this, card_univ, Fintype.card_fin]
  omega

/-- A code with pairwise agreement at most `s/2`. -/
def Good (C : Finset (Fin s → Fin q)) : Prop :=
  ∀ f ∈ C, ∀ g ∈ C, f ≠ g → 2 * (agree f g).card ≤ s

lemma exists_code (hs : 1 ≤ s) (hq : 1 ≤ q) :
    ∃ C : Finset (Fin s → Fin q), Good C ∧ q ^ s ≤ C.card * (2 ^ s * q ^ (s / 2)) := by
  classical
  obtain ⟨C, hC⟩ := (univ.powerset.filter (fun C : Finset (Fin s → Fin q) => Good C)).exists_maximal
    ⟨∅, by simp [Good]⟩
  obtain ⟨hCmem, hCmax⟩ := hC
  simp only [mem_filter, mem_powerset] at hCmem
  have hgood : Good C := hCmem.2
  refine ⟨C, hgood, ?_⟩
  have hcover : (univ : Finset (Fin s → Fin q)) ⊆ C.biUnion ball := by
    intro f _
    by_contra hf
    rw [mem_biUnion] at hf
    push Not at hf
    have hfC : f ∉ C := by
      intro hfC
      apply hf f hfC
      exact mem_ball_self hs f
    have hins : insert f C ∈ univ.powerset.filter (fun C : Finset (Fin s → Fin q) => Good C) := by
      simp only [mem_filter, mem_powerset, subset_univ, true_and]
      intro x hx y hy hxy
      rw [mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · have := hf y hy
        simp only [ball, mem_filter, mem_univ, true_and, not_lt] at this
        rw [agree_comm]; exact this
      · have := hf x hx
        simp only [ball, mem_filter, mem_univ, true_and, not_lt] at this
        exact this
      · exact hgood x hx y hy hxy
    have := hCmax hins (subset_insert f C)
    exact hfC (this (mem_insert_self f C))
  calc q ^ s = (univ : Finset (Fin s → Fin q)).card := by simp
    _ ≤ (C.biUnion ball).card := card_le_card hcover
    _ ≤ ∑ c ∈ C, (ball c).card := card_biUnion_le
    _ ≤ C.card * (2 ^ s * q ^ (s / 2)) := by
        have := sum_le_card_nsmul C _ _ (fun c _ => ball_card_le hq c)
        simpa using this

/-- The final numerical estimate. -/
lemma final_ineq (s q M N : ℕ) (hs : 1 ≤ s) (hq : 64 ≤ q) (hN : 0 < N) (hNq : N < s * (q + 1))
    (hM : q ^ s ≤ M * (2 ^ s * q ^ (s / 2))) :
    (1 / 4 : ℝ) * s * Real.logb 2 ((N : ℝ) / s) ≤ Real.logb 2 M := by
  have hMpos : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hM; omega
    · exact h
  have hqR : (64 : ℝ) ≤ q := by exact_mod_cast hq
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hMR : (0 : ℝ) < M := by exact_mod_cast hMpos
  have hMR' : ((q : ℝ)) ^ s ≤ M * (2 ^ s * (q : ℝ) ^ (s / 2)) := by exact_mod_cast hM
  have hlog := Real.log_le_log (by positivity) hMR'
  rw [Real.log_mul hMR.ne' (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  have hhalf : ((s / 2 : ℕ) : ℝ) ≤ (s : ℝ) / 2 := Nat.cast_div_le
  have hL : Real.log 64 ≤ Real.log q := Real.log_le_log (by norm_num) hqR
  have h64 : Real.log 64 = 6 * Real.log 2 := by
    rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNs : (N : ℝ) / s ≤ 2 * q := by
    rw [div_le_iff₀ (by linarith)]
    have : (N : ℝ) < s * (q + 1) := by exact_mod_cast hNq
    nlinarith
  have hNs0 : 0 < (N : ℝ) / s := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have hlogN : Real.log ((N : ℝ) / s) ≤ Real.log 2 + Real.log q := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log hNs0 hNs
  have hLq : 0 ≤ Real.log q := by linarith
  have key : (1 / 4 : ℝ) * s * Real.log ((N : ℝ) / s) ≤ Real.log M := by
    have e1 : ((s / 2 : ℕ) : ℝ) * Real.log q ≤ (s : ℝ) / 2 * Real.log q :=
      mul_le_mul_of_nonneg_right hhalf hLq
    have e2 : (1 / 4 : ℝ) * s * Real.log ((N : ℝ) / s) ≤ (1 / 4 : ℝ) * s * (Real.log 2 + Real.log q) := by
      apply mul_le_mul_of_nonneg_left hlogN; positivity
    nlinarith
  unfold Real.logb
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hl2]
  exact key

/-- Embedding of the grid `Fin s × Fin q` into `Fin N`. -/
def emb {N : ℕ} (h : s * q ≤ N) (x : Fin s × Fin q) : Fin N :=
  Fin.castLE h (finProdFinEquiv x)

lemma emb_injective {N : ℕ} (h : s * q ≤ N) : Function.Injective (emb (s := s) (q := q) h) :=
  (Fin.castLE_injective h).comp finProdFinEquiv.injective

/-- The `s`-set attached to a word: its graph inside the grid. -/
def toSet {N : ℕ} (h : s * q ≤ N) (f : Fin s → Fin q) : Finset (Fin N) :=
  univ.image (fun i => emb h (i, f i))

lemma card_toSet {N : ℕ} (h : s * q ≤ N) (f : Fin s → Fin q) : (toSet h f).card = s := by
  unfold toSet
  rw [card_image_of_injective, card_univ, Fintype.card_fin]
  intro i j hij
  have := emb_injective h hij
  simpa using congrArg Prod.fst this

lemma card_inter_toSet {N : ℕ} (h : s * q ≤ N) (f g : Fin s → Fin q) :
    (toSet h f ∩ toSet h g).card ≤ (agree f g).card := by
  have hsub : toSet h f ∩ toSet h g ⊆ (agree f g).image (fun i => emb h (i, f i)) := by
    intro x hx
    simp only [toSet, mem_inter, mem_image, mem_univ, true_and] at hx
    obtain ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩ := hx
    have := emb_injective h hj
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl, hji⟩ := this
    rw [mem_image]
    exact ⟨j, by simp [agree, hji], rfl⟩
  exact (card_le_card hsub).trans card_image_le

lemma toSet_injective {N : ℕ} (h : s * q ≤ N) : Function.Injective (toSet (s := s) (q := q) h) := by
  intro f g hfg
  funext i
  have hi : emb h (i, f i) ∈ toSet h g := by
    rw [← hfg]; simp [toSet]
  simp only [toSet, mem_image, mem_univ, true_and] at hi
  obtain ⟨j, hj⟩ := hi
  have := emb_injective h hj
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, hji⟩ := this
  exact hji.symm

end SparseTCountAux

open SparseTCountAux in
theorem solution :
    ∃ K : ℝ, 2 < K ∧ ∃ c : ℝ, 0 < c ∧
      ∀ N s : ℕ, 1 ≤ s → (s : ℝ) ≤ N / K →
        ∃ ℱ : Finset (Finset (Fin N)),
          (∀ S ∈ ℱ, S.card = s) ∧
          (∀ S ∈ ℱ, ∀ S' ∈ ℱ, S ≠ S' → ((S ∩ S').card : ℝ) ≤ s / 2) ∧
          c * s * Real.logb 2 ((N : ℝ) / s) ≤ Real.logb 2 ℱ.card := by
  refine ⟨64, by norm_num, 1 / 4, by norm_num, ?_⟩
  intro N s hs hsN
  have h64 : 64 * s ≤ N := by
    have : (64 : ℝ) * s ≤ N := by
      rw [le_div_iff₀ (by norm_num)] at hsN; linarith
    exact_mod_cast this
  have hq64 : 64 ≤ N / s := (Nat.le_div_iff_mul_le hs).2 (by linarith)
  have hsq : s * (N / s) ≤ N := Nat.mul_div_le N s
  have hNq : N < s * (N / s + 1) := Nat.lt_mul_div_succ N hs
  obtain ⟨C, hgood, hcount⟩ := exists_code (s := s) (q := N / s) hs (by omega)
  refine ⟨C.image (toSet hsq), ?_, ?_, ?_⟩
  · intro S hS
    rw [mem_image] at hS
    obtain ⟨f, _, rfl⟩ := hS
    exact card_toSet hsq f
  · intro S hS S' hS' hne
    rw [mem_image] at hS hS'
    obtain ⟨f, hf, rfl⟩ := hS
    obtain ⟨g, hg, rfl⟩ := hS'
    have hfg : f ≠ g := by rintro rfl; exact hne rfl
    have h1 := card_inter_toSet hsq f g
    have h2 := hgood f hf g hg hfg
    have : 2 * (toSet hsq f ∩ toSet hsq g).card ≤ s := by omega
    have : (2 : ℝ) * (toSet hsq f ∩ toSet hsq g).card ≤ s := by exact_mod_cast this
    linarith
  · rw [card_image_of_injective _ (toSet_injective hsq)]
    exact final_ineq s (N / s) C.card N hs hq64 (by omega) hNq hcount
