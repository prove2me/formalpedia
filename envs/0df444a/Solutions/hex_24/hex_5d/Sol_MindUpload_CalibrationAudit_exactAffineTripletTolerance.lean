-- Prove2me | solution 1 for MindUpload.CalibrationAudit.exactAffineTripletTolerance
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T22:01:47.868997+00:00
-- url     : https://prove2.me/submissions/88691bd0-2c16-4a15-8c16-8971d4d15d3d

import Mathlib.Data.Real.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.Convex.Radon
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

theorem solution (n : ℕ) (x y : Fin n → ℝ)
    (hx : StrictMono x) (ε : ℝ) (he : 0 ≤ ε) :
    (∃ g o : ℝ, ∀ i, |g * x i + o - y i| ≤ ε) ↔
    (∀ i j k : Fin n, i < j → j < k →
      |(x k - x i) * y j - (x k - x j) * y i - (x j - x i) * y k|
        ≤ 2 * ε * (x k - x i)) := by
  constructor
  · -- Forward: the triple expression is a fixed linear combination of the errors.
    rintro ⟨g, o, h⟩ i j k hij hjk
    have hxij : x i < x j := hx hij
    have hxjk : x j < x k := hx hjk
    have hxik : x i < x k := hx (hij.trans hjk)
    have hE : (x k - x i) * y j - (x k - x j) * y i - (x j - x i) * y k
        = (x k - x j) * (g * x i + o - y i)
          - (x k - x i) * (g * x j + o - y j)
          + (x j - x i) * (g * x k + o - y k) := by ring
    have hb1 : |(x k - x j) * (g * x i + o - y i)| ≤ (x k - x j) * ε := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x k - x j)]
      exact mul_le_mul_of_nonneg_left (h i) (by linarith)
    have hb2 : |(x k - x i) * (g * x j + o - y j)| ≤ (x k - x i) * ε := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x k - x i)]
      exact mul_le_mul_of_nonneg_left (h j) (by linarith)
    have hb3 : |(x j - x i) * (g * x k + o - y k)| ≤ (x j - x i) * ε := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ x j - x i)]
      exact mul_le_mul_of_nonneg_left (h k) (by linarith)
    rw [hE]
    calc |(x k - x j) * (g * x i + o - y i)
            - (x k - x i) * (g * x j + o - y j)
            + (x j - x i) * (g * x k + o - y k)|
        ≤ |(x k - x j) * (g * x i + o - y i)|
            + |(x k - x i) * (g * x j + o - y j)|
            + |(x j - x i) * (g * x k + o - y k)| := by
          refine le_trans (abs_add_le _ _) ?_
          exact add_le_add (abs_sub _ _) (le_refl _)
      _ ≤ (x k - x j) * ε + (x k - x i) * ε + (x j - x i) * ε :=
          add_le_add (add_le_add hb1 hb2) hb3
      _ = 2 * ε * (x k - x i) := by ring
  · -- Reverse: apply Helly's theorem to the strips in the (g, o) plane.
    intro htri
    set S : Fin n → Set (ℝ × ℝ) :=
      fun i => {p | |p.1 * x i + p.2 - y i| ≤ ε} with hS
    have hconv : ∀ i ∈ Finset.univ, Convex ℝ (S i) := by
      intro i _ a ha b hb u v hu hv huv
      have ha' : |a.1 * x i + a.2 - y i| ≤ ε := ha
      have hb' : |b.1 * x i + b.2 - y i| ≤ ε := hb
      show |(u * a.1 + v * b.1) * x i + (u * a.2 + v * b.2) - y i| ≤ ε
      have hy : y i = u * y i + v * y i := by rw [← add_mul, huv, one_mul]
      have heq : (u * a.1 + v * b.1) * x i + (u * a.2 + v * b.2) - y i
          = u * (a.1 * x i + a.2 - y i) + v * (b.1 * x i + b.2 - y i) := by
        linear_combination -hy
      rw [heq]
      calc |u * (a.1 * x i + a.2 - y i) + v * (b.1 * x i + b.2 - y i)|
          ≤ |u * (a.1 * x i + a.2 - y i)| + |v * (b.1 * x i + b.2 - y i)| :=
            abs_add_le _ _
        _ = u * |a.1 * x i + a.2 - y i| + v * |b.1 * x i + b.2 - y i| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
        _ ≤ u * ε + v * ε :=
            add_le_add (mul_le_mul_of_nonneg_left ha' hu)
              (mul_le_mul_of_nonneg_left hb' hv)
        _ = ε := by rw [← add_mul, huv, one_mul]
    -- One strip is nonempty.
    have h1 : ∀ i : Fin n, ∃ p : ℝ × ℝ, p ∈ S i := by
      intro i
      refine ⟨(0, y i), ?_⟩
      show |(0 : ℝ) * x i + y i - y i| ≤ ε
      simp [he]
    -- Two strips always meet: use the exact line through the two points.
    have h2 : ∀ i j : Fin n, i < j → ∃ p : ℝ × ℝ, p ∈ S i ∧ p ∈ S j := by
      intro i j hij
      have hxij : x i < x j := hx hij
      set g := (y j - y i) / (x j - x i) with hg_def
      have hg : g * (x j - x i) = y j - y i :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hxij))
      set o := y i - g * x i with ho_def
      refine ⟨(g, o), ?_, ?_⟩
      · show |g * x i + o - y i| ≤ ε
        have : g * x i + o - y i = 0 := by rw [ho_def]; ring
        rw [this]; simp [he]
      · show |g * x j + o - y j| ≤ ε
        have : g * x j + o - y j = 0 := by rw [ho_def]; linarith [hg]
        rw [this]; simp [he]
    -- Three strips meet: interpolate the outer points and shift by half
    -- the middle discrepancy.
    have h3 : ∀ i j k : Fin n, i < j → j < k →
        ∃ p : ℝ × ℝ, p ∈ S i ∧ p ∈ S j ∧ p ∈ S k := by
      intro i j k hij hjk
      have hxij : x i < x j := hx hij
      have hxjk : x j < x k := hx hjk
      have hdx : (0 : ℝ) < x k - x i := by
        have := hx (hij.trans hjk); linarith
      set g := (y k - y i) / (x k - x i) with hg_def
      have hg : g * (x k - x i) = y k - y i :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt (hx (hij.trans hjk))))
      set D := y j - (y i + g * (x j - x i)) with hD_def
      set o := y i - g * x i + D / 2 with ho_def
      have hE : (x k - x i) * D
          = (x k - x i) * y j - (x k - x j) * y i - (x j - x i) * y k := by
        have h1 : (x k - x i) * (g * (x j - x i)) = (y k - y i) * (x j - x i) := by
          rw [← mul_assoc, mul_comm (x k - x i) g, hg]
        rw [hD_def]
        linear_combination -h1
      have hDabs : |D| ≤ 2 * ε := by
        have htri' := htri i j k hij hjk
        have hupper : (x k - x i) * D ≤ (x k - x i) * (2 * ε) := by
          rw [hE]
          have hle := le_trans (le_abs_self
            ((x k - x i) * y j - (x k - x j) * y i - (x j - x i) * y k)) htri'
          have hcomm : (2 : ℝ) * ε * (x k - x i) = (x k - x i) * (2 * ε) := by ring
          rwa [hcomm] at hle
        have hlower : (x k - x i) * (-(2 * ε)) ≤ (x k - x i) * D := by
          rw [hE]
          have hle := le_trans (neg_le_abs
            ((x k - x i) * y j - (x k - x j) * y i - (x j - x i) * y k)) htri'
          have hcomm : (2 : ℝ) * ε * (x k - x i) = (x k - x i) * (2 * ε) := by ring
          rw [hcomm] at hle
          linarith
        rw [abs_le]
        exact ⟨le_of_mul_le_mul_left hlower hdx, le_of_mul_le_mul_left hupper hdx⟩
      have hhalf : |D / 2| ≤ ε := by
        rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        linarith [hDabs]
      have hei : g * x i + o - y i = D / 2 := by rw [ho_def]; ring
      have hek : g * x k + o - y k = D / 2 := by rw [ho_def]; linarith [hg]
      have hej : g * x j + o - y j = -(D / 2) := by
        rw [ho_def, hD_def]; ring
      refine ⟨(g, o), ?_, ?_, ?_⟩
      · show |g * x i + o - y i| ≤ ε; rw [hei]; exact hhalf
      · show |g * x j + o - y j| ≤ ε; rw [hej, abs_neg]; exact hhalf
      · show |g * x k + o - y k| ≤ ε; rw [hek]; exact hhalf
    -- Membership helpers for subfamilies of size one, two, three.
    have hmem1 : ∀ {a : Fin n} {p : ℝ × ℝ}, p ∈ S a →
        ∀ {I : Finset (Fin n)}, I = {a} → p ∈ ⋂ i ∈ I, S i := by
      intro a p hp I hI; subst hI
      rw [Set.mem_iInter₂]
      intro t ht
      simp only [Finset.mem_singleton] at ht; subst ht; exact hp
    have hmem2 : ∀ {a b : Fin n} {p : ℝ × ℝ}, p ∈ S a → p ∈ S b →
        ∀ {I : Finset (Fin n)}, I = {a, b} → p ∈ ⋂ i ∈ I, S i := by
      intro a b p ha hb I hI; subst hI
      rw [Set.mem_iInter₂]
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact ha
      · exact hb
    have hmem3 : ∀ {a b c : Fin n} {p : ℝ × ℝ},
        p ∈ S a → p ∈ S b → p ∈ S c →
        ∀ {I : Finset (Fin n)}, I = {a, b, c} → p ∈ ⋂ i ∈ I, S i := by
      intro a b c p ha hb hc I hI; subst hI
      rw [Set.mem_iInter₂]
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hfin : Module.finrank ℝ (ℝ × ℝ) = 2 := by
      simp [Module.finrank_prod]
    have hsmall : ∀ I ⊆ Finset.univ, I.card ≤ Module.finrank ℝ (ℝ × ℝ) + 1 →
        (⋂ i ∈ I, S i).Nonempty := by
      intro I _ hcard
      rw [hfin] at hcard
      have hcases : I.card = 0 ∨ I.card = 1 ∨ I.card = 2 ∨ I.card = 3 := by omega
      rcases hcases with h0 | h1c | h2c | h3c
      · rw [Finset.card_eq_zero] at h0; subst h0
        refine ⟨(0, 0), ?_⟩
        rw [Set.mem_iInter₂]; intro t ht; simp at ht
      · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1c
        obtain ⟨p, hp⟩ := h1 a
        exact ⟨p, hmem1 hp ha⟩
      · obtain ⟨a, b, hab, habI⟩ := Finset.card_eq_two.mp h2c
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · obtain ⟨p, hpa, hpb⟩ := h2 a b hlt
          exact ⟨p, hmem2 hpa hpb habI⟩
        · obtain ⟨p, hpb, hpa⟩ := h2 b a hgt
          exact ⟨p, hmem2 hpa hpb habI⟩
      · obtain ⟨a, b, c, hab, hac, hbc, habc⟩ := Finset.card_eq_three.mp h3c
        rcases lt_or_gt_of_ne hab with o1 | o1 <;>
          rcases lt_or_gt_of_ne hac with o2 | o2 <;>
          rcases lt_or_gt_of_ne hbc with o3 | o3
        · obtain ⟨p, hpa, hpb, hpc⟩ := h3 a b c o1 o3
          exact ⟨p, hmem3 hpa hpb hpc habc⟩
        · obtain ⟨p, hpa, hpc, hpb⟩ := h3 a c b o2 o3
          exact ⟨p, hmem3 hpa hpb hpc habc⟩
        · exact absurd (lt_trans (lt_trans o2 o1) o3) (lt_irrefl _)
        · obtain ⟨p, hpc, hpa, hpb⟩ := h3 c a b o2 o1
          exact ⟨p, hmem3 hpa hpb hpc habc⟩
        · obtain ⟨p, hpb, hpa, hpc⟩ := h3 b a c o1 o2
          exact ⟨p, hmem3 hpa hpb hpc habc⟩
        · exact absurd (lt_trans (lt_trans o3 o1) o2) (lt_irrefl _)
        · obtain ⟨p, hpb, hpc, hpa⟩ := h3 b c a o3 o2
          exact ⟨p, hmem3 hpa hpb hpc habc⟩
        · obtain ⟨p, hpc, hpb, hpa⟩ := h3 c b a o3 o1
          exact ⟨p, hmem3 hpa hpb hpc habc⟩
    obtain ⟨p, hp⟩ := Convex.helly_theorem' (𝕜 := ℝ) (F := S)
      (s := Finset.univ) hconv hsmall
    refine ⟨p.1, p.2, fun i => ?_⟩
    have hi := Set.mem_iInter₂.mp hp i (Finset.mem_univ i)
    exact hi
