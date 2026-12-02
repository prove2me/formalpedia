-- Prove2me | solution 1 for MatMulTimeLP.lemma_A_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:38:24.241739+00:00
-- url     : https://prove2.me/submissions/7161ddd7-5ef3-4c37-8d7e-a3dd13ff5aaa

import Mathlib
import Definitions.hex_5e.hex_1b.Def_MatMulTimeLP_Sampler

section
namespace MatMulTimeLP
namespace Dev
namespace LA3

open MatMulTimeLP

theorem mem_node {n : ℕ} (l j : ℕ) (i : Fin n) :
    i ∈ (node l j : Finset (Fin n)) ↔ i.val / 2 ^ l = j := by
  simp [node]

theorem node_top (D : ℕ) : (node D 0 : Finset (Fin (2 ^ D))) = Finset.univ := by
  ext i
  simp [mem_node, Nat.div_eq_of_lt i.isLt]

theorem sum_node_succ {n : ℕ} (l j : ℕ) (f : Fin n → ℝ) :
    ∑ i ∈ (node (l + 1) j : Finset (Fin n)), f i =
      ∑ i ∈ (node l (2 * j) : Finset (Fin n)), f i +
        ∑ i ∈ (node l (2 * j + 1) : Finset (Fin n)), f i := by
  rw [← Finset.sum_union]
  · congr 1
    ext i
    simp only [mem_node, Finset.mem_union]
    have h : i.val / 2 ^ (l + 1) = (i.val / 2 ^ l) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    omega
  · rw [Finset.disjoint_left]
    intro i h1 h2
    rw [mem_node] at h1 h2
    omega

theorem energy_succ {n : ℕ} (r : Fin n → ℝ) (l j : ℕ) :
    energy r (l + 1) j = energy r l (2 * j) + energy r l (2 * j + 1) := by
  unfold energy
  exact sum_node_succ l j (fun s => r s ^ 2)

theorem sketchSq_nonneg {k n : ℕ} (G : Fin k × Fin n → ℝ) (r : Fin n → ℝ) (l j : ℕ) :
    0 ≤ sketchSq G r l j := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem energy_nonneg {n : ℕ} (r : Fin n → ℝ) (l j : ℕ) : 0 ≤ energy r l j :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem alpha_bounds (D : ℕ) (hD : 1 ≤ D) : 0 < skAlpha D ∧ skAlpha D * D = 1 / 8 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  unfold skAlpha
  constructor
  · positivity
  · field_simp

theorem skK_pos (D : ℕ) : (0 : ℝ) < skK D := by
  unfold skK
  positivity

theorem kappa_le (D : ℕ) (hk : skK D ≤ 2 ^ D) : skKappa D ≤ D := by
  unfold skK at hk
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hk

noncomputable def qq (D : ℕ) (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ)
    (i : Fin (2 ^ D)) (l : ℕ) : ℝ :=
  (∏ l' ∈ Finset.Ioc (skKappa D) l, branchProb D G r i l') *
    (r i ^ 2 / energy r (skKappa D) (i.val / 2 ^ skKappa D))

theorem qq_base (D : ℕ) (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ)
    (i : Fin (2 ^ D)) :
    qq D G r i (skKappa D) = r i ^ 2 / energy r (skKappa D) (i.val / 2 ^ skKappa D) := by
  simp [qq]

theorem branchProb_nonneg (D : ℕ) (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ)
    (i : Fin (2 ^ D)) (l : ℕ) : 0 ≤ branchProb D G r i l := by
  unfold branchProb
  exact div_nonneg (sketchSq_nonneg _ _ _ _) (add_nonneg (sketchSq_nonneg _ _ _ _)
    (sketchSq_nonneg _ _ _ _))

theorem qq_nonneg (D : ℕ) (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ)
    (i : Fin (2 ^ D)) (l : ℕ) : 0 ≤ qq D G r i l :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => branchProb_nonneg D G r i _)
    (div_nonneg (sq_nonneg _) (energy_nonneg _ _ _))

theorem qq_step (D : ℕ) (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ) {l : ℕ}
    (hl : skKappa D ≤ l) (j c : ℕ) (hc : c ≤ 1) (i : Fin (2 ^ D))
    (hi : i ∈ (node l (2 * j + c) : Finset (Fin (2 ^ D)))) :
    qq D G r i (l + 1) =
      sketchSq G r l (2 * j + c) / (sketchSq G r l (2 * j) + sketchSq G r l (2 * j + 1)) *
        qq D G r i l := by
  rw [mem_node] at hi
  have h : i.val / 2 ^ (l + 1) = (i.val / 2 ^ l) / 2 := by
    rw [pow_succ, Nat.div_div_eq_div_mul]
  have h1 : i.val / 2 ^ (l + 1) = j := by omega
  have hb : branchProb D G r i (l + 1) =
      sketchSq G r l (2 * j + c) / (sketchSq G r l (2 * j) + sketchSq G r l (2 * j + 1)) := by
    unfold branchProb
    simp only [Nat.add_sub_cancel]
    rw [h1, hi]
  unfold qq
  rw [Finset.prod_Ioc_succ_top hl, hb]
  ring

theorem child_lt (D : ℕ) {l j : ℕ} (hle : l + 1 ≤ D) (hj : j < 2 ^ (D - (l + 1))) :
    2 * j + 1 < 2 ^ (D - l) := by
  have : 2 ^ (D - l) = 2 * 2 ^ (D - (l + 1)) := by
    rw [show D - l = (D - (l + 1)) + 1 by omega, pow_succ]; ring
  omega

theorem children_bounds (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r) {m j : ℕ}
    (hle : skKappa D + m + 1 ≤ D) (hj : j < 2 ^ (D - (skKappa D + m + 1))) :
    (1 - skAlpha D) * skK D * energy r (skKappa D + m + 1) j ≤
        sketchSq G r (skKappa D + m) (2 * j) + sketchSq G r (skKappa D + m) (2 * j + 1) ∧
      sketchSq G r (skKappa D + m) (2 * j) + sketchSq G r (skKappa D + m) (2 * j + 1) ≤
        (1 + skAlpha D) * skK D * energy r (skKappa D + m + 1) j := by
  have hl := child_lt D hle hj
  have h1 := hacc (skKappa D + m) (2 * j) (by omega) (by omega) (by omega)
  have h2 := hacc (skKappa D + m) (2 * j + 1) (by omega) (by omega) hl
  rw [energy_succ]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem energy_pos_of_ne (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r) {l j : ℕ} (hl1 : skKappa D ≤ l) (hl2 : l ≤ D)
    (hj : j < 2 ^ (D - l)) (hS : sketchSq G r l j ≠ 0) : 0 < energy r l j := by
  rcases (energy_nonneg r l j).lt_or_eq with h | h
  · exact h
  · exfalso
    have := (hacc l j hl1 hl2 hj).2
    rw [← h] at this
    apply hS
    linarith [sketchSq_nonneg G r l j]

theorem branch_lower {α k ec ep Sc T : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hk : 0 < k)
    (hec : 0 ≤ ec) (hep : 0 < ep) (hSc : (1 - α) * k * ec ≤ Sc)
    (hT : T ≤ (1 + α) * k * ep) (hT0 : 0 < T) :
    (1 - α) / (1 + α) * (ec / ep) ≤ Sc / T := by
  have h1 : 0 < (1 + α) * ep := mul_pos (by linarith) hep
  rw [div_mul_div_comm, div_le_div_iff₀ (by exact h1) hT0]
  have h2 := mul_le_mul_of_nonneg_left hT (mul_nonneg (by linarith : (0:ℝ) ≤ 1 - α) hec)
  have h3 := mul_le_mul_of_nonneg_right hSc h1.le
  nlinarith [h2, h3]

theorem child_step (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r) (Et : ℝ) (φ : Answer (2 ^ D) → ℝ)
    (m jc : ℕ) (p b T : ℝ) (hle : skKappa D + m ≤ D) (hjc : jc < 2 ^ (D - (skKappa D + m)))
    (hb : b = sketchSq G r (skKappa D + m) jc / T)
    (ih : ∀ p', 0 < energy r (skKappa D + m) jc →
      walkExp G Et r φ m (skKappa D + m) jc p' =
        ∑ i ∈ (node (skKappa D + m) jc : Finset (Fin (2 ^ D))),
          qq D G r i (skKappa D + m) * acceptExp Et r φ i (p' * qq D G r i (skKappa D + m)))
    (hqq : ∀ i ∈ (node (skKappa D + m) jc : Finset (Fin (2 ^ D))),
      qq D G r i (skKappa D + m + 1) = b * qq D G r i (skKappa D + m)) :
    b * walkExp G Et r φ m (skKappa D + m) jc (p * b) =
      ∑ i ∈ (node (skKappa D + m) jc : Finset (Fin (2 ^ D))),
        qq D G r i (skKappa D + m + 1) *
          acceptExp Et r φ i (p * qq D G r i (skKappa D + m + 1)) := by
  by_cases hb0 : b = 0
  · rw [hb0, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [hqq i hi, hb0]
    simp
  · have hS : sketchSq G r (skKappa D + m) jc ≠ 0 := by
      intro h
      apply hb0
      rw [hb, h, zero_div]
    have hpos := energy_pos_of_ne D hD G r hacc (by omega) hle hjc hS
    rw [ih (p * b) hpos, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hqq i hi]
    have : p * b * qq D G r i (skKappa D + m) = p * (b * qq D G r i (skKappa D + m)) :=
      mul_assoc _ _ _
    rw [this]
    ring

theorem child_sum (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r)
    (m jc : ℕ) (b T : ℝ) (hle : skKappa D + m ≤ D) (hjc : jc < 2 ^ (D - (skKappa D + m)))
    (hb : b = sketchSq G r (skKappa D + m) jc / T)
    (ih : 0 < energy r (skKappa D + m) jc →
      ∑ i ∈ (node (skKappa D + m) jc : Finset (Fin (2 ^ D))), qq D G r i (skKappa D + m) = 1)
    (hqq : ∀ i ∈ (node (skKappa D + m) jc : Finset (Fin (2 ^ D))),
      qq D G r i (skKappa D + m + 1) = b * qq D G r i (skKappa D + m)) :
    ∑ i ∈ (node (skKappa D + m) jc : Finset (Fin (2 ^ D))), qq D G r i (skKappa D + m + 1) = b := by
  by_cases hb0 : b = 0
  · rw [hb0]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hqq i hi, hb0]
    simp
  · have hS : sketchSq G r (skKappa D + m) jc ≠ 0 := by
      intro h
      apply hb0
      rw [hb, h, zero_div]
    have hpos := energy_pos_of_ne D hD G r hacc (by omega) hle hjc hS
    rw [Finset.sum_congr rfl hqq, ← Finset.mul_sum, ih hpos, mul_one]

theorem walk_eq (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r) (Et : ℝ) (φ : Answer (2 ^ D) → ℝ) :
    ∀ (m j : ℕ) (p : ℝ), skKappa D + m ≤ D → j < 2 ^ (D - (skKappa D + m)) →
      0 < energy r (skKappa D + m) j →
      walkExp G Et r φ m (skKappa D + m) j p =
        ∑ i ∈ (node (skKappa D + m) j : Finset (Fin (2 ^ D))),
          qq D G r i (skKappa D + m) * acceptExp Et r φ i (p * qq D G r i (skKappa D + m)) := by
  intro m
  induction m with
  | zero =>
    intro j p _ _ hpos
    simp only [Nat.add_zero] at hpos ⊢
    rw [walkExp, leafExp, if_neg hpos.ne']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mem_node] at hi
    rw [qq_base, hi]
  | succ m ih =>
    intro j p hle hj hpos
    have hl : skKappa D + (m + 1) = (skKappa D + m) + 1 := by omega
    rw [hl] at hle hj hpos ⊢
    obtain ⟨hlo, hhi⟩ := children_bounds D hD G r hacc hle hj
    obtain ⟨hα0, hα8⟩ := alpha_bounds D hD
    have hkpos := skK_pos D
    have hα1 : skAlpha D < 1 := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    have hT : 0 < sketchSq G r (skKappa D + m) (2 * j) + sketchSq G r (skKappa D + m) (2 * j + 1) := by
      have : 0 < (1 - skAlpha D) * skK D * energy r (skKappa D + m + 1) j :=
        mul_pos (mul_pos (by linarith) hkpos) hpos
      linarith
    simp only [walkExp, Nat.add_sub_cancel]
    rw [if_neg hT.ne', sum_node_succ]
    have hjl : 2 * j < 2 ^ (D - (skKappa D + m)) := by
      have := child_lt D hle hj
      omega
    congr 1
    · refine child_step D hD G r hacc Et φ m (2 * j) p _ _ (by omega) hjl rfl
        (fun p' hp => ih (2 * j) p' (by omega) hjl hp) ?_
      intro i hi
      exact qq_step D G r (Nat.le_add_right _ _) j 0 (by omega) i (by simpa using hi)
    · refine child_step D hD G r hacc Et φ m (2 * j + 1) p _ _ (by omega) (child_lt D hle hj) rfl
        (fun p' hp => ih (2 * j + 1) p' (by omega) (child_lt D hle hj) hp) ?_
      intro i hi
      exact qq_step D G r (Nat.le_add_right _ _) j 1 (by omega) i hi

theorem sumq_eq (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r) :
    ∀ (m j : ℕ), skKappa D + m ≤ D → j < 2 ^ (D - (skKappa D + m)) →
      0 < energy r (skKappa D + m) j →
      ∑ i ∈ (node (skKappa D + m) j : Finset (Fin (2 ^ D))), qq D G r i (skKappa D + m) = 1 := by
  intro m
  induction m with
  | zero =>
    intro j _ _ hpos
    simp only [Nat.add_zero] at hpos ⊢
    have : ∀ i ∈ (node (skKappa D) j : Finset (Fin (2 ^ D))), qq D G r i (skKappa D) =
        r i ^ 2 / energy r (skKappa D) j := by
      intro i hi
      rw [mem_node] at hi
      rw [qq_base, hi]
    rw [Finset.sum_congr rfl this, ← Finset.sum_div]
    exact div_self hpos.ne'
  | succ m ih =>
    intro j hle hj hpos
    have hl : skKappa D + (m + 1) = (skKappa D + m) + 1 := by omega
    rw [hl] at hle hj hpos ⊢
    obtain ⟨hlo, hhi⟩ := children_bounds D hD G r hacc hle hj
    obtain ⟨hα0, hα8⟩ := alpha_bounds D hD
    have hkpos := skK_pos D
    have hα1 : skAlpha D < 1 := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    have hT : 0 < sketchSq G r (skKappa D + m) (2 * j) + sketchSq G r (skKappa D + m) (2 * j + 1) := by
      have : 0 < (1 - skAlpha D) * skK D * energy r (skKappa D + m + 1) j :=
        mul_pos (mul_pos (by linarith) hkpos) hpos
      linarith
    rw [sum_node_succ]
    have hjl : 2 * j < 2 ^ (D - (skKappa D + m)) := by
      have := child_lt D hle hj
      omega
    rw [child_sum D hD G r hacc m (2 * j) _ _ (by omega) hjl rfl
        (fun hp => ih (2 * j) (by omega) hjl hp)
        (fun i hi => qq_step D G r (Nat.le_add_right _ _) j 0 (by omega) i (by simpa using hi)),
      child_sum D hD G r hacc m (2 * j + 1) _ _ (by omega) (child_lt D hle hj) rfl
        (fun hp => ih (2 * j + 1) (by omega) (child_lt D hle hj) hp)
        (fun i hi => qq_step D G r (Nat.le_add_right _ _) j 1 (by omega) i hi),
      ← add_div]
    exact div_self hT.ne'

theorem lower_bound (D : ℕ) (hD : 1 ≤ D) (G : Fin (skK D) × Fin (2 ^ D) → ℝ)
    (r : Fin (2 ^ D) → ℝ) (hacc : Accurate D G r) :
    ∀ (m j : ℕ), skKappa D + m ≤ D → j < 2 ^ (D - (skKappa D + m)) →
      0 < energy r (skKappa D + m) j →
      ∀ i ∈ (node (skKappa D + m) j : Finset (Fin (2 ^ D))),
        ((1 - skAlpha D) / (1 + skAlpha D)) ^ m * (r i ^ 2 / energy r (skKappa D + m) j) ≤
          qq D G r i (skKappa D + m) := by
  intro m
  induction m with
  | zero =>
    intro j _ _ hpos i hi
    simp only [Nat.add_zero, pow_zero, one_mul] at hpos hi ⊢
    rw [mem_node] at hi
    rw [qq_base, hi]
  | succ m ih =>
    intro j hle hj hpos i hi
    have hl : skKappa D + (m + 1) = (skKappa D + m) + 1 := by omega
    rw [hl] at hle hj hpos ⊢ hi
    obtain ⟨hlo, hhi⟩ := children_bounds D hD G r hacc hle hj
    obtain ⟨hα0, hα8⟩ := alpha_bounds D hD
    have hkpos := skK_pos D
    have hα1 : skAlpha D < 1 := by
      have : (1 : ℝ) ≤ D := by exact_mod_cast hD
      nlinarith
    have hT : 0 < sketchSq G r (skKappa D + m) (2 * j) + sketchSq G r (skKappa D + m) (2 * j + 1) := by
      have : 0 < (1 - skAlpha D) * skK D * energy r (skKappa D + m + 1) j :=
        mul_pos (mul_pos (by linarith) hkpos) hpos
      linarith
    have hi' := hi
    rw [mem_node] at hi'
    have h : i.val / 2 ^ (skKappa D + m + 1) = (i.val / 2 ^ (skKappa D + m)) / 2 := by
      rw [pow_succ, Nat.div_div_eq_div_mul]
    obtain ⟨c, hc, hic⟩ : ∃ c, c ≤ 1 ∧ i.val / 2 ^ (skKappa D + m) = 2 * j + c :=
      ⟨i.val / 2 ^ (skKappa D + m) - 2 * j, by omega, by omega⟩
    have hmem : i ∈ (node (skKappa D + m) (2 * j + c) : Finset (Fin (2 ^ D))) :=
      (mem_node _ _ _).mpr hic
    have hjc : 2 * j + c < 2 ^ (D - (skKappa D + m)) := by
      have := child_lt D hle hj
      omega
    rw [qq_step D G r (Nat.le_add_right _ _) j c hc i hmem]
    have hnn : 0 ≤ sketchSq G r (skKappa D + m) (2 * j + c) /
        (sketchSq G r (skKappa D + m) (2 * j) + sketchSq G r (skKappa D + m) (2 * j + 1)) :=
      div_nonneg (sketchSq_nonneg _ _ _ _) hT.le
    rcases (energy_nonneg r (skKappa D + m) (2 * j + c)).lt_or_eq with hec | hec
    · have hih := ih (2 * j + c) (by omega) hjc hec i hmem
      have hacc' := (hacc (skKappa D + m) (2 * j + c) (by omega) (by omega) hjc).1
      have hbl := branch_lower hα0 hα1 hkpos hec.le hpos hacc' hhi hT
      have hρ : 0 ≤ ((1 - skAlpha D) / (1 + skAlpha D)) ^ m * (r i ^ 2 / energy r (skKappa D + m) (2 * j + c)) :=
        mul_nonneg (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
          (div_nonneg (sq_nonneg _) hec.le)
      have key := mul_le_mul hbl hih hρ hnn
      have eq : ((1 - skAlpha D) / (1 + skAlpha D)) ^ (m + 1) *
          (r i ^ 2 / energy r (skKappa D + m + 1) j) =
          (1 - skAlpha D) / (1 + skAlpha D) * (energy r (skKappa D + m) (2 * j + c) /
            energy r (skKappa D + m + 1) j) *
          (((1 - skAlpha D) / (1 + skAlpha D)) ^ m *
            (r i ^ 2 / energy r (skKappa D + m) (2 * j + c))) := by
        have e1 : (1 + skAlpha D) ≠ 0 := by linarith
        have e2 := hpos.ne'
        have e3 := hec.ne'
        rw [pow_succ]
        field_simp
      rw [eq]
      exact key
    · have hr2 : r i ^ 2 ≤ energy r (skKappa D + m) (2 * j + c) :=
        Finset.single_le_sum (f := fun s => r s ^ 2) (fun _ _ => sq_nonneg _) hmem
      have h0 : r i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      calc ((1 - skAlpha D) / (1 + skAlpha D)) ^ (m + 1) *
            (r i ^ 2 / energy r (skKappa D + m + 1) j) = 0 := by rw [h0]; simp
        _ ≤ _ := mul_nonneg hnn (qq_nonneg D G r i _)

theorem rho_ge (D : ℕ) (hD : 1 ≤ D) (m : ℕ) (hm : m ≤ D) :
    1 / 2 ≤ ((1 - skAlpha D) / (1 + skAlpha D)) ^ m := by
  obtain ⟨hα0, hα8⟩ := alpha_bounds D hD
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hmD : (m : ℝ) ≤ D := by exact_mod_cast hm
  have hα1 : skAlpha D ≤ 1 / 8 := by nlinarith
  have h1 : 1 - 2 * skAlpha D ≤ (1 - skAlpha D) / (1 + skAlpha D) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h2 : 0 ≤ 1 - 2 * skAlpha D := by linarith
  have h3 : (1 - 2 * skAlpha D) ^ m ≤ ((1 - skAlpha D) / (1 + skAlpha D)) ^ m :=
    pow_le_pow_left₀ h2 h1 m
  have h4 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * skAlpha D)) m
  have h5 : (m : ℝ) * skAlpha D ≤ D * skAlpha D := mul_le_mul_of_nonneg_right hmD hα0.le
  have : (1 : ℝ) + m * -(2 * skAlpha D) ≤ (1 + -(2 * skAlpha D)) ^ m := h4
  have h6 : (1 + -(2 * skAlpha D)) = 1 - 2 * skAlpha D := by ring
  rw [h6] at this
  nlinarith

theorem term_eq (Et p ri : ℝ) (φf φc φb : ℝ) (hE : 0 < Et) (h : ri ^ 2 ≤ 2 * Et * p) :
    p * (if ri ^ 2 > 2 * Et * p then φf else
      ri ^ 2 / (2 * Et * p) * φc + (1 - ri ^ 2 / (2 * Et * p)) * φb) =
    ri ^ 2 / (2 * Et) * φc + (p - ri ^ 2 / (2 * Et)) * φb := by
  rw [if_neg (not_lt.mpr h)]
  by_cases hp : p = 0
  · have : ri ^ 2 = 0 := le_antisymm (by rw [hp] at h; linarith) (sq_nonneg _)
    simp [hp, this]
  · field_simp

theorem main (D : ℕ) (hD : 1 ≤ D) (hk : skK D ≤ 2 ^ D)
    (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ) (U : ℝ) (hacc : Accurate D G r)
    (hU : 4 * energyE r ≤ U) (φ : Answer (2 ^ D) → ℝ) :
    sampleExp D G r U φ =
      ∑ i, r i ^ 2 / U * φ (Answer.coord i) + (1 - energyE r / U) * φ Answer.bot := by
  have hκ := kappa_le D hk
  obtain ⟨hα0, hα8⟩ := alpha_bounds D hD
  have hkpos := skK_pos D
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hα1 : skAlpha D ≤ 1 / 8 := by nlinarith
  have hrootE : energy r D 0 = energyE r := by
    unfold energy energyE
    rw [node_top]
  have hroot := hacc D 0 hκ le_rfl (by simp)
  rw [hrootE] at hroot
  obtain ⟨hlo, hhi⟩ := hroot
  have hEnn : 0 ≤ energyE r := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hE : energyE r = 0
  · have hr : ∀ i, r i = 0 := by
      intro i
      have : r i ^ 2 ≤ energyE r :=
        Finset.single_le_sum (f := fun s => r s ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      have h0 : r i ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
      exact pow_eq_zero_iff (by norm_num) |>.mp h0
    have hr' : r = fun _ => 0 := funext hr
    subst hr'
    have hU0 : 0 ≤ U := by simpa [energyE] using hU
    simp [sampleExp, estE, sketchSq, energyE, not_lt.mpr hU0]
  · have hEpos : 0 < energyE r := lt_of_le_of_ne hEnn (Ne.symm hE)
    have hden : 0 < (skK D : ℝ) * (1 - skAlpha D) := mul_pos hkpos (by linarith)
    have hEt1 : energyE r ≤ estE D G r := by
      unfold estE
      rw [le_div_iff₀ hden]
      nlinarith
    have hEt2 : estE D G r ≤ 2 * energyE r := by
      unfold estE
      rw [div_le_iff₀ hden]
      nlinarith [mul_pos hkpos hEpos]
    have hEtpos : 0 < estE D G r := lt_of_lt_of_le hEpos hEt1
    have hUpos : 0 < U := by linarith
    have hnf : ¬ (2 * estE D G r > U) := by
      rw [not_lt]; linarith
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hκ
    have hmm : D - skKappa D = m := by omega
    have hpos : 0 < energy r (skKappa D + m) 0 := by
      rw [← hm, hrootE]; exact hEpos
    have hw := walk_eq D hD G r hacc (estE D G r) φ m 0 1 (by omega)
      (by rw [← hm]; simp) hpos
    have hsq := sumq_eq D hD G r hacc m 0 (by omega) (by rw [← hm]; simp) hpos
    have hlb := lower_bound D hD G r hacc m 0 (by omega) (by rw [← hm]; simp) hpos
    rw [← hm, node_top] at hw hsq hlb
    rw [hrootE] at hlb
    have hrho := rho_ge D hD m (by omega)
    have hbound : ∀ i, r i ^ 2 ≤ 2 * estE D G r * (1 * qq D G r i D) := by
      intro i
      have h1 := hlb i (Finset.mem_univ i)
      have h2 : 1 / 2 * (r i ^ 2 / energyE r) ≤ qq D G r i D := by
        refine le_trans (mul_le_mul_of_nonneg_right hrho (div_nonneg (sq_nonneg _) hEpos.le)) h1
      simp only [div_eq_mul_inv] at h2
      have h3 : r i ^ 2 * (energyE r)⁻¹ ≤ 2 * qq D G r i D := by linarith
      have h4 : r i ^ 2 ≤ 2 * qq D G r i D * energyE r := by
        have := mul_le_mul_of_nonneg_right h3 hEpos.le
        rwa [mul_assoc, inv_mul_cancel₀ hEpos.ne', mul_one] at this
      have h5 : 0 ≤ qq D G r i D := qq_nonneg D G r i D
      nlinarith
    rw [sampleExp]
    simp only [if_neg hnf]
    rw [hmm, hw]
    have hterm : ∀ i, qq D G r i D * acceptExp (estE D G r) r φ i (1 * qq D G r i D) =
        r i ^ 2 / (2 * estE D G r) * φ (Answer.coord i) +
          (qq D G r i D - r i ^ 2 / (2 * estE D G r)) * φ Answer.bot := by
      intro i
      unfold acceptExp
      rw [one_mul]
      have := term_eq (estE D G r) (qq D G r i D) (r i) (φ Answer.fail) (φ (Answer.coord i)) (φ Answer.bot) hEtpos
        (by simpa using hbound i)
      exact this
    rw [Finset.sum_congr rfl fun i _ => hterm i, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_sub_distrib, hsq, ← Finset.sum_div]
    have hE' : ∑ i, r i ^ 2 = energyE r := rfl
    rw [hE']
    have hrhs : ∑ i, r i ^ 2 / U * φ (Answer.coord i) =
        2 * estE D G r / U * ∑ i, r i ^ 2 / (2 * estE D G r) * φ (Answer.coord i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hrhs]
    field_simp
    ring

end LA3
end Dev

theorem chk_lemma_A_3 (D : ℕ) (hD : 1 ≤ D) (hk : skK D ≤ 2 ^ D)
    (G : Fin (skK D) × Fin (2 ^ D) → ℝ) (r : Fin (2 ^ D) → ℝ) (U : ℝ) (hacc : Accurate D G r)
    (hU : 4 * energyE r ≤ U) (φ : Answer (2 ^ D) → ℝ) :
    sampleExp D G r U φ =
      ∑ i, r i ^ 2 / U * φ (Answer.coord i) + (1 - energyE r / U) * φ Answer.bot :=
  Dev.LA3.main D hD hk G r U hacc hU φ

end MatMulTimeLP

end

theorem solution : type_of% @MatMulTimeLP.chk_lemma_A_3 := @MatMulTimeLP.chk_lemma_A_3
