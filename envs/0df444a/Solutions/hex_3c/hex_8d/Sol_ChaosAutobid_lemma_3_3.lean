-- Prove2me | solution 1 for ChaosAutobid.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:52:08.297657+00:00
-- url     : https://prove2.me/submissions/d59720f8-edfb-4692-9dbc-d0194c064a12

import Mathlib
import Definitions.hex_0f.hex_52.Def_ChaosAutobid_Model

namespace ChaosAutobid.M33

open MeasureTheory

variable {k : ℕ}

lemma topBid1 (I : Instance 1 k) (m : Fin 1 → ℝ) (j : Fin k) (R : ℝ)
    (hR : I.reserve j = some R) (hR0 : 0 ≤ R) (hb : 0 ≤ I.bid m 0 j) :
    I.topBid m j = max (I.bid m 0 j) R := by
  unfold Instance.topBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and, Option.mem_toFinset, Option.mem_def, hR, Option.some.injEq] at hy
    rcases hy with rfl | ⟨i', rfl⟩ | rfl
    · exact le_max_of_le_right hR0
    · rw [Subsingleton.elim i' 0]; exact le_max_left _ _
    · exact le_max_right _ _
  · rcases le_total (I.bid m 0 j) R with h | h
    · rw [max_eq_right h]; apply Finset.le_max'; simp [hR]
    · rw [max_eq_left h]; apply Finset.le_max'
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
      right; left; exact ⟨0, rfl⟩

lemma compBid1 (I : Instance 1 k) (m : Fin 1 → ℝ) (j : Fin k) (R : ℝ)
    (hR : I.reserve j = some R) (hR0 : 0 ≤ R) :
    I.compBid m 0 j = R := by
  unfold Instance.compBid
  apply le_antisymm
  · apply Finset.max'_le
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Option.mem_toFinset, Option.mem_def, hR, Option.some.injEq] at hy
    rcases hy with rfl | ⟨i', hi', rfl⟩ | rfl
    · exact hR0
    · exact absurd (Subsingleton.elim i' 0) hi'
    · exact le_rfl
  · apply Finset.le_max'; simp [hR]

lemma contrib1 (I : Instance 1 k) (m : Fin 1 → ℝ) (j : Fin k) (R : ℝ)
    (hR : I.reserve j = some R) (hR0 : 0 ≤ R) (hb : 0 ≤ I.bid m 0 j) :
    (I.val 0 j * I.alloc m 0 j - I.payment m 0 j) = I.alloc m 0 j * (I.val 0 j - R) ∧
    (R < I.bid m 0 j → I.alloc m 0 j = 1) ∧ (I.bid m 0 j < R → I.alloc m 0 j = 0) ∧
    0 ≤ I.alloc m 0 j ∧ I.alloc m 0 j ≤ 1 := by
  have ht := topBid1 I m j R hR hR0 hb
  have hc := compBid1 I m j R hR hR0
  refine ⟨by unfold Instance.payment; rw [hc]; ring, ?_⟩
  have hnum : I.numTop m j = (if I.bid m 0 j = max (I.bid m 0 j) R then 1 else 0) +
      (if R = max (I.bid m 0 j) R then 1 else 0) := by
    unfold Instance.numTop
    rw [ht, hR]
    push_cast
    rw [Finset.card_filter, Fin.sum_univ_one]
    simp only [Option.some.injEq]
  unfold Instance.alloc
  rw [ht]
  refine ⟨fun hlt => ?_, fun hlt => ?_, ?_, ?_⟩
  · have h1 : I.bid m 0 j = max (I.bid m 0 j) R := (max_eq_left hlt.le).symm
    have h2 : R ≠ max (I.bid m 0 j) R := by rw [max_eq_left hlt.le]; exact hlt.ne
    rw [if_pos h1, hnum, if_pos h1, if_neg h2]; simp
  · have h1 : I.bid m 0 j ≠ max (I.bid m 0 j) R := by rw [max_eq_right hlt.le]; exact hlt.ne
    rw [if_neg h1]
  · split_ifs <;> positivity
  · split_ifs with h1
    · rw [hnum, if_pos h1]
      split_ifs <;> norm_num
    · norm_num

/-- grid point `1.1 + 0.8 j / N` -/
noncomputable def g (N : ℕ) (j : ℕ) : ℝ := 1.1 + 0.8 * j / N

lemma g_nonneg (N j : ℕ) : 0 ≤ g N j := by unfold g; positivity

noncomputable def vv (h : ℝ → ℝ) (N : ℕ) (j : ℕ) : ℝ :=
  max 0 ((h (g N j) - h (g N (j + 1))) / (g N (j + 1) - 1))

noncomputable def inst (h : ℝ → ℝ) (N : ℕ) : Instance 1 N where
  val := fun _ j => vv h N j
  val_nonneg := fun _ _ => le_max_left _ _
  reserve := fun j => some (g N (j.1 + 1) * vv h N j)
  reserve_nonneg := by
    intro j r hr
    simp only [Option.some.injEq] at hr
    rw [← hr]; exact mul_nonneg (g_nonneg _ _) (le_max_left _ _)

end ChaosAutobid.M33

open ChaosAutobid ChaosAutobid.M33 MeasureTheory in
theorem solution (h : ℝ → ℝ) (hc : ContinuousOn h (Set.Icc (1.1 : ℝ) 1.9))
    (hmono : AntitoneOn h (Set.Icc (1.1 : ℝ) 1.9))
    (hderiv : ∀ᵐ x ∂(volume.restrict (Set.Icc (1.1 : ℝ) 1.9)),
      DifferentiableAt ℝ h x ∧ deriv h x < 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (n k : ℕ) (I : Instance n k), 0 < n ∧ I.toSystem.IsSymmetric ∧
      ∃ c : ℝ, ∀ i : Fin n, ∀ m ∈ Set.Icc (1.1 : ℝ) 1.9,
        |I.toSystem.utility (fun _ => m) i - (h m + c)| ≤ ε := by
  -- uniform continuity
  obtain ⟨δ, hδ, hUC⟩ : ∃ δ > 0, ∀ x ∈ Set.Icc (1.1:ℝ) 1.9, ∀ y ∈ Set.Icc (1.1:ℝ) 1.9,
      |x - y| < δ → |h x - h y| < ε := by
    have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
    rw [Metric.uniformContinuousOn_iff] at hu
    obtain ⟨δ, hδ, H⟩ := hu ε hε
    exact ⟨δ, hδ, fun x hx y hy hxy => by
      have := H x hx y hy (by rw [Real.dist_eq]; exact hxy)
      rwa [Real.dist_eq] at this⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 0.8 / δ < N := exists_nat_gt _
  have hNpos : (0:ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hN0 : 0 < N := by exact_mod_cast hNpos
  have hmesh : 0.8 / (N:ℝ) < δ := by
    rw [div_lt_iff₀ hNpos]; rw [div_lt_iff₀ hδ] at hN; linarith
  have gmem : ∀ j : ℕ, j ≤ N → g N j ∈ Set.Icc (1.1:ℝ) 1.9 := by
    intro j hj
    have hj' : (j:ℝ) ≤ N := by exact_mod_cast hj
    unfold g; constructor
    · have : 0 ≤ 0.8 * (j:ℝ) / N := by positivity
      linarith
    · have : 0.8 * (j:ℝ) / N ≤ 0.8 := by
        rw [div_le_iff₀ hNpos]; nlinarith
      linarith
  have gsucc : ∀ j : ℕ, g N (j + 1) - g N j = 0.8 / N := by
    intro j; unfold g; push_cast; field_simp; ring
  have gmono : ∀ i j : ℕ, i ≤ j → g N i ≤ g N j := by
    intro i j hij
    unfold g
    have : (i:ℝ) ≤ j := by exact_mod_cast hij
    have : 0.8 * (i:ℝ) / N ≤ 0.8 * (j:ℝ) / N := by gcongr
    linarith
  -- step sizes
  set Δ : ℕ → ℝ := fun j => h (g N j) - h (g N (j + 1)) with hΔ
  have hΔnn : ∀ j : ℕ, j < N → 0 ≤ Δ j := fun j hj =>
    sub_nonneg.2 (hmono (gmem j hj.le) (gmem (j+1) hj) (gmono _ _ (Nat.le_succ j)))
  have hΔε : ∀ j : ℕ, j < N → Δ j ≤ ε := by
    intro j hj
    have := hUC _ (gmem j hj.le) _ (gmem (j+1) hj)
      (by
        have h08 : (0:ℝ) < 0.8 / N := by positivity
        rw [abs_sub_comm, abs_of_nonneg (by linarith [gsucc j]), gsucc j]; exact hmesh)
    exact (le_abs_self _).trans this.le
  have hgt1 : ∀ j : ℕ, j ≤ N → 1 < g N j := fun j hj => by linarith [(gmem j hj).1]
  have hvv : ∀ j : ℕ, j < N → vv h N j * (1 - g N (j+1)) = -Δ j := by
    intro j hj
    unfold vv
    have hpos : 0 < g N (j + 1) - 1 := by linarith [hgt1 (j+1) hj]
    rw [max_eq_right (div_nonneg (hΔnn j hj) hpos.le)]
    field_simp
    ring
  refine ⟨1, N, inst h N, one_pos, fun m _ i i' => by rw [Subsingleton.elim i i'], -h 1.1, ?_⟩
  intro i m hm
  rw [Subsingleton.elim i 0]
  -- per-item contributions
  have hU : (inst h N).toSystem.utility (fun _ => m) 0 =
      ∑ j : Fin N, ((inst h N).val 0 j * (inst h N).alloc (fun _ => m) 0 j -
        (inst h N).payment (fun _ => m) 0 j) := by
    show (inst h N).utility _ 0 + ∑ l : Fin 0, _ = _
    rw [Fin.sum_univ_zero, add_zero]; rfl
  set e : Fin N → ℝ := fun j => (inst h N).val 0 j * (inst h N).alloc (fun _ => m) 0 j -
        (inst h N).payment (fun _ => m) 0 j with he
  have hitem : ∀ j : Fin N, (g N (j.1+1) < m → e j = -Δ j.1) ∧ (m < g N (j.1+1) → e j = 0) ∧
      -Δ j.1 ≤ e j ∧ e j ≤ 0 := by
    intro j
    have hm0 : 0 ≤ m := by linarith [hm.1]
    have hb : (inst h N).bid (fun _ => m) 0 j = m * vv h N j := rfl
    have := contrib1 (inst h N) (fun _ => m) j (g N (j.1 + 1) * vv h N j) rfl
      (mul_nonneg (g_nonneg _ _) (le_max_left _ _))
      (by rw [hb]; exact mul_nonneg hm0 (le_max_left _ _))
    obtain ⟨h1, h2, h3, h4, h5⟩ := this
    have hval : (inst h N).val 0 j - g N (j.1 + 1) * vv h N j = -Δ j.1 := by
      show vv h N j - g N (j.1 + 1) * vv h N j = _
      rw [← hvv j.1 j.2]; ring
    have hej : e j = (inst h N).alloc (fun _ => m) 0 j * (-Δ j.1) := by
      simp only [he]; rw [h1, hval]
    have hΔ0 := hΔnn j.1 j.2
    have hvnn : 0 ≤ vv h N j := le_max_left _ _
    refine ⟨fun hlt => ?_, fun hlt => ?_, ?_, ?_⟩
    · rcases hvnn.lt_or_eq with hv | hv
      · rw [hej, h2 (by rw [hb]; exact mul_lt_mul_of_pos_right hlt hv)]; ring
      · -- vv = 0 forces Δ = 0
        have : Δ j.1 = 0 := by have := hvv j.1 j.2; rw [← hv] at this; linarith
        rw [hej, this]; ring
    · rcases hvnn.lt_or_eq with hv | hv
      · rw [hej, h3 (by rw [hb]; exact mul_lt_mul_of_pos_right hlt hv)]; ring
      · have : Δ j.1 = 0 := by have := hvv j.1 j.2; rw [← hv] at this; linarith
        rw [hej, this]; ring
    · rw [hej]; nlinarith
    · rw [hej]; nlinarith
  -- telescoping
  set f : ℕ → ℝ := fun j => h (min m (g N j)) with hf
  have htel : h m - h 1.1 = ∑ j : Fin N, (f (j.1 + 1) - f j.1) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j), Finset.sum_range_sub]
    have h0 : g N 0 = 1.1 := by simp [g]
    have hNN : g N N = 1.9 := by unfold g; field_simp; norm_num
    simp only [hf, h0, hNN, min_eq_left hm.2, min_eq_right hm.1]
  rw [hU, show h m + -h 1.1 = h m - h 1.1 by ring, htel, ← Finset.sum_sub_distrib]
  -- each difference is bounded by ε times an indicator of a single cell
  have hd : ∀ j : Fin N, |e j - (f (j.1 + 1) - f j.1)| ≤
      if g N j.1 < m ∧ m ≤ g N (j.1 + 1) then ε else 0 := by
    intro j
    obtain ⟨e1, e2, e3, e4⟩ := hitem j
    have hjle : g N j.1 ≤ g N (j.1+1) := gmono _ _ (Nat.le_succ _)
    split_ifs with hcell
    · have hf1 : f (j.1+1) = h m := by simp only [hf, min_eq_left hcell.2]
      have hf0 : f j.1 = h (g N j.1) := by simp only [hf, min_eq_right hcell.1.le]
      rw [hf1, hf0]
      have hA : h (g N (j.1+1)) ≤ h m :=
        hmono hm (gmem _ j.2) hcell.2
      have hB : h m ≤ h (g N j.1) := hmono (gmem _ j.2.le) hm hcell.1.le
      have hε' := hΔε j.1 j.2
      simp only [hΔ] at e3 hε'
      rw [abs_le]; constructor <;> linarith
    · rw [not_and_or, not_lt, not_le] at hcell
      rcases hcell with hle | hlt
      · have hf1 : f (j.1+1) = h m := by simp only [hf, min_eq_left (hle.trans hjle)]
        have hf0 : f j.1 = h m := by simp only [hf, min_eq_left hle]
        rw [hf1, hf0]
        rcases (hle.trans hjle).lt_or_eq with hlt' | heq
        · rw [e2 hlt']; simp
        · -- m = g N j = g N (j+1) impossible since mesh > 0
          have := gsucc j.1
          have : (0:ℝ) < 0.8 / N := by positivity
          linarith [hle]
      · have hf1 : f (j.1+1) = h (g N (j.1+1)) := by simp only [hf, min_eq_right hlt.le]
        have hf0 : f j.1 = h (g N j.1) := by simp only [hf, min_eq_right (hjle.trans hlt.le)]
        rw [hf1, hf0, e1 hlt]
        simp [hΔ]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hd j).trans ?_)
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  have hcard : (Finset.univ.filter (fun j : Fin N => g N j.1 < m ∧ m ≤ g N (j.1 + 1))).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_injective.ne hne) with hab | hab
    · have := gmono (a.1+1) b.1 hab
      linarith [ha.2, hb.1]
    · have := gmono (b.1+1) a.1 hab
      linarith [hb.2, ha.1]
  have : ((Finset.univ.filter (fun j : Fin N => g N j.1 < m ∧ m ≤ g N (j.1 + 1))).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  nlinarith
