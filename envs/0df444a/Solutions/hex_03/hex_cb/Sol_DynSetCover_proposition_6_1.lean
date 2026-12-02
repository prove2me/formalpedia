-- Prove2me | solution 1 for DynSetCover.proposition_6_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:17:28.253175+00:00
-- url     : https://prove2.me/submissions/ae4bc249-2ec9-47f9-93da-67c72e038c04

import Mathlib
import Definitions.hex_08.hex_c1.Def_DynSetCover_Potential
import Theorems.hex_3f.hex_c7.Thm_DynSetCover_lemma_4_10

section
namespace DynSetCover.Dev.P61

open DynSetCover

variable (inst : Instance)

theorem c_pos (s : Fin inst.m) : 0 < inst.c s := by
  unfold Instance.c; positivity

theorem c0_le_c (s : Fin inst.m) : inst.c0 s ≤ inst.c s := by
  unfold Instance.c Instance.H
  have := Int.self_le_zpow_clog (R := ℝ) (b := 2) (by norm_num) (inst.c0 s)
  simpa using this

theorem c_lt_two_c0 (s : Fin inst.m) : inst.c s < 2 * inst.c0 s := by
  unfold Instance.c Instance.H
  have := Int.zpow_pred_clog_lt_self (R := ℝ) (b := 2) (r := inst.c0 s) (by norm_num) (inst.c0_pos s)
  have h2 : (2 : ℝ) ^ (Int.clog 2 (inst.c0 s) - 1) = 2 ^ (Int.clog 2 (inst.c0 s)) / 2 := by
    rw [zpow_sub_one₀ (by norm_num)]; ring
  simp only [Nat.cast_ofNat] at this
  rw [h2] at this; linarith

theorem OPT_le (A : Finset (Fin inst.u)) : inst.OPT A ≤ 2 * inst.OPT0 A := by
  obtain ⟨T, hT, hmin⟩ := Finset.exists_mem_eq_inf' (inst.coversOf_nonempty A) inst.cost0
  have h0 : inst.OPT0 A = inst.cost0 T := hmin
  have h1 : inst.OPT A ≤ ∑ s ∈ T, inst.c s := by
    unfold Instance.OPT
    exact Finset.inf'_le (fun T => ∑ s ∈ T, inst.c s) hT
  rw [h0]
  unfold Instance.cost0
  rw [Finset.mul_sum]
  exact h1.trans (Finset.sum_le_sum (fun s _ => (c_lt_two_c0 inst s).le))

theorem g_le_aux (j : ℤ) (A : Finset (Fin inst.u)) (T : Finset (Fin inst.m)) :
    inst.g j A ≤ (2 : ℝ) ^ (-j) * (∑ s ∈ T, inst.c s) +
      ((inst.above A j \ T.biUnion inst.S).card : ℝ) := by
  unfold Instance.g
  exact Finset.inf'_le _ (Finset.mem_univ T)

theorem g_nonneg (j : ℤ) (A : Finset (Fin inst.u)) : 0 ≤ inst.g j A := by
  unfold Instance.g
  rw [Finset.le_inf'_iff]
  intro T _
  have : 0 ≤ ∑ s ∈ T, inst.c s := Finset.sum_nonneg (fun s _ => (c_pos inst s).le)
  positivity

theorem g_pos_exists (A : Finset (Fin inst.u)) (hA : A.Nonempty) : ∃ i, 0 < inst.g i A := by
  obtain ⟨e, he⟩ := hA
  obtain ⟨i0, hi0⟩ := (Set.finite_range inst.H).bddBelow
  refine ⟨min (inst.base e) i0, ?_⟩
  have : 1 ≤ inst.g (min (inst.base e) i0) A := by
    unfold Instance.g
    rw [Finset.le_inf'_iff]
    intro T _
    by_cases hT : T = ∅
    · subst hT
      have : e ∈ inst.above A (min (inst.base e) i0) := by
        simp only [Instance.above, Finset.mem_filter]
        exact ⟨he, min_le_left _ _⟩
      have hc : 1 ≤ (inst.above A (min (inst.base e) i0)).card := Finset.card_pos.2 ⟨e, this⟩
      simp only [Finset.sum_empty, mul_zero, Finset.biUnion_empty, Finset.sdiff_empty, zero_add]
      exact_mod_cast hc
    · obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.2 hT
      have h1 : inst.c s ≤ ∑ s ∈ T, inst.c s :=
        Finset.single_le_sum (f := inst.c) (fun s _ => (c_pos inst s).le) hs
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (-(min (inst.base e) i0)) * inst.c s := by
        unfold Instance.c
        rw [← zpow_add₀ (by norm_num)]
        apply one_le_zpow₀ (by norm_num)
        have : i0 ≤ inst.H s := hi0 ⟨s, rfl⟩
        have := min_le_right (inst.base e) i0
        omega
      have h3 : 0 ≤ (2 : ℝ) ^ (-(min (inst.base e) i0)) := by positivity
      have h4 : (0 : ℝ) ≤ ((inst.above A (min (inst.base e) i0) \ T.biUnion inst.S).card : ℝ) :=
        Nat.cast_nonneg _
      nlinarith
  linarith

/-- geometric sum over integers -/
theorem geomZ (a : ℤ) (n : ℕ) :
    ∑ i ∈ Finset.Icc a (a + n), (2 : ℝ) ^ i = 2 ^ (a + n + 1) - 2 ^ a := by
  induction n with
  | zero => simp; rw [zpow_add_one₀ (by norm_num)]; ring
  | succ n ih =>
    have : Finset.Icc a (a + ((n + 1 : ℕ) : ℤ)) = insert (a + (n + 1 : ℕ)) (Finset.Icc a (a + n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    rw [this, Finset.sum_insert (by simp), ih]
    push_cast
    have e1 : (2 : ℝ) ^ (a + (n + 1 : ℤ)) = 2 ^ (a + n + 1) := by ring_nf
    have e2 : (2 : ℝ) ^ (a + (n + 1 : ℤ) + 1) = 2 * 2 ^ (a + n + 1) := by
      have : a + ((n : ℤ) + 1) + 1 = (a + n + 1) + 1 := by ring
      rw [this, zpow_add_one₀ (by norm_num)]; ring
    rw [e2, e1]; ring


variable {inst}

theorem Ntail_eq (s : State inst) (i : ℤ) :
    Ntail inst s i = ∑ Q ∈ s.copies, if i ≤ s.q Q then costQ inst Q * (2 : ℝ) ^ (-s.q Q) else 0 := by
  unfold Ntail; rw [Finset.sum_filter]

theorem costQ_pos (Q : Copy inst) : 0 < costQ inst Q := c_pos inst Q.2

theorem Ntail_nonneg (s : State inst) (i : ℤ) : 0 ≤ Ntail inst s i := by
  rw [Ntail_eq]
  apply Finset.sum_nonneg; intro Q _
  split_ifs
  · have := costQ_pos Q; positivity
  · exact le_rfl

/-- the weighted sum over a window of cutoffs -/
theorem window_sum (s : State inst) (hne : s.copies.Nonempty) (m : ℤ)
    (hm : ∀ Q ∈ s.copies, m ≤ s.q Q) (b : ℤ) (hb : ∀ Q ∈ s.copies, s.q Q ≤ b) (M : ℕ) :
    ∑ Q ∈ s.copies, costQ inst Q * (2 - (1 / 2 : ℝ) ^ M) ≤
      ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ i * Ntail inst s i := by
  simp_rw [Ntail_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro Q hQ
  have hmQ := hm Q hQ
  have hQb := hb Q hQ
  have h1 : ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ i * (if i ≤ s.q Q then costQ inst Q * (2 : ℝ) ^ (-s.q Q) else 0)
      = costQ inst Q * (2:ℝ) ^ (-s.q Q) * ∑ i ∈ Finset.Icc (m - M) (s.q Q), (2 : ℝ) ^ i := by
    rw [Finset.mul_sum]
    have : Finset.Icc (m - M) (s.q Q) = (Finset.Icc (m - M) b).filter (fun i => i ≤ s.q Q) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
    rw [this, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> ring
  rw [h1]
  have hn : s.q Q = (m - M) + ((s.q Q - (m - M)).toNat : ℕ) := by omega
  have h2 := geomZ (m - M) (s.q Q - (m - M)).toNat
  rw [← hn] at h2
  rw [h2]
  have e1 : (2 : ℝ) ^ (-s.q Q) * (2 ^ (s.q Q + 1) - 2 ^ (m - M)) = 2 - 2 ^ (m - M - s.q Q) := by
    rw [mul_sub, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    have : -s.q Q + (s.q Q + 1) = 1 := by ring
    rw [this]; simp; ring_nf
  have e2 : (2 : ℝ) ^ (m - M - s.q Q) ≤ (1 / 2) ^ M := by
    have : (1 / 2 : ℝ) ^ M = 2 ^ (-(M : ℤ)) := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [this]
    apply zpow_le_zpow_right₀ (by norm_num)
    omega
  have hc := costQ_pos Q
  calc costQ inst Q * (2 - (1 / 2 : ℝ) ^ M) ≤ costQ inst Q * (2 - 2 ^ (m - M - s.q Q)) :=
        mul_le_mul_of_nonneg_left (by linarith) hc.le
    _ = _ := by rw [← e1]; ring

theorem retained_le (A : Finset (Fin inst.u)) (hAne : A.Nonempty)
    (s : State inst) (K : ℝ) (hK0 : 0 ≤ K) (hA' : s.active = A)
    (hK : ∀ i : ℤ, Ntail inst s i ≤ K * inst.g i A) :
    ∑ Q ∈ s.copies, costQ inst Q ≤ K * (1 + Real.log (inst.maxLoad A : ℝ)) * inst.OPT A := by
  by_cases hne : s.copies.Nonempty
  · by_contra hcon
    push_neg at hcon
    set R := K * (1 + Real.log (inst.maxLoad A : ℝ)) * inst.OPT A with hR
    set Cs := ∑ Q ∈ s.copies, costQ inst Q with hCs
    have hCpos : 0 < Cs := Finset.sum_pos (fun Q _ => costQ_pos Q) hne
    obtain ⟨m, hm⟩ : ∃ m, ∀ Q ∈ s.copies, m ≤ s.q Q :=
      ⟨s.copies.inf' hne s.q, fun Q hQ => Finset.inf'_le _ hQ⟩
    obtain ⟨b, hb⟩ : ∃ b, ∀ Q ∈ s.copies, s.q Q ≤ b :=
      ⟨s.copies.sup' hne s.q, fun Q hQ => Finset.le_sup' _ hQ⟩
    -- upper bound for every M
    have hup : ∀ M : ℕ, (2 - (1 / 2 : ℝ) ^ M) * Cs ≤ 2 * R := by
      intro M
      have h1 := window_sum s hne m hm b hb M
      have h2 : ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ i * Ntail inst s i ≤
          ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ i * (K * inst.g i A) :=
        Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hK i) (by positivity))
      have h3 := DynSetCover.lemma_4_10 inst A hAne (Finset.Icc (m - M) b)
      have h4 : ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ i * (K * inst.g i A) =
          2 * K * ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ (i - 1) * inst.g i A := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [zpow_sub₀ (by norm_num)]; ring
      have h5 : ∑ Q ∈ s.copies, costQ inst Q * (2 - (1 / 2 : ℝ) ^ M) = (2 - (1 / 2 : ℝ) ^ M) * Cs := by
        rw [hCs, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      rw [h5] at h1
      have h6 : 2 * K * ∑ i ∈ Finset.Icc (m - M) b, (2 : ℝ) ^ (i - 1) * inst.g i A ≤
          2 * K * ((1 + Real.log (inst.maxLoad A : ℝ)) * inst.OPT A) :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h7 : 2 * R = 2 * K * ((1 + Real.log (inst.maxLoad A : ℝ)) * inst.OPT A) := by rw [hR]; ring
      linarith
    obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < (2 * (Cs - R)) / Cs by
      apply div_pos (by linarith) hCpos) (show (1 / 2 : ℝ) < 1 by norm_num)
    have := hup M
    rw [lt_div_iff₀ hCpos] at hM
    nlinarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne]; simp only [Finset.sum_empty]
    have : 0 ≤ inst.OPT A := by
      unfold Instance.OPT; rw [Finset.le_inf'_iff]
      intro T _; exact Finset.sum_nonneg (fun s _ => (c_pos inst s).le)
    have h2 : 0 ≤ Real.log (inst.maxLoad A : ℝ) := Real.log_natCast_nonneg _
    positivity

end DynSetCover.Dev.P61

namespace DynSetCover

open Dev.P61 in
theorem chk_proposition_6_1 (inst : Instance) (N : ℕ) (hN : 2 ≤ N) (ce : Fin inst.u → Fin inst.m)
    (hce : inst.IsCheapest ce) (s : State inst) (hs : IsBoundary inst N ce s) (K : ℝ)
    (hK : ∀ i : ℤ, Ntail inst s i ≤ K * inst.g i s.active) :
    (s.active.Nonempty →
      inst.cost0 (physCover inst s) ≤
        2 * K * (1 + Real.log (inst.maxLoad s.active : ℝ)) * inst.OPT0 s.active) ∧
    (s.active = ∅ → s.copies = ∅) := by
  constructor
  · intro hA
    obtain ⟨i, hi⟩ := g_pos_exists inst s.active hA
    have hK0 : 0 ≤ K := by
      have h1 := hK i
      have h2 := Ntail_nonneg s i
      by_contra hneg
      push_neg at hneg
      have : K * inst.g i s.active < 0 := mul_neg_of_neg_of_pos hneg hi
      linarith
    have h1 := retained_le s.active hA s K hK0 rfl hK
    have h2 : inst.cost0 (physCover inst s) ≤ ∑ Q ∈ s.copies, costQ inst Q := by
      unfold Instance.cost0 physCover
      calc ∑ x ∈ s.copies.image Prod.snd, inst.c0 x ≤ ∑ Q ∈ s.copies, inst.c0 Q.2 :=
            Finset.sum_image_le_of_nonneg (fun _ _ => (inst.c0_pos _).le)
        _ ≤ _ := Finset.sum_le_sum (fun Q _ => c0_le_c inst Q.2)
    have h3 := OPT_le inst s.active
    have h4 : 0 ≤ K * (1 + Real.log (inst.maxLoad s.active : ℝ)) := by
      have := Real.log_natCast_nonneg (inst.maxLoad s.active); positivity
    calc _ ≤ K * (1 + Real.log (inst.maxLoad s.active : ℝ)) * inst.OPT s.active := h2.trans h1
      _ ≤ K * (1 + Real.log (inst.maxLoad s.active : ℝ)) * (2 * inst.OPT0 s.active) :=
          mul_le_mul_of_nonneg_left h3 h4
      _ = _ := by ring
  · intro hA
    by_contra hne
    rw [← ne_eq, ← Finset.nonempty_iff_ne_empty] at hne
    set i := s.copies.inf' hne s.q with hi
    have hg : inst.g i s.active = 0 := by
      have h1 : inst.g i s.active ≤ ((inst.above s.active i).card : ℝ) := by
        simpa using g_le_aux inst i s.active ∅
      have h2 : inst.above s.active i = ∅ := by
        rw [hA]; simp [Instance.above]
      rw [h2] at h1; simp at h1
      exact le_antisymm h1 (g_nonneg inst i s.active)
    have h1 := hK i
    rw [hg, mul_zero] at h1
    obtain ⟨Q, hQ⟩ := hne
    have : 0 < Ntail inst s i := by
      rw [Ntail_eq]
      have hle : ∀ Q' ∈ s.copies, 0 ≤ (if i ≤ s.q Q' then costQ inst Q' * (2:ℝ) ^ (-s.q Q') else 0) := by
        intro Q' _; split_ifs
        · have := costQ_pos Q'; positivity
        · exact le_rfl
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum hle hQ)
      have : i ≤ s.q Q := Finset.inf'_le _ hQ
      rw [if_pos this]
      have := costQ_pos Q; positivity
    linarith

end DynSetCover
end

theorem solution : type_of% @DynSetCover.chk_proposition_6_1 := @DynSetCover.chk_proposition_6_1
