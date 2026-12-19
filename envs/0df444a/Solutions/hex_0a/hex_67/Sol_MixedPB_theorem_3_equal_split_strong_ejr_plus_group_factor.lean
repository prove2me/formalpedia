-- Prove2me | solution 1 for MixedPB.theorem_3_equal_split_strong_ejr_plus_group_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:22:26.305581+00:00
-- url     : https://prove2.me/submissions/24a6827b-f054-4a86-8753-714e7a5780d2

import Theorems.hex_8f.hex_be.Thm_MixedPB_mes_strong_rate_potential
import Theorems.hex_bf.hex_c2.Thm_MixedPB_mes_run_monotone
import Theorems.hex_fc.hex_ee.Thm_MixedPB_equal_split_low_support_payments_lt_rejected_cost
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_8d.hex_c8.Def_MixedPB_MinShare
import Definitions.hex_c9.hex_60.Def_MixedPB_GeneralSatisfaction

set_option autoImplicit false

namespace MixedPB.T3StrongM

open MixedPB
open scoped BigOperators

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Strong weight for cost satisfaction. -/
noncomputable def w (I : Instance n P) (N' : Finset (Fin n)) (p q : P) : ℝ :=
  I.cost q * min (I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q))
    (I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p))

theorem w_nonneg (I : Instance n P) (N' : Finset (Fin n)) (p q : P) : 0 ≤ w I N' p q := by
  unfold w
  apply mul_nonneg (I.cost_pos q).le
  apply le_min <;> apply div_nonneg (I.cost_pos _).le <;>
    exact mul_nonneg (Nat.cast_nonneg _) (I.cost_pos _).le

/-- `w(q) = c(q) / max(|N' ∩ N_q|, |N' ∩ N_p|)` in reciprocal form. -/
theorem w_eq (I : Instance n P) (N' : Finset (Fin n)) (p q : P) :
    w I N' p q = I.cost q * min (1 / ((N' ∩ supporters I q).card : ℝ))
      (1 / ((N' ∩ supporters I p).card : ℝ)) := by
  unfold w
  have hq := (I.cost_pos q).ne'
  have hp := (I.cost_pos p).ne'
  congr 2
  · rcases Nat.eq_zero_or_pos (N' ∩ supporters I q).card with h | h
    · simp [h]
    · field_simp
  · rcases Nat.eq_zero_or_pos (N' ∩ supporters I p).card with h | h
    · simp [h]
    · field_simp

theorem vs_eq_sum (I : Instance n P) (f : P → ℝ) (i : Fin n) (S : Finset P) :
    voterSatisfaction I f i S = ∑ q ∈ S ∩ I.approvals i, f q := by
  unfold voterSatisfaction
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]

theorem vs_nonneg (I : Instance n P) (f : P → ℝ) (hf : ∀ q, 0 ≤ f q) (i : Fin n) (S : Finset P) :
    0 ≤ voterSatisfaction I f i S := by
  unfold voterSatisfaction
  exact Finset.sum_nonneg fun q _ => by split_ifs <;> simp [hf q]

theorem vs_insert (I : Instance n P) (f : P → ℝ) (i : Fin n) (S : Finset P) (p : P)
    (hp : p ∉ S) :
    voterSatisfaction I f i (insert p S) =
      voterSatisfaction I f i S + (if p ∈ I.approvals i then f p else 0) := by
  unfold voterSatisfaction
  rw [Finset.sum_insert hp, add_comm]

theorem vs_mono (I : Instance n P) (f : P → ℝ) (hf : ∀ q, 0 ≤ f q) (i : Fin n)
    {S T : Finset P} (h : S ⊆ T) :
    voterSatisfaction I f i S ≤ voterSatisfaction I f i T := by
  unfold voterSatisfaction
  exact Finset.sum_le_sum_of_subset_of_nonneg h
    (fun q _ _ => by split_ifs <;> simp [hf q])

/-- Low-support Equal-Split payments of voter `i`, relative to the threshold `k`. -/
noncomputable def low (I : Instance n P) (pre : Finset P) (k : ℕ) (i : Fin n) : ℝ :=
  ∑ q ∈ (pre.filter fun q => (supporters I q).card < k) ∩ I.approvals i,
    I.cost q / ((supporters I q).card : ℝ)

theorem low_nonneg (I : Instance n P) (pre : Finset P) (k : ℕ) (i : Fin n) :
    0 ≤ low I pre k i :=
  Finset.sum_nonneg fun q _ => div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

/-- The total low-support payment is below the cost of any project Greedy rejected whose
support is at least the threshold. -/
theorem low_total_lt (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre : Finset P) (hgreedy : IsGreedyOutcome I v B_G ∅ pre) (k : ℕ) (x : P) (hx : x ∉ pre)
    (hk : k ≤ (supporters I x).card) (N' : Finset (Fin n)) :
    ∑ i ∈ N', low I pre k i < I.cost x := by
  have h := equal_split_low_support_payments_lt_rejected_cost I v B_G ∅ pre hgreedy
    (by simp [costSet]; exact hBG) x hx
  rw [Finset.sdiff_empty] at h
  refine lt_of_le_of_lt ?_ h
  calc ∑ i ∈ N', low I pre k i ≤ ∑ i : Fin n, low I pre k i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => low_nonneg I pre k i)
    _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold low
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro q hq
          simp only [Finset.mem_inter, Finset.mem_filter] at hq ⊢
          exact ⟨⟨hq.1.1, by omega⟩, hq.2⟩
        · intro q _ _; exact div_nonneg (I.cost_pos q).le (Nat.cast_nonneg _)

/-- Equal-Split payment of a group member is covered by her strong pre-selection weight plus her
low-support payments. -/
theorem pay_le (I : Instance n P) (pre : Finset P) (N' : Finset (Fin n)) (p : P)
    (hnp : 0 < (N' ∩ supporters I p).card) (i : Fin n) (hi : i ∈ N') :
    equalSplitPayment I pre i ≤ voterSatisfaction I (w I N' p) i pre +
      low I pre (N' ∩ supporters I p).card i := by
  unfold equalSplitPayment low
  rw [vs_eq_sum]
  have hsplit : (pre.filter fun q => (supporters I q).card < (N' ∩ supporters I p).card) ∩
      I.approvals i = (pre ∩ I.approvals i).filter
        fun q => (supporters I q).card < (N' ∩ supporters I p).card := by
    ext q; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  rw [hsplit, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  have hqi : q ∈ I.approvals i := (Finset.mem_inter.1 hq).2
  have hw0 := w_nonneg I N' p q
  split_ifs with hlow
  · linarith
  · push Not at hlow
    rw [add_zero, w_eq]
    have hmem : i ∈ N' ∩ supporters I q := by
      rw [Finset.mem_inter]
      exact ⟨hi, by simp [supporters, hqi]⟩
    have hk1 : 0 < (N' ∩ supporters I q).card := Finset.card_pos.2 ⟨i, hmem⟩
    have hk2 : (N' ∩ supporters I q).card ≤ (supporters I q).card :=
      Finset.card_le_card Finset.inter_subset_right
    have hNq : (0 : ℝ) < (supporters I q).card := by
      exact_mod_cast lt_of_lt_of_le hk1 hk2
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (I.cost_pos q).le
    apply le_min
    · apply one_div_le_one_div_of_le (by exact_mod_cast hk1); exact_mod_cast hk2
    · apply one_div_le_one_div_of_le (by exact_mod_cast hnp); exact_mod_cast hlow

/-- Refined payment bound: a low-support project still contributes `c(q)/m` to the strong
weight, so only a `1 - 1/m` fraction of the low-support payments is uncovered. -/
theorem pay_le' (I : Instance n P) (pre : Finset P) (N' : Finset (Fin n)) (p : P)
    (hnp : 0 < (N' ∩ supporters I p).card) (i : Fin n) (hi : i ∈ N') :
    equalSplitPayment I pre i ≤ voterSatisfaction I (w I N' p) i pre +
      (1 - 1 / ((N' ∩ supporters I p).card : ℝ)) * low I pre (N' ∩ supporters I p).card i := by
  unfold equalSplitPayment low
  rw [vs_eq_sum]
  have hsplit : (pre.filter fun q => (supporters I q).card < (N' ∩ supporters I p).card) ∩
      I.approvals i = (pre ∩ I.approvals i).filter
        fun q => (supporters I q).card < (N' ∩ supporters I p).card := by
    ext q; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
  rw [hsplit, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q hq => ?_
  have hqi : q ∈ I.approvals i := (Finset.mem_inter.1 hq).2
  have hmem : i ∈ N' ∩ supporters I q := by
    rw [Finset.mem_inter]
    exact ⟨hi, by simp [supporters, hqi]⟩
  have hk1 : 0 < (N' ∩ supporters I q).card := Finset.card_pos.2 ⟨i, hmem⟩
  have hk2 : (N' ∩ supporters I q).card ≤ (supporters I q).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hNq : (1 : ℝ) ≤ (supporters I q).card := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.2 (by omega))
  have hk1R : (0 : ℝ) < (N' ∩ supporters I q).card := by exact_mod_cast hk1
  have hk2R : ((N' ∩ supporters I q).card : ℝ) ≤ (supporters I q).card := by exact_mod_cast hk2
  have hM : (1 : ℝ) ≤ (N' ∩ supporters I p).card := by exact_mod_cast hnp
  have hc := I.cost_pos q
  split_ifs with hlow
  · rw [w_eq]
    set a : ℝ := ((supporters I q).card : ℝ)
    set M : ℝ := ((N' ∩ supporters I p).card : ℝ)
    have hmin : 1 / (M * a) ≤ min (1 / ((N' ∩ supporters I q).card : ℝ)) (1 / M) := by
      apply le_min
      · apply one_div_le_one_div_of_le hk1R; nlinarith
      · apply one_div_le_one_div_of_le (by positivity); nlinarith
    have e : I.cost q / a = I.cost q * (1 / (M * a)) + (1 - 1 / M) * (I.cost q / a) := by
      field_simp; ring
    have := mul_le_mul_of_nonneg_left hmin hc.le
    linarith
  · push Not at hlow
    rw [mul_zero, add_zero, w_eq]
    have hNq0 : (0 : ℝ) < (supporters I q).card := by linarith
    rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ hc.le
    apply le_min
    · apply one_div_le_one_div_of_le hk1R; exact hk2R
    · apply one_div_le_one_div_of_le (by exact_mod_cast hnp); exact_mod_cast hlow

/-- `c - ℓ ≤ min (max 0 X) c` whenever `c - ℓ ≤ X` and `ℓ ≥ 0`. -/
theorem term_ge (X c l : ℝ) (hl : 0 ≤ l) (h : c - l ≤ X) : c - l ≤ min (max 0 X) c :=
  le_min (le_trans h (le_max_right _ _)) (by linarith)

end MixedPB.T3StrongM

open MixedPB MixedPB.T3StrongM in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (v : GreedyVariant) (B_G : ℝ) (hBG : 0 ≤ B_G)
    (pre Pstar : Finset P) (α αE : ℝ) (π b : Fin n → ℝ)
    (hgreedy : IsGreedyOutcome I v B_G ∅ pre)
    (hequal : IsEqualSplitPayment I pre π)
    (hprofile : IsPreallocationProfile I pre α π b)
    (hmin : IsMinimumVoterBudgetShare I π b αE)
    (hmes : IsCostMESOutcome I pre b Pstar) :
    ∀ p ∉ Pstar, ∀ N' : Finset (Fin n), (N' ∩ supporters I p).Nonempty →
      ∃ i ∈ N',
        αE * (((N' ∩ supporters I p).card : ℝ) / (2 * ((N' ∩ supporters I p).card : ℝ) - 1)) *
            I.budget / (n : ℝ) <
          ∑ q ∈ (insert p Pstar) ∩ I.approvals i,
            strongEJRTerm I ⟨I.cost, I.cost_pos⟩ N' p q := by
  intro p hp N' hne
  by_contra hcon
  push Not at hcon
  obtain ⟨L, ⟨hL1, _⟩, hα⟩ := hmin
  obtain ⟨u, hrun, hterm, hch⟩ := hmes
  subst hch
  have hb0 : ∀ i, 0 ≤ b i := hprofile.2.2.1.1
  have hπ : π = equalSplitPayment I pre := hequal
  subst hπ
  have hnp : 0 < (N' ∩ supporters I p).card := Finset.card_pos.2 hne
  have hnpR : (0 : ℝ) < (N' ∩ supporters I p).card := by exact_mod_cast hnp
  have hM1 : (1 : ℝ) ≤ (N' ∩ supporters I p).card := by exact_mod_cast hnp
  set M : ℝ := ((N' ∩ supporters I p).card : ℝ) with hMdef
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 1 - 1 / M := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = 1 + κ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by
    rw [hκ, sub_nonneg, div_le_one hnpR]; exact hM1
  have hlam1 : 1 ≤ lam := by linarith
  have hlam0 : 0 < lam := by linarith
  have hpre_u : pre ⊆ u.chosen :=
    (mes_run_monotone I I.cost (fun q => (I.cost_pos q).le) _ _ hrun hb0).1
  have hppre : p ∉ pre := fun h => hp (hpre_u h)
  have hnpNp : (N' ∩ supporters I p).card ≤ (supporters I p).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hnR : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hthr : αE * (M / (2 * M - 1)) * I.budget / (n : ℝ) = L / lam := by
    rw [hα, hlam, hκ]
    have := I.budget_pos
    have h2M : 0 < 2 * M - 1 := by linarith
    field_simp
    ring
  have hS : ∀ i ∈ N', voterSatisfaction I (w I N' p) i (insert p u.chosen) ≤ L / lam := by
    intro i hi
    have h := hcon i hi
    rw [hthr] at h
    rw [vs_eq_sum]
    exact h
  have hSlam : ∀ i ∈ N', ∀ X : ℝ, X ≤ voterSatisfaction I (w I N' p) i (insert p u.chosen) →
      lam * X ≤ L := by
    intro i hi X hX
    have := hS i hi
    calc lam * X ≤ lam * (L / lam) := mul_le_mul_of_nonneg_left (hX.trans this) hlam0.le
      _ = L := by field_simp
  have hw0 := w_nonneg I N' p
  refine mes_strong_rate_potential I I.cost I.cost_pos pre b hb0 u hrun hterm p hp N' lam
    hlam0.le ?_ ?_
  · show I.cost p ≤ ∑ i ∈ N' ∩ supporters I p, min (max 0 (b i - lam *
      (voterSatisfaction I (w I N' p) i u.chosen - voterSatisfaction I (w I N' p) i pre)))
      (lam * w I N' p p)
    have hwp : M * w I N' p p = I.cost p := by
      rw [hMdef, w_eq, min_self]; field_simp
    have hlow := low_total_lt I v B_G hBG pre hgreedy _ p hppre hnpNp (N' ∩ supporters I p)
    calc I.cost p ≤ ∑ i ∈ N' ∩ supporters I p,
          (lam * w I N' p p - κ * low I pre (N' ∩ supporters I p).card i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have e : ((N' ∩ supporters I p).card : ℝ) * (lam * w I N' p p) = lam * I.cost p := by
            rw [← hwp, hMdef]; ring
          rw [e, hlam]
          nlinarith [mul_le_mul_of_nonneg_left hlow.le hκ0]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi =>
            term_ge _ _ _ (mul_nonneg hκ0 (low_nonneg _ _ _ _)) ?_
          have hiN : i ∈ N' := (Finset.mem_inter.1 hi).1
          have hip : p ∈ I.approvals i := by
            have := (Finset.mem_inter.1 hi).2; simpa [supporters] using this
          have h1 := hSlam i hiN (voterSatisfaction I (w I N' p) i u.chosen + w I N' p p)
            (by rw [vs_insert I _ i _ p hp, if_pos hip])
          have h2 := hL1 i
          have h3 := pay_le' I pre N' p hnp i hiN
          rw [← hκ] at h3
          have h4 := vs_nonneg I (w I N' p) hw0 i pre
          have h5 : lam * (voterSatisfaction I (w I N' p) i u.chosen -
              voterSatisfaction I (w I N' p) i pre) =
              lam * (voterSatisfaction I (w I N' p) i u.chosen + w I N' p p) - lam * w I N' p p -
                voterSatisfaction I (w I N' p) i pre -
                κ * voterSatisfaction I (w I N' p) i pre := by rw [hlam]; ring
          have h6 := mul_nonneg hκ0 h4
          rw [h5]
          linarith
  · intro q hqu hqpre hneq hA
    show I.cost q ≤ ∑ i ∈ N' ∩ supporters I q, min (max 0 (b i - lam *
      (voterSatisfaction I (w I N' p) i (u.chosen.erase q) -
        voterSatisfaction I (w I N' p) i pre))) (lam * w I N' p q)
    have hkq : 0 < (N' ∩ supporters I q).card := Finset.card_pos.2 hneq
    have hkqR : (0 : ℝ) < (N' ∩ supporters I q).card := by exact_mod_cast hkq
    have hcq := (I.cost_pos q).ne'
    have hcp := (I.cost_pos p).ne'
    have hA' : 1 / ((N' ∩ supporters I q).card : ℝ) ≤ 1 / ((N' ∩ supporters I p).card : ℝ) := by
      have e1 : I.cost q / (((N' ∩ supporters I q).card : ℝ) * I.cost q) =
          1 / ((N' ∩ supporters I q).card : ℝ) := by field_simp
      have e2 : I.cost p / (((N' ∩ supporters I p).card : ℝ) * I.cost p) =
          1 / ((N' ∩ supporters I p).card : ℝ) := by field_simp
      rw [← e1, ← e2]; exact hA
    have hle : ((N' ∩ supporters I p).card : ℝ) ≤ (N' ∩ supporters I q).card :=
      (one_div_le_one_div hkqR hnpR).1 hA'
    have hleN : (N' ∩ supporters I p).card ≤ (supporters I q).card := by
      have : (N' ∩ supporters I p).card ≤ (N' ∩ supporters I q).card := by exact_mod_cast hle
      exact this.trans (Finset.card_le_card Finset.inter_subset_right)
    have hwq : ((N' ∩ supporters I q).card : ℝ) * w I N' p q = I.cost q := by
      rw [w_eq, min_eq_left hA']; field_simp
    have hlow := low_total_lt I v B_G hBG pre hgreedy _ q hqpre hleN (N' ∩ supporters I q)
    calc I.cost q ≤ ∑ i ∈ N' ∩ supporters I q,
          (lam * w I N' p q - κ * low I pre (N' ∩ supporters I p).card i) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
          have e : ((N' ∩ supporters I q).card : ℝ) * (lam * w I N' p q) = lam * I.cost q := by
            rw [← hwq]; ring
          rw [e, hlam]
          nlinarith [mul_le_mul_of_nonneg_left hlow.le hκ0]
      _ ≤ _ := by
          refine Finset.sum_le_sum fun i hi =>
            term_ge _ _ _ (mul_nonneg hκ0 (low_nonneg _ _ _ _)) ?_
          have hiN : i ∈ N' := (Finset.mem_inter.1 hi).1
          have hiq : q ∈ I.approvals i := by
            have := (Finset.mem_inter.1 hi).2; simpa [supporters] using this
          have hsplit : voterSatisfaction I (w I N' p) i u.chosen =
              voterSatisfaction I (w I N' p) i (u.chosen.erase q) + w I N' p q := by
            conv_lhs => rw [← Finset.insert_erase hqu]
            rw [vs_insert I _ i _ q (Finset.notMem_erase q _), if_pos hiq]
          have h1 := hSlam i hiN (voterSatisfaction I (w I N' p) i (u.chosen.erase q) + w I N' p q)
            (by rw [← hsplit]; exact vs_mono I _ hw0 i (Finset.subset_insert _ _))
          have h2 := hL1 i
          have h3 := pay_le' I pre N' p hnp i hiN
          rw [← hκ] at h3
          have h4 := vs_nonneg I (w I N' p) hw0 i pre
          have h5 : lam * (voterSatisfaction I (w I N' p) i (u.chosen.erase q) -
              voterSatisfaction I (w I N' p) i pre) =
              lam * (voterSatisfaction I (w I N' p) i (u.chosen.erase q) + w I N' p q) -
                lam * w I N' p q - voterSatisfaction I (w I N' p) i pre -
                κ * voterSatisfaction I (w I N' p) i pre := by rw [hlam]; ring
          have h6 := mul_nonneg hκ0 h4
          rw [h5]
          linarith
