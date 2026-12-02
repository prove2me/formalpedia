-- Prove2me | solution 2 for CountingLinExt33.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @ogiekako
-- created : 2026-12-01T14:39:32.441+00:00
-- url     : https://prove2.me/submissions/b1abbd78-81fc-4d52-b6e3-a07095254f02

import Mathlib
import Definitions.hex_51.hex_46.Def_CountingLinExt33_OddBankDP
import Theorems.hex_15.hex_18.Thm_CountingLinExt33_lemma_3
import Theorems.hex_7e.hex_6a.Thm_CountingLinExt33_neighborhood_split
import Theorems.hex_c5.hex_0a.Thm_CountingLinExt33_state_count
import Theorems.hex_67.hex_fd.Thm_CountingLinExt33_binomial_chain
import Theorems.hex_a9.hex_7b.Thm_CountingLinExt33_countsInStarTime_of_time_only
import Theorems.hex_9f.hex_63.Thm_CountingLinExt33_order_ideal_dp
import Theorems.hex_f6.hex_10.Thm_CountingLinExt33_eq_2
import Theorems.hex_df.hex_3c.Thm_CountingLinExt33_theorem_2_bounds

set_option autoImplicit false
set_option maxHeartbeats 2000000



/-!
# Proof of `CountingLinExt33.deadline_dp_time` (`Solutions/DeadlineDPTimeMain.lean`)

Combines Proved `lemma_3`, `OddBankDP.twoStageProg`, `OddBankDP.postInnerProg`,
Proved `neighborhood_split`, `state_count`, `binomial_chain`, and `countsInStarTime_of_time_only`
to prove `CountingLinExt33.deadline_dp_time`.
-/

namespace DeadlineDPTimeMain

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM OrderPrep DualizeAndDP OddBankDP
open scoped Classical

/-! ## Helper Lemmas -/

lemma nat_add_two_le_two_pow (n : ℕ) : n + 2 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ k ih =>
    have h1 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by ring
    omega

lemma logLen_valBound_le (n : ℕ) : logLen (valBound n) ≤ 40 * (n + 1) ^ 2 := by
  unfold logLen valBound
  have hpow : (n + 2) ^ (3 * n + 8) ≤ 2 ^ ((n + 1) * (3 * n + 8)) := by
    calc (n + 2) ^ (3 * n + 8) ≤ (2 ^ (n + 1)) ^ (3 * n + 8) :=
          Nat.pow_le_pow_left (nat_add_two_le_two_pow n) _
      _ = 2 ^ ((n + 1) * (3 * n + 8)) := (Nat.pow_mul 2 (n + 1) (3 * n + 8)).symm
  have hlt : 10000 * (n + 2) ^ (3 * n + 8) < 2 ^ ((n + 1) * (3 * n + 8) + 14) := by
    have h1 : 2 ^ ((n + 1) * (3 * n + 8) + 14) = 2 ^ ((n + 1) * (3 * n + 8)) * 2 ^ 14 := by
      rw [Nat.pow_add]
    have h2 : 1 ≤ 2 ^ ((n + 1) * (3 * n + 8)) := Nat.one_le_two_pow
    have h3 : 2 ^ 14 = 16384 := by decide
    nlinarith
  have hsz : Nat.size (10000 * (n + 2) ^ (3 * n + 8)) ≤ (n + 1) * (3 * n + 8) + 14 :=
    Nat.size_le.mpr hlt
  have hquad : (n + 1) * (3 * n + 8) + 15 ≤ 40 * (n + 1) ^ 2 := by nlinarith
  omega

lemma comparability_dualOrder {n : ℕ} (P : PartialOrder (Fin n)) :
    comparability (dualOrder P) = comparability P := by
  ext u v
  simp only [comparability, dualOrder]
  exact or_comm

lemma outputIs_indicator_getD {n : ℕ} {B : Finset (Fin n)} {rest : List ℕ} {mem : ℕ → ℕ}
    (hout : OutputIs mem (indicator B ++ rest)) (v : Fin n) :
    mem v.val = if v ∈ B then 1 else 0 := by
  have hvlt : v.val < (indicator B).length := by simp [indicator]
  have hlt : v.val < (indicator B ++ rest).length := by
    rw [List.length_append]; omega
  rw [hout v.val hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left hvlt]
  unfold indicator
  simp [List.getElem?_eq_getElem, v.isLt]

lemma maxAntichain_neighbors {n : ℕ} {P : PartialOrder (Fin n)} {B : Finset (Fin n)}
    (hmax : IsMaximumAntichain P B) :
    graphNeighbors (comparability P) B = Finset.univ \ B := by
  ext x
  simp only [graphNeighbors, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  constructor
  · rintro ⟨b, hbB, hadj⟩ hxB
    rcases hadj with hlt | hlt
    · exact hmax.1 b hbB x hxB hlt
    · exact hmax.1 x hxB b hbB hlt
  · intro hxB
    by_contra hno
    push_neg at hno
    have hant : Antichain P (insert x B) := by
      intro u hu v hv huv
      simp only [Finset.mem_insert] at hu hv
      rcases hu with rfl | huB <;> rcases hv with rfl | hvB
      · exact @lt_irrefl _ P.toPreorder _ huv
      · exact hno v hvB (Or.inr huv)
      · exact hno u huB (Or.inl huv)
      · exact hmax.1 u huB v hvB huv
    have hle : (insert x B).card ≤ width P := by
      unfold width
      exact Finset.le_sup (f := Finset.card) (by simp [hant])
    rw [Finset.card_insert_of_notMem hxB, hmax.2] at hle
    omega

lemma width_le_n {n : ℕ} (P : PartialOrder (Fin n)) : width P ≤ n := by
  unfold width
  apply Finset.sup_le
  intro s _
  have := Finset.card_le_univ s
  simpa using this

lemma totalStates_le_of_maxAntichain {n : ℕ} {P P' : PartialOrder (Fin n)} {B : Finset (Fin n)}
    (hP' : P' = P ∨ P' = dualOrder P)
    (hmax : IsMaximumAntichain P B)
    (hcard : 2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card) :
    totalStates P' B ≤ (n + 1) * (2 ^ (n - width P) * Nat.choose n (n - width P)) := by
  have hcomp : comparability P' = comparability P := by
    rcases hP' with rfl | rfl
    · rfl
    · exact comparability_dualOrder P
  have hB' : Antichain P' B := by
    rcases hP' with rfl | rfl
    · exact hmax.1
    · exact (duality n P B).2.1.mpr hmax.1
  let R := graphNeighbors (comparability P') B
  have hR_eq : R = Finset.univ \ B := by
    dsimp only [R]; rw [hcomp]; exact maxAntichain_neighbors hmax
  have hC_eq : (Finset.univ \ (B ∪ R) : Finset (Fin n)) = ∅ := by
    rw [hR_eq]; ext x; simp
  have hsp : IsStarPartition (comparability P') ∅ ∅ := ⟨by simp, by simp, by simp⟩
  have hsc := (state_count n P' B R ∅ hB' rfl hC_eq.symm ∅ hsp).2
  have hbip : blockIdealProduct P' ∅ = 1 := by simp [blockIdealProduct]
  rw [hbip, mul_one] at hsc
  have hns := neighborhood_split n P' B hB'
  have hR_card_split : R.card = (lowerCore P' B).card + (upperCore P' B).card := by
    dsimp only [R]; rw [← hns.2.1, Finset.card_union_of_disjoint hns.2.2]
  have hR_card : R.card = n - width P := by
    rw [hR_eq, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hmax.2]
  have hBR_eq : B.card + R.card = n := by
    have := width_le_n P
    rw [hmax.2, hR_card]; omega
  have hbc := (binomial_chain n B.card R.card (upperCore P' B).card (by omega) (by omega)).2.2
  have hbc1 := (binomial_chain n B.card R.card (upperCore P' B).card (by omega) (by omega)).1
  have hch_le : Nat.choose (B.card + 2 * (upperCore P' B).card + 1) (2 * (upperCore P' B).card + 1) ≤
      (n + 1) * Nat.choose n (n - width P) := by
    calc Nat.choose (B.card + 2 * (upperCore P' B).card + 1) (2 * (upperCore P' B).card + 1)
        ≤ Nat.choose (B.card + R.card + 1) (R.card + 1) := hbc1
      _ ≤ (n + 1) * Nat.choose (B.card + R.card) R.card := hbc
      _ = (n + 1) * Nat.choose n (n - width P) := by rw [hBR_eq, hR_card]
  calc totalStates P' B
      ≤ 2 ^ R.card * Nat.choose (B.card + 2 * (upperCore P' B).card + 1) (2 * (upperCore P' B).card + 1) := hsc
    _ ≤ 2 ^ (n - width P) * ((n + 1) * Nat.choose n (n - width P)) := by
        rw [hR_card]; exact Nat.mul_le_mul_left _ hch_le
    _ = (n + 1) * (2 ^ (n - width P) * Nat.choose n (n - width P)) := by ring

/-! ## Main Theorem Proof -/

def preDeadlineDP : Stmt :=
  .seq progSaveOrderToOdd (.seq progCopyOddToEven progShiftOddToQuadOdd)

lemma preDeadlineDP_len : preDeadlineDP.len = 127 := by
  simp only [preDeadlineDP, Stmt.len, progSaveOrderToOdd_len, progCopyOddToEven_len, progShiftOddToQuadOdd_len]

lemma extensionCount_le_valBound' {n : ℕ} (P : PartialOrder (Fin n)) :
    extensionCount P ≤ valBound n := by
  have h1 : extensionCount P ≤ Nat.factorial n := by
    unfold extensionCount
    have hsub : (@FCP.Order.LinearExtensions (Fin n) _ P) ⊆ Set.univ := Set.subset_univ _
    calc (@FCP.Order.LinearExtensions (Fin n) _ P).ncard
        ≤ (Set.univ : Set (Fin n ≃ Fin (Fintype.card (Fin n)))).ncard := Set.ncard_le_ncard hsub Set.finite_univ
      _ = Nat.card (Fin n ≃ Fin (Fintype.card (Fin n))) := Set.ncard_univ _
      _ = Fintype.card (Fin n ≃ Fin (Fintype.card (Fin n))) := Nat.card_eq_fintype_card
      _ = Nat.factorial n := by simpa using (Fintype.card_perm (α := Fin n)).trans (by simp)
  have h2 : ∀ k, Nat.factorial k ≤ (k + 2) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ m ih =>
      calc Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := rfl
        _ ≤ (m + 3) * (m + 2) ^ m := Nat.mul_le_mul (by omega) ih
        _ ≤ (m + 3) * (m + 3) ^ m := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) m)
        _ = (m + 3) ^ (m + 1) := by rw [pow_succ']
  have h2n := h2 n
  have h3 : (n + 2) ^ n ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold valBound; omega

theorem deadline_dp_time_proved :
    CountsInStarTime (fun n P => 2 * (n - width P) < n)
      (fun n P => (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) := by
  apply countsInStarTime_of_time_only
  · intro n P _
    have hch : 1 ≤ Nat.choose n (n - width P) :=
      Nat.choose_pos (Nat.sub_le n (width P))
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - width P) := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ (Nat.choose n (n - width P) : ℝ) := by exact_mod_cast hch
    nlinarith
  · rcases CountingLinExt33.lemma_3 with ⟨prog3, c3, d3, h3⟩
    let prog := twoStageProg preDeadlineDP progCopyEvenBToOddTmpB prog3 postInnerProg
    let midBase := preDeadlineDP.len + 1
    let endBase := midBase + progCopyEvenBToOddTmpB.len + 1
    let base1 := endBase + 2
    let base2 := base1 + 4 * prog3.length + 1
    let cf1 := RAMReloc.costFactor base1 prog3.length
    let cf2 := RAMReloc.costFactor base2 postInnerProg.length
    let d := max d3 10
    let c := 1000000000 + cf1 * (c3 + 10) + cf2 * 5000000 +
        logLen base1 + logLen midBase + logLen base2 + logLen endBase
    refine ⟨prog, c, d, ?_⟩
    intro n P a hval _hdom
    have h2M := valBound_ge_2M n
    have hlogVB := logLen_valBound_le n
    have hlogEC : logLen (extensionCount P) ≤ 40 * (n + 1) ^ 2 :=
      le_trans (logLen_mono (extensionCount_le_valBound' P)) hlogVB
    -- 1. Execute `preDeadlineDP`
    have hc_pre := twoStage_contains_pre preDeadlineDP progCopyEvenBToOddTmpB prog3 postInnerProg
    rcases hoare_saveOrderToOdd (P_prog := prog) (base := 0) a (by omega)
        hc_pre.seq_left (inputMem (encodeOrder a)) rfl with
      ⟨m1, t1, ht1, e1, hm1B, hm1Odd, hm1Ev0, _⟩
    rcases hoare_copyOddToEven (P_prog := prog) (base := 72) a (m0 := m1) (by omega)
        (by simpa [progSaveOrderToOdd_len] using hc_pre.seq_right.seq_left) m1 ⟨hm1B, hm1Odd, hm1Ev0, fun _ => rfl⟩ with
      ⟨m2, t2, ht2, e2, hm2B, hm2BM, hm2Odd⟩
    have hm2Odd_ord : ∀ k < 2 + n * n, m2 (2 * k + 65) = inputMem (encodeOrder a) k := fun k hk => by
      rw [hm2Odd (2 * k + 65) (by omega) (by omega)]; exact hm1Odd k hk
    rcases hoare_shiftOddToQuadOdd (P_prog := prog) (base := 97) a (m0 := m2) (by omega)
        (by simpa [progSaveOrderToOdd_len, progCopyOddToEven_len] using hc_pre.seq_right.seq_right)
        m2 ⟨hm2B, hm2Odd_ord, fun _ => rfl⟩ with
      ⟨m3, t3, ht3, e3, hm3B, hm3Quad, hm3Ev⟩
    have ePre : Exec prog 0 preDeadlineDP.len (valBound n) (inputMem (encodeOrder a)) m3 (t1 + (t2 + t3)) := by
      have e23 := e2.seq (by convert e3 using 1; simp [progCopyOddToEven_len])
      convert e1.seq (by convert e23 using 1; simp [progSaveOrderToOdd_len]) using 1
      simp [preDeadlineDP, Stmt.len, progSaveOrderToOdd_len, progCopyOddToEven_len, progShiftOddToQuadOdd_len]
    have htPre : t1 + (t2 + t3) ≤ 40 * n * n + 20 * n + 230 := by clear * - ht1 ht2 ht3; nlinarith
    have hbm3 : RAMReloc.BankMatchOff 20 (inputMem (encodeOrder a)) m3 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hm3Ev 0 (Or.inl rfl)]; exact hm2BM.1
      · rw [hm3Ev 2 (Or.inr (Or.inl rfl))]; exact hm2BM.2.1
      · intro r
        rw [hm3Ev (RAMReloc.physOff 20 r) (Or.inr (Or.inr ⟨by unfold RAMReloc.physOff; omega, by unfold RAMReloc.physOff; omega⟩))]
        exact hm2BM.2.2 r
    -- 2. Apply `haltsWithin_twoStage`
    have hSub1 := (h3 n P a hval).1
    let B_exp := 2 ^ (n - width P) * Nat.choose n (n - width P)
    let sub2Budget := ((1 + (n + 1) * B_exp) *
        (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800)) * (8 * logLen (valBound n))
    have hts := haltsWithin_twoStage
      (pre := preDeadlineDP) (mid := progCopyEvenBToOddTmpB) (sub1 := prog3) (sub2 := postInnerProg)
      (tMid := 16 * n + 30) (sub2Budget := sub2Budget) (ans := extensionCount P)
      ePre hbm3 hSub1 (by
        intro m4 sub1Out hbm4 hQ1 hPres1
        rcases hQ1 with ⟨B, ch, hout, hmax, _, _⟩
        have hm4_151 : m4 151 = n := by
          rw [hPres1 151 (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          have := hm3Quad 0 (by omega)
          simpa [encodeOrder_getD_zero] using this
        have hm4_B : ∀ v : Fin n, m4 (2 * v.val + 20) = if v ∈ B then 1 else 0 := fun v => by
          have := hbm4.2.2 v.val
          unfold RAMReloc.physOff at this
          rw [this]
          exact outputIs_indicator_getD hout v
        have hm4_Od : ∀ r, m4 (2 * r + 21) ≤ valBound n := fun r => by
          rw [hPres1 (2 * r + 21) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm3B (2 * r + 21)
        rcases hoare_copyEvenBToOddTmpB (P_prog := prog) (base := preDeadlineDP.len + 1) (B := B) (m0 := m4)
            (by rw [preDeadlineDP_len]; omega)
            (twoStage_contains_mid preDeadlineDP progCopyEvenBToOddTmpB prog3 postInnerProg)
            m4 ⟨hm4_151, hm4_B, hm4_Od, fun _ => rfl⟩ with
          ⟨m5, tMid', htMid', eMid, hm5_0, hm5_2, hm5_Od, hm5_tmpB, hm5_Fr⟩
        let vmem : ℕ → ℕ := fun r => m5 (2 * r + 21)
        have hbm5 : RAMReloc.BankMatchOff 21 vmem m5 := ⟨hm5_0, hm5_2, fun _ => rfl⟩
        have hvOrd : ∀ k < 2 + n * n, vmem (2 * k + 65) = inputMem (encodeOrder a) k := fun k hk => by
          dsimp only [vmem]
          have haddr : 2 * (2 * k + 65) + 21 = 4 * k + 151 := by ring
          rw [haddr, hm5_Fr (4 * k + 151) (by omega) (by omega) (fun v => by unfold tmpB tmpBase; nlinarith),
              hPres1 (4 * k + 151) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm3Quad k hk
        rcases haltsWithin_postInnerProg a hval hmax.1 hm5_Od hvOrd hm5_tmpB with
          ⟨P', hP'_or, hP'_card, hSub2_raw⟩
        have hts_le : totalStates P' B ≤ (n + 1) * B_exp :=
          totalStates_le_of_maxAntichain hP'_or hmax hP'_card
        have hSub2 : HaltsWithin postInnerProg vmem sub2Budget (fun m => m 0 = extensionCount P) := by
          rcases hSub2_raw with ⟨t, hh, hc, hq⟩
          refine ⟨t, hh, le_trans hc (Nat.mul_le_mul_right _ ?_), hq⟩
          unfold postInnerSteps
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_left hts_le 1)
        exact ⟨m5, vmem, tMid', htMid', eMid, hbm5, hSub2⟩)
    -- 3. Bound the total cost by `⌊polyBound c d n * B_exp⌋₊`
    rcases hts with ⟨t_tot, hh_tot, hc_tot, hq_tot⟩
    refine ⟨t_tot, hh_tot, le_trans hc_tot ?_, hq_tot⟩
    have hB_pos : 1 ≤ B_exp := by
      dsimp only [B_exp]
      have h1 : 1 ≤ 2 ^ (n - width P) := Nat.one_le_two_pow
      have h2 : 1 ≤ Nat.choose n (n - width P) := Nat.choose_pos (Nat.sub_le n (width P))
      exact Nat.mul_pos h1 h2
    have hnp : 1 ≤ n + 1 := Nat.succ_pos n
    have hpow_le : ∀ k ≤ d, (n + 1) ^ k ≤ (n + 1) ^ d := fun k hk => Nat.pow_le_pow_right hnp hk
    have h1d : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) hnp
    have hn1_d : (n + 1) ^ 10 ≤ (n + 1) ^ d := hpow_le 10 (le_max_right _ _)
    have hd3_d : (n + 1) ^ d3 ≤ (n + 1) ^ d := hpow_le d3 (le_max_left _ _)
    have hfloor_c3 : ⌊polyBound c3 d3 n⌋₊ ≤ c3 * (n + 1) ^ d := by
      have hcast : ((c3 * (n + 1) ^ d3 : ℕ) : ℝ) = polyBound c3 d3 n := by
        unfold polyBound; push_cast; ring
      rw [← hcast, Nat.floor_natCast]
      exact Nat.mul_le_mul_left c3 hd3_d
    have hlog0 : logLen 0 = 1 := by decide
    have hlog21 : logLen 21 = 6 := by decide
    have hpre_cost : (t1 + (t2 + t3)) * (8 * logLen (valBound n)) ≤ 100000 * (n + 1) ^ 4 := by
      have h1 : t1 + (t2 + t3) ≤ 250 * (n + 1) ^ 2 := by nlinarith
      calc (t1 + (t2 + t3)) * (8 * logLen (valBound n))
          ≤ (250 * (n + 1) ^ 2) * (8 * (40 * (n + 1) ^ 2)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 80000 * (n + 1) ^ 4 := by ring
        _ ≤ 100000 * (n + 1) ^ 4 := by omega
    have hmid_cost : (16 * n + 30) * (8 * logLen (valBound n)) ≤ 100000 * (n + 1) ^ 4 := by
      have h1 : 16 * n + 30 ≤ 30 * (n + 1) ^ 2 := by nlinarith
      calc (16 * n + 30) * (8 * logLen (valBound n))
          ≤ (30 * (n + 1) ^ 2) * (8 * (40 * (n + 1) ^ 2)) :=
            Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 9600 * (n + 1) ^ 4 := by ring
        _ ≤ 100000 * (n + 1) ^ 4 := by omega
    have hsub2_cost : sub2Budget + 1 ≤ 4000000 * (n + 1) ^ 8 * B_exp := by
      dsimp only [sub2Budget]
      have hpoly : 17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800 ≤
          5000 * (n + 1) ^ 5 := by
        have : n ^ 2 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 2) (Nat.pow_le_pow_right hnp (by omega))
        have : n ^ 3 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 3) (Nat.pow_le_pow_right hnp (by omega))
        have : n ^ 4 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left (Nat.le_succ n) 4) (Nat.pow_le_pow_right hnp (by omega))
        have : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left (Nat.le_succ n) 5
        have : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow 5 (n + 1) hnp
        have : n ≤ (n + 1) ^ 5 := le_trans (Nat.le_succ n) (le_self_pow₀ (by omega) (by omega))
        omega
      have h1 : 1 + (n + 1) * B_exp ≤ 2 * (n + 1) * B_exp := by
        have : 1 ≤ (n + 1) * B_exp := Nat.mul_pos hnp hB_pos
        have : 2 * (n + 1) * B_exp = 2 * ((n + 1) * B_exp) := by ring
        omega
      have hprod : (1 + (n + 1) * B_exp) * (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800) *
          (8 * logLen (valBound n)) ≤ (2 * (n + 1) * B_exp) * (5000 * (n + 1) ^ 5) * (8 * (40 * (n + 1) ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul h1 hpoly) (Nat.mul_le_mul_left 8 hlogVB)
      have hring : (2 * (n + 1) * B_exp) * (5000 * (n + 1) ^ 5) * (8 * (40 * (n + 1) ^ 2)) =
          3200000 * (n + 1) ^ 8 * B_exp := by ring
      have h8pos : 1 ≤ (n + 1) ^ 8 * B_exp := Nat.mul_pos (Nat.one_le_pow 8 (n + 1) hnp) hB_pos
      have h32 : 3200000 * (n + 1) ^ 8 * B_exp = 3200000 * ((n + 1) ^ 8 * B_exp) := by ring
      have h40 : 4000000 * (n + 1) ^ 8 * B_exp = 4000000 * ((n + 1) ^ 8 * B_exp) := by ring
      omega
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := hpow_le 2 (by omega)
    have hpow4 : (n + 1) ^ 4 ≤ (n + 1) ^ d := hpow_le 4 (by omega)
    have hpow8 : (n + 1) ^ 8 ≤ (n + 1) ^ d := hpow_le 8 (by omega)
    have h1_le_dB : 1 ≤ (n + 1) ^ d * B_exp := Nat.mul_pos h1d hB_pos
    have hsub1_le : cf1 * (⌊polyBound c3 d3 n⌋₊ + 1) ≤ cf1 * (c3 + 1) * (n + 1) ^ d * B_exp := by
      calc cf1 * (⌊polyBound c3 d3 n⌋₊ + 1)
          ≤ cf1 * (c3 * (n + 1) ^ d + (n + 1) ^ d) :=
            Nat.mul_le_mul_left cf1 (Nat.add_le_add hfloor_c3 h1d)
        _ = cf1 * (c3 + 1) * (n + 1) ^ d := by ring
        _ ≤ cf1 * (c3 + 1) * (n + 1) ^ d * B_exp := Nat.le_mul_of_pos_right _ hB_pos
    have hsub2_le : cf2 * (sub2Budget + 1) ≤ cf2 * 4000000 * (n + 1) ^ d * B_exp := by
      calc cf2 * (sub2Budget + 1)
          ≤ cf2 * (4000000 * (n + 1) ^ 8 * B_exp) := Nat.mul_le_mul_left cf2 hsub2_cost
        _ ≤ cf2 * (4000000 * (n + 1) ^ d * B_exp) :=
            Nat.mul_le_mul_left cf2 (Nat.mul_le_mul_right B_exp (Nat.mul_le_mul_left 4000000 hpow8))
        _ = cf2 * 4000000 * (n + 1) ^ d * B_exp := by ring
    have hfloor_final : c * (n + 1) ^ d * B_exp =
        ⌊polyBound c d n * ((2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ))⌋₊ := by
      have hcast : ((c * (n + 1) ^ d * B_exp : ℕ) : ℝ) =
          polyBound c d n * ((2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ)) := by
        unfold polyBound; dsimp only [B_exp]; push_cast; ring
      rw [← hcast, Nat.floor_natCast]
    rw [← hfloor_final]
    have hpre_le : (t1 + (t2 + t3)) * (8 * logLen (valBound n)) ≤ 100000 * ((n + 1) ^ d * B_exp) := by
      calc (t1 + (t2 + t3)) * (8 * logLen (valBound n))
          ≤ 100000 * (n + 1) ^ 4 := hpre_cost
        _ ≤ 100000 * (n + 1) ^ d := Nat.mul_le_mul_left 100000 hpow4
        _ ≤ 100000 * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_left 100000 (Nat.le_mul_of_pos_right _ hB_pos)
    have hmid_le : (16 * n + 30) * (8 * logLen (valBound n)) ≤ 100000 * ((n + 1) ^ d * B_exp) := by
      calc (16 * n + 30) * (8 * logLen (valBound n))
          ≤ 100000 * (n + 1) ^ 4 := hmid_cost
        _ ≤ 100000 * (n + 1) ^ d := Nat.mul_le_mul_left 100000 hpow4
        _ ≤ 100000 * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_left 100000 (Nat.le_mul_of_pos_right _ hB_pos)
    have hec_le : logLen (extensionCount P) ≤ 40 * ((n + 1) ^ d * B_exp) := by
      calc logLen (extensionCount P)
          ≤ 40 * (n + 1) ^ 2 := hlogEC
        _ ≤ 40 * (n + 1) ^ d := Nat.mul_le_mul_left 40 hpow2
        _ ≤ 40 * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_left 40 (Nat.le_mul_of_pos_right _ hB_pos)
    have hc_exp : c * (n + 1) ^ d * B_exp =
        (1000000000 + cf1 * (c3 + 10) + cf2 * 5000000 +
          logLen base1 + logLen midBase + logLen base2 + logLen endBase) * ((n + 1) ^ d * B_exp) := by
      dsimp only [c]; ring
    have hmul_c1 : cf1 * (c3 + 1) * (n + 1) ^ d * B_exp ≤ cf1 * (c3 + 10) * ((n + 1) ^ d * B_exp) := by
      have : cf1 * (c3 + 1) ≤ cf1 * (c3 + 10) := Nat.mul_le_mul_left cf1 (by omega)
      calc cf1 * (c3 + 1) * (n + 1) ^ d * B_exp
          = (cf1 * (c3 + 1)) * ((n + 1) ^ d * B_exp) := by ring
        _ ≤ (cf1 * (c3 + 10)) * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_right _ this
    have hmul_c2 : cf2 * 4000000 * (n + 1) ^ d * B_exp ≤ cf2 * 5000000 * ((n + 1) ^ d * B_exp) := by
      have : cf2 * 4000000 ≤ cf2 * 5000000 := Nat.mul_le_mul_left cf2 (by omega)
      calc cf2 * 4000000 * (n + 1) ^ d * B_exp
          = (cf2 * 4000000) * ((n + 1) ^ d * B_exp) := by ring
        _ ≤ (cf2 * 5000000) * ((n + 1) ^ d * B_exp) := Nat.mul_le_mul_right _ this
    have hmul_l1 : logLen base1 ≤ logLen base1 * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hmul_l2 : logLen midBase ≤ logLen midBase * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hmul_l3 : logLen base2 ≤ logLen base2 * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hmul_l4 : logLen endBase ≤ logLen endBase * ((n + 1) ^ d * B_exp) := Nat.le_mul_of_pos_right _ h1_le_dB
    have hdist : (1000000000 + cf1 * (c3 + 10) + cf2 * 5000000 +
          logLen base1 + logLen midBase + logLen base2 + logLen endBase) * ((n + 1) ^ d * B_exp) =
        1000000000 * ((n + 1) ^ d * B_exp) +
        cf1 * (c3 + 10) * ((n + 1) ^ d * B_exp) +
        cf2 * 5000000 * ((n + 1) ^ d * B_exp) +
        logLen base1 * ((n + 1) ^ d * B_exp) +
        logLen midBase * ((n + 1) ^ d * B_exp) +
        logLen base2 * ((n + 1) ^ d * B_exp) +
        logLen endBase * ((n + 1) ^ d * B_exp) := by ring
    dsimp only [cf1, cf2, base2, base1, endBase, midBase] at *
    omega

end DeadlineDPTimeMain


/-!
# Proof of `CountingLinExt33.theorem_2` (`Solutions/Theorem2Main.lean`)

Combines Proved `lemma_3`, our proved `DeadlineDPTimeMain.deadline_dp_time_proved`,
Proved `order_ideal_dp`, Proved `eq_2`, Proved `theorem_2_bounds`, and Proved
`countsInStarTime_of_time_only` to prove `CountingLinExt33.theorem_2`:
`CountsInStarTime (fun _ _ => True) (fun n _ => (1.89 : ℝ) ^ n)`.
-/

namespace Theorem2Main

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM OrderPrep DualizeAndDP OddBankDP DeadlineDPTimeMain
open scoped Classical

/-! ## Section 1: `progCopyOddToBank21` (sets up odd bank `2 * r + 21 = inputMem (encodeOrder a) r`) -/

/-- Copies `encodeOrder a` from `2 * k + 65` (`k < 2 + n * n`) upwards into `2 * k + 21`,
    then zeroes `2 * (2 + n * n + j) + 21` for `j < 30`, using only registers `6, 8, 10, 12, 14, 16, 18`.
    Preserves `m 0`, `m 2`, and all even addresses `≥ 20`. -/
def progCopyOddToBank21 : Stmt :=
  .seqs [
    .const 8 0,
    .const 10 1,
    .const 14 65,
    .load 6 14,
    .const 16 0,
    .add 12 6 8,
    .whileNz 8 12 (.seq (.add 16 16 6) (.sub 12 12 10)),
    .add 12 16 10,
    .add 12 12 10,
    .const 14 65,
    .const 16 21,
    .whileNz 8 12 (.seqs [
      .load 18 14,
      .store 16 18,
      .add 14 14 10,
      .add 14 14 10,
      .add 16 16 10,
      .add 16 16 10,
      .sub 12 12 10
    ]),
    .const 12 30,
    .whileNz 8 12 (.seqs [
      .store 16 8,
      .add 16 16 10,
      .add 16 16 10,
      .sub 12 12 10
    ])
  ]

lemma progCopyOddToBank21_len : progCopyOddToBank21.len = 30 := by decide

set_option maxHeartbeats 2000000 in
theorem hoare_copyOddToBank21 {P_prog : List Instr} {base n : ℕ} (a : OrderInput n) {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCopyOddToBank21
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (2 * k + 65) = inputMem (encodeOrder a) k) ∧
        (∀ addr, 2 * (2 + n * n) + 79 ≤ addr → m addr = 0) ∧
        (∀ addr, m addr = m0 addr))
      (fun m => MemB n m ∧
        (∀ r, m (2 * r + 21) = inputMem (encodeOrder a) r) ∧
        (∀ addr, (addr = 0 ∨ addr = 2 ∨ (20 ≤ addr ∧ addr % 2 = 0)) → m addr = m0 addr))
      (12 * n * n + 4 * n + 250) := by
  have h2M := valBound_ge_2M n
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  have hnn_vb : n * n ≤ valBound n := by nlinarith
  intro hc m ⟨hmB, hOdd, hHi0, hm0⟩
  have hm65 : m 65 = n := by
    have := hOdd 0 (by omega); simp only [Nat.mul_zero, Nat.zero_add, encodeOrder_getD_zero] at this; exact this
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 8 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 10 1
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 14 65
  have hm3_65 : m3 65 = n := by
    dsimp only [m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm65]
  have e4 := Exec.load (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by simp [m3]; omega) (by rw [show m3 14 = 65 by simp [m3], hm3_65]; omega)
  rw [show m3 14 = 65 by simp [m3], hm3_65] at e4
  let m4 := Function.update m3 6 n
  have e5 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m5 := Function.update m4 16 0
  have hm5_6 : m5 6 = n := by dsimp only [m5]; rw [Function.update_of_ne (by omega)]; simp [m4]
  have hm5_8 : m5 8 = 0 := by
    dsimp only [m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm5_10 : m5 10 = 1 := by
    dsimp only [m5, m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; simp [m2]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5)
    hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm5_6]; omega) (by rw [hm5_8]; omega)
  rw [hm5_6, hm5_8, add_zero] at e6
  let m6 := Function.update m5 12 n
  have hm6B : MemB n m6 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hmB
    (by omega)) (by omega)) (by omega)) hn_vb) (by omega)) hn_vb
  have hm6_fr : ∀ addr, addr ≠ 6 → addr ≠ 8 → addr ≠ 10 → addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → m6 addr = m addr := by
    intro addr h6 h8 h10 h12 h14 h16
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne h12, Function.update_of_ne h16, Function.update_of_ne h6,
        Function.update_of_ne h14, Function.update_of_ne h10, Function.update_of_ne h8]
  -- Loop 1: compute 16 = n * n
  let Inv1 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, MemB n mx ∧ mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = n - k ∧ mx 16 = k * n ∧
      (∀ addr, addr ≠ 6 → addr ≠ 8 → addr ≠ 10 → addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → mx addr = m addr)
  have hInv1_0 : Inv1 m6 := ⟨0, Nat.zero_le _, hm6B,
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_6],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_8],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_10],
    by simp [m6],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5],
    hm6_fr⟩
  have hc_w1 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
  have hw1 := Exec.whileNz_ind (B := valBound n) hc_w1
    (by omega) (by omega) (by simp [Stmt.len]; omega) Inv1 (fun mx => mx 12) 2
    (by
      intro mx ⟨k, hk, hB', h6, h8, h10, h12, h16, hFr⟩ hnz
      have hkn : k < n := by omega
      have hkn1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hkn
      refine ⟨hB' 12, ?_⟩
      have b1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hc_w1.whileNz_body.seq_left
        (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h16, h6, show k * n + n = (k + 1) * n by ring] at b1
      let ma := Function.update mx 16 ((k + 1) * n)
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have b2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hc_w1.whileNz_body.seq_right
        (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 12 = n - k by dsimp only [ma]; rw [Function.update_of_ne (by omega), h12],
          show ma 10 = 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]] at b2
      let mb := Function.update ma 12 (n - k - 1)
      refine ⟨mb, 2, le_rfl, b1.seq b2,
        by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
        ⟨k + 1, by omega, memB_update hmaB (by omega),
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h6],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10],
         by simp [mb]; omega,
         by dsimp only [mb]; rw [Function.update_of_ne (by omega)]; simp [ma],
         fun addr h6a h8a h10a h12a h14a h16a => by
           dsimp only [mb, ma]; rw [Function.update_of_ne h12a, Function.update_of_ne h16a]; exact hFr addr h6a h8a h10a h12a h14a h16a⟩,
        by simp [mb]; omega⟩)
    n m6 hInv1_0 (by simp [m6])
  rcases hw1 with ⟨m7, s1, hs1, ew1, ⟨k1, hk1, hm7B, _, hm7_8, hm7_10, _, hm7_16, hm7_fr⟩, _⟩
  have hk1_eq : k1 = n := by omega
  rw [hk1_eq] at hm7_16
  -- Setup Loop 2: 12 := 2 + n*n, 14 := 65, 16 := 21
  have hc7 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc7.seq_left (by omega) (by omega) (by omega) (hm7B _) (hm7B _)
  rw [hm7_16, hm7_10] at e8
  let m8 := Function.update m7 12 (n * n + 1)
  have hm8B : MemB n m8 := memB_update hm7B (by nlinarith)
  have hm8_10 : m8 10 = 1 := by dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7_10]
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc7.seq_right.seq_left (by omega) (by omega) (by omega) (hm8B _) (hm8B _)
  rw [show m8 12 = n * n + 1 by simp [m8], hm8_10] at e9
  let m9 := Function.update m8 12 (n * n + 1 + 1)
  have hm9B : MemB n m9 := memB_update hm8B (by nlinarith)
  have e10 := Exec.const (P := P_prog) (B := valBound n) (m := m9) hc7.seq_right.seq_right.seq_left (by omega) (by omega)
  let m10 := Function.update m9 14 65
  have hm10B : MemB n m10 := memB_update hm9B (by omega)
  have e11 := Exec.const (P := P_prog) (B := valBound n) (m := m10) hc7.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m11 := Function.update m10 16 21
  have hm11B : MemB n m11 := memB_update hm10B (by omega)
  have hm11_fr : ∀ addr, addr ≠ 6 → addr ≠ 8 → addr ≠ 10 → addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → m11 addr = m addr := by
    intro addr h6 h8 h10 h12 h14 h16
    dsimp only [m11, m10, m9, m8]
    rw [Function.update_of_ne h16, Function.update_of_ne h14, Function.update_of_ne h12, Function.update_of_ne h12]
    exact hm7_fr addr h6 h8 h10 h12 h14 h16
  -- Loop 2: copy 2*k+65 → 2*k+21 for k = 0 .. 1 + n*n
  let Inv2 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ 2 + n * n, MemB n mx ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = 2 + n * n - k ∧
      mx 14 = 2 * k + 65 ∧ mx 16 = 2 * k + 21 ∧
      (∀ j, k ≤ j → j < 2 + n * n → mx (2 * j + 65) = inputMem (encodeOrder a) j) ∧
      (∀ j < k, mx (2 * j + 21) = inputMem (encodeOrder a) j) ∧
      (∀ addr, 2 * (2 + n * n) + 79 ≤ addr → mx addr = 0) ∧
      (∀ addr, (addr = 0 ∨ addr = 2 ∨ (20 ≤ addr ∧ addr % 2 = 0)) → mx addr = m0 addr)
  have hInv2_0 : Inv2 m11 := ⟨0, Nat.zero_le _, hm11B,
    by dsimp only [m11, m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_8],
    by dsimp only [m11, m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_10],
    by dsimp only [m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m9]; omega,
    by dsimp only [m11]; rw [Function.update_of_ne (by omega)]; simp [m10],
    by simp [m11],
    fun j _ hj => by rw [hm11_fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hOdd j hj,
    fun _ hj => by omega,
    fun addr ha => by rw [hm11_fr addr (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hHi0 addr ha,
    fun addr haddr => by
      have hne : addr ≠ 6 ∧ addr ≠ 8 ∧ addr ≠ 10 ∧ addr ≠ 12 ∧ addr ≠ 14 ∧ addr ≠ 16 := by
        rcases haddr with rfl | rfl | ⟨h1, _⟩ <;> omega
      rw [hm11_fr addr hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2, hm0 addr]⟩
  have hc11 := hc7.seq_right.seq_right.seq_right.seq_right
  have hc_w2 := hc11.seq_left
  have hw2 := Exec.whileNz_ind (B := valBound n) hc_w2
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv2 (fun mx => mx 12) 7
    (by
      intro mx ⟨k, hk, hB', h8, h10, h12, h14, h16, hSrc, hDone, hHi, hEv⟩ hnz
      have hk_lt : k < 2 + n * n := by omega
      have h2k_vb : 2 * k + 70 ≤ valBound n := by nlinarith
      have hmx_src : mx (2 * k + 65) = inputMem (encodeOrder a) k := hSrc k le_rfl hk_lt
      refine ⟨hB' 12, ?_⟩
      have hb := hc_w2.whileNz_body
      have b1 := Exec.load (P := P_prog) (B := valBound n) (m := mx) hb.seq_left (by omega) (by omega) (by rw [h14]; omega) (hB' _)
      rw [h14, hmx_src] at b1
      let ma := Function.update mx 18 (inputMem (encodeOrder a) k)
      have hmaB : MemB n ma := memB_update hB' (by rw [← hmx_src]; exact hB' _)
      have hma_16 : ma 16 = 2 * k + 21 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h16]
      have b2 := Exec.store (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left (by omega) (by omega) (by rw [hma_16]; omega) (hmaB _)
      rw [hma_16, show ma 18 = inputMem (encodeOrder a) k by simp [ma]] at b2
      let mb := Function.update ma (2 * k + 21) (inputMem (encodeOrder a) k)
      have hmbB : MemB n mb := memB_update hmaB (by rw [← hmx_src]; exact hB' _)
      have hmb_14 : mb 14 = 2 * k + 65 := by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h14]
      have hmb_10 : mb 10 = 1 := by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10]
      have b3 := Exec.add (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [hmb_14, hmb_10] at b3
      let mc := Function.update mb 14 (2 * k + 65 + 1)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.add (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [show mc 14 = 2 * k + 65 + 1 by simp [mc], hmc_10] at b4
      let md := Function.update mc 14 (2 * k + 65 + 1 + 1)
      have hmdB : MemB n md := memB_update hmcB (by omega)
      have hmd_16 : md 16 = 2 * k + 21 := by
        dsimp only [md, mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h16]
      have hmd_10 : md 10 = 1 := by dsimp only [md]; rw [Function.update_of_ne (by omega), hmc_10]
      have b5 := Exec.add (P := P_prog) (B := valBound n) (m := md) hb.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmdB _) (hmdB _)
      rw [hmd_16, hmd_10] at b5
      let me := Function.update md 16 (2 * k + 21 + 1)
      have hmeB : MemB n me := memB_update hmdB (by omega)
      have hme_10 : me 10 = 1 := by dsimp only [me]; rw [Function.update_of_ne (by omega), hmd_10]
      have b6 := Exec.add (P := P_prog) (B := valBound n) (m := me) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmeB _) (hmeB _)
      rw [show me 16 = 2 * k + 21 + 1 by simp [me], hme_10] at b6
      let mf := Function.update me 16 (2 * k + 21 + 1 + 1)
      have hmfB : MemB n mf := memB_update hmeB (by omega)
      have hmf_12 : mf 12 = 2 + n * n - k := by
        dsimp only [mf, me, md, mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h12]
      have hmf_10 : mf 10 = 1 := by dsimp only [mf]; rw [Function.update_of_ne (by omega), hme_10]
      have b7 := Exec.sub (P := P_prog) (B := valBound n) (m := mf) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hmfB _) (hmfB _)
      rw [hmf_12, hmf_10] at b7
      let mg := Function.update mf 12 (2 + n * n - k - 1)
      have hmg_ag : ∀ addr, addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → addr ≠ 18 → addr ≠ 2 * k + 21 → mg addr = mx addr := by
        intro addr h12a h14a h16a h18a hda
        dsimp only [mg, mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne h12a, Function.update_of_ne h16a, Function.update_of_ne h16a,
            Function.update_of_ne h14a, Function.update_of_ne h14a, Function.update_of_ne hda, Function.update_of_ne h18a]
      refine ⟨mg, 7, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq b7))))),
        by rw [hmg_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
        ⟨k + 1, by omega, memB_update hmfB (le_trans (Nat.sub_le _ _) (le_trans (Nat.sub_le _ _) (by clear * - h10nn; nlinarith))),
         by rw [hmg_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
         by rw [hmg_ag 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10],
         by simp [mg]; omega,
         by dsimp only [mg, mf, me]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [md]; omega,
         by dsimp only [mg]; rw [Function.update_of_ne (by omega)]; simp [mf]; omega,
         fun j hj1 hj2 => by rw [hmg_ag (2 * j + 65) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hSrc j (by omega) hj2,
         fun j hj => by
          by_cases hjk : j = k
          · subst hjk
            dsimp only [mg, mf, me, md, mc]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [mb]
          · rw [hmg_ag (2 * j + 21) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hDone j (by omega),
         fun addr ha => by rw [hmg_ag addr (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hHi addr ha,
         fun addr haddr => by
          have hne : addr ≠ 12 ∧ addr ≠ 14 ∧ addr ≠ 16 ∧ addr ≠ 18 ∧ addr ≠ 2 * k + 21 := by
            rcases haddr with rfl | rfl | ⟨h1, h2⟩ <;> omega
          rw [hmg_ag addr hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2]; exact hEv addr haddr⟩,
        by simp [mg]; omega⟩)
    (2 + n * n) m11 hInv2_0 (by dsimp only [m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m9]; omega)
  rcases hw2 with ⟨m12, s2, hs2, ew2, ⟨k2, hk2, hm12B, hm12_8, hm12_10, hm12_12, _, hm12_16, _, hm12_Done, hm12_Hi, hm12_Ev⟩, hm12_12z⟩
  have hk2_eq : k2 = 2 + n * n := by omega
  rw [hk2_eq] at hm12_16 hm12_Done
  -- Loop 3: zero 2*(2 + n*n + j) + 21 for j = 0..29
  have e13 := Exec.const (P := P_prog) (B := valBound n) (m := m12) hc11.seq_right.seq_left (by omega) (by omega)
  let m13 := Function.update m12 12 30
  have hm13B : MemB n m13 := memB_update hm12B (by omega)
  let Inv3 (mx : ℕ → ℕ) : Prop :=
    ∃ j ≤ 30, MemB n mx ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = 30 - j ∧
      mx 16 = 2 * (2 + n * n + j) + 21 ∧
      (∀ r < 2 + n * n + j, mx (2 * r + 21) = inputMem (encodeOrder a) r) ∧
      (∀ addr, 2 * (2 + n * n) + 79 ≤ addr → mx addr = 0) ∧
      (∀ addr, (addr = 0 ∨ addr = 2 ∨ (20 ≤ addr ∧ addr % 2 = 0)) → mx addr = m0 addr)
  have hInv3_0 : Inv3 m13 := ⟨0, Nat.zero_le _, hm13B,
    by dsimp only [m13]; rw [Function.update_of_ne (by omega), hm12_8],
    by dsimp only [m13]; rw [Function.update_of_ne (by omega), hm12_10],
    by simp [m13],
    by dsimp only [m13]; rw [Function.update_of_ne (by omega), hm12_16]; omega,
    fun r hr => by dsimp only [m13]; rw [Function.update_of_ne (by omega)]; exact hm12_Done r (by omega),
    fun addr ha => by dsimp only [m13]; rw [Function.update_of_ne (by omega)]; exact hm12_Hi addr ha,
    fun addr haddr => by
      have hne : addr ≠ 12 := by rcases haddr with rfl | rfl | ⟨h1, _⟩ <;> omega
      dsimp only [m13]; rw [Function.update_of_ne hne]; exact hm12_Ev addr haddr⟩
  have hc_w3 := hc11.seq_right.seq_right
  have hw3 := Exec.whileNz_ind (B := valBound n) hc_w3
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv3 (fun mx => mx 12) 4
    (by
      intro mx ⟨j, hj, hB', h8, h10, h12, h16, hDone, hHi, hEv⟩ hnz
      have hj_lt : j < 30 := by omega
      have hdst_vb : 2 * (2 + n * n + j) + 25 ≤ valBound n := by nlinarith
      refine ⟨hB' 12, ?_⟩
      have hb := hc_w3.whileNz_body
      have b1 := Exec.store (P := P_prog) (B := valBound n) (m := mx) hb.seq_left (by omega) (by omega) (by rw [h16]; omega) (hB' _)
      rw [h16, h8] at b1
      let ma := Function.update mx (2 * (2 + n * n + j) + 21) 0
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have hma_16 : ma 16 = 2 * (2 + n * n + j) + 21 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h16]
      have hma_10 : ma 10 = 1 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]
      have b2 := Exec.add (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [hma_16, hma_10] at b2
      let mb := Function.update ma 16 (2 * (2 + n * n + j) + 21 + 1)
      have hmbB : MemB n mb := memB_update hmaB (by omega)
      have hmb_10 : mb 10 = 1 := by dsimp only [mb]; rw [Function.update_of_ne (by omega), hma_10]
      have b3 := Exec.add (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [show mb 16 = 2 * (2 + n * n + j) + 21 + 1 by simp [mb], hmb_10] at b3
      let mc := Function.update mb 16 (2 * (2 + n * n + j) + 21 + 1 + 1)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have hmc_12 : mc 12 = 30 - j := by
        dsimp only [mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h12]
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.sub (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [hmc_12, hmc_10] at b4
      let md := Function.update mc 12 (30 - j - 1)
      have hmd_ag : ∀ addr, addr ≠ 12 → addr ≠ 16 → addr ≠ 2 * (2 + n * n + j) + 21 → md addr = mx addr := by
        intro addr h12a h16a hda
        dsimp only [md, mc, mb, ma]
        rw [Function.update_of_ne h12a, Function.update_of_ne h16a, Function.update_of_ne h16a, Function.update_of_ne hda]
      refine ⟨md, 4, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq b4)),
        by rw [hmd_ag 8 (by omega) (by omega) (by omega), h8],
        ⟨j + 1, by omega, memB_update hmcB (by omega),
         by rw [hmd_ag 8 (by omega) (by omega) (by omega), h8],
         by rw [hmd_ag 10 (by omega) (by omega) (by omega), h10],
         by simp [md]; omega,
         by dsimp only [md]; rw [Function.update_of_ne (by omega)]; simp [mc]; omega,
         fun r hr => by
          by_cases hrj : r = 2 + n * n + j
          · subst hrj
            dsimp only [md, mc, mb]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp only [ma, Function.update_self]
            exact (encodeOrder_getD_ge a (by omega)).symm
          · rw [hmd_ag (2 * r + 21) (by omega) (by omega) (by omega)]; exact hDone r (by omega),
         fun addr ha => by
          by_cases hda : addr = 2 * (2 + n * n + j) + 21
          · subst hda
            dsimp only [md, mc, mb]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp [ma]
          · rw [hmd_ag addr (by omega) (by omega) hda]; exact hHi addr ha,
         fun addr haddr => by
          have hne : addr ≠ 12 ∧ addr ≠ 16 ∧ addr ≠ 2 * (2 + n * n + j) + 21 := by
            rcases haddr with rfl | rfl | ⟨h1, h2⟩ <;> omega
          rw [hmd_ag addr hne.1 hne.2.1 hne.2.2]; exact hEv addr haddr⟩,
        by simp [md]; omega⟩)
    30 m13 hInv3_0 (by simp [m13])
  rcases hw3 with ⟨m14, s3, hs3, ew3, ⟨j3, hj3, hm14B, _, _, hm14_12, _, hm14_Done, hm14_Hi, hm14_Ev⟩, hm14_12z⟩
  have hj3_eq : j3 = 30 := by omega
  rw [hj3_eq] at hm14_Done
  let totSteps := 1 + (1 + (1 + (1 + (1 + (1 + (s1 + (1 + (1 + (1 + (1 + (s2 + (1 + s3))))))))))))
  have htot_le : totSteps ≤ 12 * n * n + 4 * n + 250 := by
    dsimp only [totSteps]; clear * - hs1 hs2 hs3; nlinarith
  have e_all : Exec P_prog base progCopyOddToBank21.len (valBound n) m m14 totSteps := by
    have e_tail := e8.seq (e9.seq (e10.seq (e11.seq (ew2.seq (e13.seq ew3)))))
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (ew1.seq e_tail)))))) using 1
    simp [progCopyOddToBank21, Stmt.seqs, Stmt.len]
  refine ⟨m14, totSteps, htot_le, e_all, hm14B, ?_, hm14_Ev⟩
  intro r
  by_cases hr : r < 2 + n * n + 30
  · exact hm14_Done r hr
  · rw [hm14_Hi (2 * r + 21) (by omega), encodeOrder_getD_ge a (by omega)]

/-! ## Section 2: `progCheckRatio` (computes `m 6 = 198 * n - 1000 * (n - width P)`, sets `m 0 = 0, m 2 = 21`) -/

/-- Reads `n = m 21`, sums `m (2 * v + 20)` (`v < n`) to get `w = B.card`, computes
    `m 6 = 198 * n - 1000 * (n - w)`, and sets `m 0 = 0, m 2 = 21` for `BankMatchOff 21`.
    Uses ONLY even registers `< 20`, preserving every odd address `2 * r + 21`. -/
def progCheckRatio : Stmt :=
  .seqs [
    .const 8 0,
    .const 10 1,
    .const 14 21,
    .load 6 14,
    .const 12 0,
    .const 14 20,
    .add 16 6 8,
    .whileNz 8 16 (.seqs [
      .load 18 14,
      .add 12 12 18,
      .add 14 14 10,
      .add 14 14 10,
      .sub 16 16 10
    ]),
    -- Now 6 = n, 12 = w. Compute 14 = k = n - w.
    .sub 14 6 12,
    -- Compute 16 = 1000 * k via doubling (1000 = 512 + 256 + 128 + 64 + 32 + 8):
    .add 14 14 14, -- 2k
    .add 14 14 14, -- 4k
    .add 14 14 14, -- 8k
    .add 16 14 8,  -- 16 := 8k
    .add 14 14 14, -- 16k
    .add 14 14 14, -- 32k
    .add 16 16 14, -- 16 := 40k
    .add 14 14 14, -- 64k
    .add 16 16 14, -- 16 := 104k
    .add 14 14 14, -- 128k
    .add 16 16 14, -- 16 := 232k
    .add 14 14 14, -- 256k
    .add 16 16 14, -- 16 := 488k
    .add 14 14 14, -- 512k
    .add 16 16 14, -- 16 := 1000k
    -- Compute 18 = 198 * n via doubling (198 = 128 + 64 + 4 + 2):
    .add 14 6 6,   -- 2n
    .add 18 14 8,  -- 18 := 2n
    .add 14 14 14, -- 4n
    .add 18 18 14, -- 18 := 6n
    .add 14 14 14, -- 8n
    .add 14 14 14, -- 16n
    .add 14 14 14, -- 32n
    .add 14 14 14, -- 64n
    .add 18 18 14, -- 18 := 70n
    .add 14 14 14, -- 128n
    .add 18 18 14, -- 18 := 198n
    -- Flag in register 6: 198*n - 1000*k
    .sub 6 18 16,
    .const 0 0,
    .const 2 21
  ]

lemma progCheckRatio_len : progCheckRatio.len = 44 := by decide

lemma card_filter_lt_eq {n : ℕ} (B : Finset (Fin n)) (k : ℕ) (hk : k < n) :
    (Finset.univ.filter (fun v : Fin n => v ∈ B ∧ v.val < k + 1)).card =
      (Finset.univ.filter (fun v : Fin n => v ∈ B ∧ v.val < k)).card +
        (if (⟨k, hk⟩ : Fin n) ∈ B then 1 else 0) := by
  by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ B
  · rw [if_pos hmem]
    have heq : Finset.univ.filter (fun v : Fin n => v ∈ B ∧ v.val < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun v : Fin n => v ∈ B ∧ v.val < k)) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hvB, hvlt⟩
        by_cases hvk : v.val = k
        · left; exact Fin.ext hvk
        · right; exact ⟨hvB, by omega⟩
      · rintro (rfl | ⟨hvB, hvlt⟩)
        · exact ⟨hmem, by dsimp; omega⟩
        · exact ⟨hvB, by omega⟩
    rw [heq, Finset.card_insert_of_notMem (by simp)]
  · rw [if_neg hmem, add_zero]
    congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvB, hvlt⟩
      refine ⟨hvB, ?_⟩
      by_contra hge
      have hvk : v.val = k := by omega
      have hveq : v = ⟨k, hk⟩ := Fin.ext hvk
      exact hmem (hveq ▸ hvB)
    · rintro ⟨hvB, hvlt⟩; exact ⟨hvB, by omega⟩

set_option maxHeartbeats 2000000 in
theorem hoare_checkRatio {P_prog : List Instr} {base n : ℕ} {B : Finset (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 50 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCheckRatio
      (fun m => m 21 = n ∧
        (∀ v : Fin n, m (2 * v.val + 20) = if v ∈ B then 1 else 0) ∧
        (∀ a, m a = m0 a))
      (fun m => m 0 = 0 ∧ m 2 = 21 ∧
        m 6 = 198 * n - 1000 * (n - B.card) ∧
        (∀ r, m (2 * r + 21) = m0 (2 * r + 21)))
      (8 * n + 50) := by
  have h2M := valBound_ge_2M n
  have h1000n : 2000 * n + 100 ≤ valBound n := by
    have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    unfold valBound; nlinarith
  have hBcard : B.card ≤ n := by simpa using Finset.card_le_univ B
  intro hc m ⟨hm21, hB_enc, hm0⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 8 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 10 1
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 14 21
  have hm3_21 : m3 21 = n := by
    dsimp only [m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm21]
  have e4 := Exec.load (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by simp [m3]; omega) (by rw [show m3 14 = 21 by simp [m3], hm3_21]; omega)
  rw [show m3 14 = 21 by simp [m3], hm3_21] at e4
  let m4 := Function.update m3 6 n
  have e5 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m5 := Function.update m4 12 0
  have e6 := Exec.const (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m6 := Function.update m5 14 20
  have hm6_6 : m6 6 = n := by dsimp only [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m4]
  have hm6_8 : m6 8 = 0 := by
    dsimp only [m6, m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm6_10 : m6 10 = 1 := by
    dsimp only [m6, m5, m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2]
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6)
    hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm6_6]; omega) (by rw [hm6_8]; omega)
  rw [hm6_6, hm6_8, add_zero] at e7
  let m7 := Function.update m6 16 n
  have hm7_ge20 : ∀ a, 20 ≤ a → m7 a = m0 a := fun a ha => by
    dsimp only [m7, m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm0 a]
  -- Loop: sum m (2*v+20) for v < n
  let Inv (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 16 = n - k ∧ mx 14 = 2 * k + 20 ∧
      mx 12 = (Finset.univ.filter (fun v : Fin n => v ∈ B ∧ v.val < k)).card ∧
      (∀ a, 20 ≤ a → mx a = m0 a)
  have hInv0 : Inv m7 := ⟨0, Nat.zero_le _,
    by dsimp only [m7]; rw [Function.update_of_ne (by omega), hm6_6],
    by dsimp only [m7]; rw [Function.update_of_ne (by omega), hm6_8],
    by dsimp only [m7]; rw [Function.update_of_ne (by omega), hm6_10],
    by simp [m7],
    by dsimp only [m7]; rw [Function.update_of_ne (by omega)]; simp [m6],
    by dsimp only [m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m5],
    hm7_ge20⟩
  have hc7 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hc_w := hc7.seq_left
  have hw := Exec.whileNz_ind (B := valBound n) hc_w
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv (fun mx => mx 16) 5
    (by
      intro mx ⟨k, hk, h6, h8, h10, h16, h14, h12, hge20⟩ hnz
      have hkn : k < n := by omega
      have h12_le : mx 12 ≤ n := by
        rw [h12]; exact le_trans (Finset.card_le_univ _) (by simp)
      let kv : Fin n := ⟨k, hkn⟩
      let bit := if kv ∈ B then 1 else 0
      have hbit_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
      have hmx_src : mx (2 * k + 20) = bit := by
        rw [hge20 _ (by omega), ← hm0 _, hB_enc kv]
      refine ⟨by rw [h16]; omega, ?_⟩
      have hb := hc_w.whileNz_body
      have b1 := Exec.load (P := P_prog) (B := valBound n) (m := mx) hb.seq_left
        (by omega) (by omega) (by rw [h14]; omega) (by rw [h14, hmx_src]; omega)
      rw [h14, hmx_src] at b1
      let ma := Function.update mx 18 bit
      have hma_12 : ma 12 = mx 12 := by dsimp only [ma]; rw [Function.update_of_ne (by omega)]
      have b2 := Exec.add (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hma_12]; omega) (by simp [ma]; omega)
      rw [hma_12, show ma 18 = bit by simp [ma]] at b2
      let mb := Function.update ma 12 (mx 12 + bit)
      have hmb_14 : mb 14 = 2 * k + 20 := by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h14]
      have hmb_10 : mb 10 = 1 := by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10]
      have b3 := Exec.add (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hmb_14]; omega) (by rw [hmb_10]; omega)
      rw [hmb_14, hmb_10] at b3
      let mc := Function.update mb 14 (2 * k + 20 + 1)
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.add (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by simp [mc]; omega) (by rw [hmc_10]; omega)
      rw [show mc 14 = 2 * k + 20 + 1 by simp [mc], hmc_10] at b4
      let md := Function.update mc 14 (2 * k + 20 + 1 + 1)
      have hmd_16 : md 16 = n - k := by
        dsimp only [md, mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h16]
      have hmd_10 : md 10 = 1 := by dsimp only [md]; rw [Function.update_of_ne (by omega), hmc_10]
      have b5 := Exec.sub (P := P_prog) (B := valBound n) (m := md) hb.seq_right.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmd_16]; omega) (by rw [hmd_10]; omega)
      rw [hmd_16, hmd_10] at b5
      let me := Function.update md 16 (n - k - 1)
      have hme_ag : ∀ a, a ≠ 12 → a ≠ 14 → a ≠ 16 → a ≠ 18 → me a = mx a := by
        intro a h12a h14a h16a h18a
        dsimp only [me, md, mc, mb, ma]
        rw [Function.update_of_ne h16a, Function.update_of_ne h14a, Function.update_of_ne h14a,
            Function.update_of_ne h12a, Function.update_of_ne h18a]
      refine ⟨me, 5, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq (b4.seq b5))),
        by rw [hme_ag 8 (by omega) (by omega) (by omega) (by omega), h8],
        ⟨k + 1, by omega,
         by rw [hme_ag 6 (by omega) (by omega) (by omega) (by omega), h6],
         by rw [hme_ag 8 (by omega) (by omega) (by omega) (by omega), h8],
         by rw [hme_ag 10 (by omega) (by omega) (by omega) (by omega), h10],
         by simp [me]; omega,
         by dsimp only [me]; rw [Function.update_of_ne (by omega)]; simp [md]; omega,
         by dsimp only [me, md, mc]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            simp only [mb, Function.update_self, h12, bit, kv]; exact (card_filter_lt_eq B k hkn).symm,
         fun a ha => by rw [hme_ag a (by omega) (by omega) (by omega) (by omega)]; exact hge20 a ha⟩,
        by simp [me]; omega⟩)
    n m7 hInv0 (by simp [m7])
  rcases hw with ⟨m8, sw, hsw, ew, ⟨kw, hkw, hm8_6, hm8_8, _, hm8_16, _, hm8_12, hm8_ge20⟩, hm8_16z⟩
  have hkw_eq : kw = n := by omega
  have hm8_12' : m8 12 = B.card := by
    rw [hm8_12, hkw_eq]
    have : Finset.univ.filter (fun v : Fin n => v ∈ B ∧ v.val < n) = B := by
      ext v; simp [v.isLt]
    rw [this]
  -- Now straight-line arithmetic for 1000 * (n - B.card) and 198 * n
  let k := n - B.card
  have hk_le : k ≤ n := Nat.sub_le n B.card
  have hc8 := hc7.seq_right
  -- .sub 14 6 12
  have s1 := Exec.sub (P := P_prog) (B := valBound n) (m := m8) hc8.seq_left (by omega) (by omega) (by omega) (by rw [hm8_6]; omega) (by rw [hm8_12']; omega)
  rw [hm8_6, hm8_12'] at s1
  let r1 := Function.update m8 14 k
  -- 14 := 2k, 4k, 8k; 16 := 8k; 14 := 16k, 32k; 16 := 40k; 14 := 64k; 16 := 104k; 14 := 128k; 16 := 232k; 14 := 256k; 16 := 488k; 14 := 512k; 16 := 1000k
  have hr1_8 : r1 8 = 0 := by dsimp only [r1]; rw [Function.update_of_ne (by omega), hm8_8]
  have s2 := Exec.add (P := P_prog) (B := valBound n) (m := r1) hc8.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r1]; omega) (by simp [r1]; omega)
  rw [show r1 14 = k by simp [r1], show k + k = 2 * k by ring] at s2
  let r2 := Function.update r1 14 (2 * k)
  have s3 := Exec.add (P := P_prog) (B := valBound n) (m := r2) hc8.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r2]; omega) (by simp [r2]; omega)
  rw [show r2 14 = 2 * k by simp [r2], show 2 * k + 2 * k = 4 * k by ring] at s3
  let r3 := Function.update r2 14 (4 * k)
  have s4 := Exec.add (P := P_prog) (B := valBound n) (m := r3) hc8.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r3]; omega) (by simp [r3]; omega)
  rw [show r3 14 = 4 * k by simp [r3], show 4 * k + 4 * k = 8 * k by ring] at s4
  let r4 := Function.update r3 14 (8 * k)
  have hr4_8 : r4 8 = 0 := by dsimp only [r4, r3, r2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hr1_8]
  have s5 := Exec.add (P := P_prog) (B := valBound n) (m := r4) hc8.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r4]; omega) (by rw [hr4_8]; omega)
  rw [show r4 14 = 8 * k by simp [r4], hr4_8, add_zero] at s5
  let r5 := Function.update r4 16 (8 * k)
  have hr5_14 : r5 14 = 8 * k := by dsimp only [r5]; rw [Function.update_of_ne (by omega)]; simp [r4]
  have s6 := Exec.add (P := P_prog) (B := valBound n) (m := r5) hc8.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr5_14]; omega) (by rw [hr5_14]; omega)
  rw [hr5_14, show 8 * k + 8 * k = 16 * k by ring] at s6
  let r6 := Function.update r5 14 (16 * k)
  have s7 := Exec.add (P := P_prog) (B := valBound n) (m := r6) hc8.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r6]; omega) (by simp [r6]; omega)
  rw [show r6 14 = 16 * k by simp [r6], show 16 * k + 16 * k = 32 * k by ring] at s7
  let r7 := Function.update r6 14 (32 * k)
  have hr7_16 : r7 16 = 8 * k := by dsimp only [r7, r6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [r5]
  have s8 := Exec.add (P := P_prog) (B := valBound n) (m := r7) hc8.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr7_16]; omega) (by simp [r7]; omega)
  rw [hr7_16, show r7 14 = 32 * k by simp [r7], show 8 * k + 32 * k = 40 * k by ring] at s8
  let r8 := Function.update r7 16 (40 * k)
  have hr8_14 : r8 14 = 32 * k := by dsimp only [r8]; rw [Function.update_of_ne (by omega)]; simp [r7]
  have s9 := Exec.add (P := P_prog) (B := valBound n) (m := r8) hc8.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr8_14]; omega) (by rw [hr8_14]; omega)
  rw [hr8_14, show 32 * k + 32 * k = 64 * k by ring] at s9
  let r9 := Function.update r8 14 (64 * k)
  have hr9_16 : r9 16 = 40 * k := by dsimp only [r9]; rw [Function.update_of_ne (by omega)]; simp [r8]
  have s10 := Exec.add (P := P_prog) (B := valBound n) (m := r9) hc8.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr9_16]; omega) (by simp [r9]; omega)
  rw [hr9_16, show r9 14 = 64 * k by simp [r9], show 40 * k + 64 * k = 104 * k by ring] at s10
  let r10 := Function.update r9 16 (104 * k)
  have hr10_14 : r10 14 = 64 * k := by dsimp only [r10]; rw [Function.update_of_ne (by omega)]; simp [r9]
  have hc10 := hc8.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have s11 := Exec.add (P := P_prog) (B := valBound n) (m := r10) hc10.seq_left (by omega) (by omega) (by omega) (by rw [hr10_14]; omega) (by rw [hr10_14]; omega)
  rw [hr10_14, show 64 * k + 64 * k = 128 * k by ring] at s11
  let r11 := Function.update r10 14 (128 * k)
  have hr11_16 : r11 16 = 104 * k := by dsimp only [r11]; rw [Function.update_of_ne (by omega)]; simp [r10]
  have s12 := Exec.add (P := P_prog) (B := valBound n) (m := r11) hc10.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr11_16]; omega) (by simp [r11]; omega)
  rw [hr11_16, show r11 14 = 128 * k by simp [r11], show 104 * k + 128 * k = 232 * k by ring] at s12
  let r12 := Function.update r11 16 (232 * k)
  have hr12_14 : r12 14 = 128 * k := by dsimp only [r12]; rw [Function.update_of_ne (by omega)]; simp [r11]
  have s13 := Exec.add (P := P_prog) (B := valBound n) (m := r12) hc10.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr12_14]; omega) (by rw [hr12_14]; omega)
  rw [hr12_14, show 128 * k + 128 * k = 256 * k by ring] at s13
  let r13 := Function.update r12 14 (256 * k)
  have hr13_16 : r13 16 = 232 * k := by dsimp only [r13]; rw [Function.update_of_ne (by omega)]; simp [r12]
  have s14 := Exec.add (P := P_prog) (B := valBound n) (m := r13) hc10.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr13_16]; omega) (by simp [r13]; omega)
  rw [hr13_16, show r13 14 = 256 * k by simp [r13], show 232 * k + 256 * k = 488 * k by ring] at s14
  let r14 := Function.update r13 16 (488 * k)
  have hr14_14 : r14 14 = 256 * k := by dsimp only [r14]; rw [Function.update_of_ne (by omega)]; simp [r13]
  have s15 := Exec.add (P := P_prog) (B := valBound n) (m := r14) hc10.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr14_14]; omega) (by rw [hr14_14]; omega)
  rw [hr14_14, show 256 * k + 256 * k = 512 * k by ring] at s15
  let r15 := Function.update r14 14 (512 * k)
  have hr15_16 : r15 16 = 488 * k := by dsimp only [r15]; rw [Function.update_of_ne (by omega)]; simp [r14]
  have s16 := Exec.add (P := P_prog) (B := valBound n) (m := r15) hc10.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr15_16]; omega) (by simp [r15]; omega)
  rw [hr15_16, show r15 14 = 512 * k by simp [r15], show 488 * k + 512 * k = 1000 * k by ring] at s16
  let r16 := Function.update r15 16 (1000 * k)
  have hr16_fr : ∀ a, a ≠ 14 → a ≠ 16 → r16 a = m8 a := fun a h14 h16 => by
    dsimp only [r16, r15, r14, r13, r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1]
    rw [Function.update_of_ne h16, Function.update_of_ne h14, Function.update_of_ne h16, Function.update_of_ne h14,
        Function.update_of_ne h16, Function.update_of_ne h14, Function.update_of_ne h16, Function.update_of_ne h14,
        Function.update_of_ne h16, Function.update_of_ne h14, Function.update_of_ne h14, Function.update_of_ne h16,
        Function.update_of_ne h14, Function.update_of_ne h14, Function.update_of_ne h14, Function.update_of_ne h14]
  -- Compute 18 = 198 * n
  have hc16 := hc10.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hr16_6 : r16 6 = n := (hr16_fr 6 (by omega) (by omega)).trans hm8_6
  have hr16_8 : r16 8 = 0 := (hr16_fr 8 (by omega) (by omega)).trans hm8_8
  have s17 := Exec.add (P := P_prog) (B := valBound n) (m := r16) hc16.seq_left (by omega) (by omega) (by omega) (by rw [hr16_6]; omega) (by rw [hr16_6]; omega)
  rw [hr16_6, show n + n = 2 * n by ring] at s17
  let r17 := Function.update r16 14 (2 * n)
  have hr17_8 : r17 8 = 0 := by dsimp only [r17]; rw [Function.update_of_ne (by omega), hr16_8]
  have s18 := Exec.add (P := P_prog) (B := valBound n) (m := r17) hc16.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r17]; omega) (by rw [hr17_8]; omega)
  rw [show r17 14 = 2 * n by simp [r17], hr17_8, add_zero] at s18
  let r18 := Function.update r17 18 (2 * n)
  have hr18_14 : r18 14 = 2 * n := by dsimp only [r18]; rw [Function.update_of_ne (by omega)]; simp [r17]
  have s19 := Exec.add (P := P_prog) (B := valBound n) (m := r18) hc16.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr18_14]; omega) (by rw [hr18_14]; omega)
  rw [hr18_14, show 2 * n + 2 * n = 4 * n by ring] at s19
  let r19 := Function.update r18 14 (4 * n)
  have hr19_18 : r19 18 = 2 * n := by dsimp only [r19]; rw [Function.update_of_ne (by omega)]; simp [r18]
  have s20 := Exec.add (P := P_prog) (B := valBound n) (m := r19) hc16.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr19_18]; omega) (by simp [r19]; omega)
  rw [hr19_18, show r19 14 = 4 * n by simp [r19], show 2 * n + 4 * n = 6 * n by ring] at s20
  let r20 := Function.update r19 18 (6 * n)
  have hr20_14 : r20 14 = 4 * n := by dsimp only [r20]; rw [Function.update_of_ne (by omega)]; simp [r19]
  have s21 := Exec.add (P := P_prog) (B := valBound n) (m := r20) hc16.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr20_14]; omega) (by rw [hr20_14]; omega)
  rw [hr20_14, show 4 * n + 4 * n = 8 * n by ring] at s21
  let r21 := Function.update r20 14 (8 * n)
  have s22 := Exec.add (P := P_prog) (B := valBound n) (m := r21) hc16.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r21]; omega) (by simp [r21]; omega)
  rw [show r21 14 = 8 * n by simp [r21], show 8 * n + 8 * n = 16 * n by ring] at s22
  let r22 := Function.update r21 14 (16 * n)
  have s23 := Exec.add (P := P_prog) (B := valBound n) (m := r22) hc16.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r22]; omega) (by simp [r22]; omega)
  rw [show r22 14 = 16 * n by simp [r22], show 16 * n + 16 * n = 32 * n by ring] at s23
  let r23 := Function.update r22 14 (32 * n)
  have s24 := Exec.add (P := P_prog) (B := valBound n) (m := r23) hc16.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r23]; omega) (by simp [r23]; omega)
  rw [show r23 14 = 32 * n by simp [r23], show 32 * n + 32 * n = 64 * n by ring] at s24
  let r24 := Function.update r23 14 (64 * n)
  have hr24_18 : r24 18 = 6 * n := by
    dsimp only [r24, r23, r22, r21]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [r20]
  have s25 := Exec.add (P := P_prog) (B := valBound n) (m := r24) hc16.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr24_18]; omega) (by simp [r24]; omega)
  rw [hr24_18, show r24 14 = 64 * n by simp [r24], show 6 * n + 64 * n = 70 * n by ring] at s25
  let r25 := Function.update r24 18 (70 * n)
  have hr25_14 : r25 14 = 64 * n := by dsimp only [r25]; rw [Function.update_of_ne (by omega)]; simp [r24]
  have hc25 := hc16.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have s26 := Exec.add (P := P_prog) (B := valBound n) (m := r25) hc25.seq_left (by omega) (by omega) (by omega) (by rw [hr25_14]; omega) (by rw [hr25_14]; omega)
  rw [hr25_14, show 64 * n + 64 * n = 128 * n by ring] at s26
  let r26 := Function.update r25 14 (128 * n)
  have hr26_18 : r26 18 = 70 * n := by dsimp only [r26]; rw [Function.update_of_ne (by omega)]; simp [r25]
  have s27 := Exec.add (P := P_prog) (B := valBound n) (m := r26) hc25.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hr26_18]; omega) (by simp [r26]; omega)
  rw [hr26_18, show r26 14 = 128 * n by simp [r26], show 70 * n + 128 * n = 198 * n by ring] at s27
  let r27 := Function.update r26 18 (198 * n)
  have hr27_fr : ∀ a, a ≠ 14 → a ≠ 18 → r27 a = r16 a := fun a h14 h18 => by
    dsimp only [r27, r26, r25, r24, r23, r22, r21, r20, r19, r18, r17]
    rw [Function.update_of_ne h18, Function.update_of_ne h14, Function.update_of_ne h18, Function.update_of_ne h14,
        Function.update_of_ne h14, Function.update_of_ne h14, Function.update_of_ne h14, Function.update_of_ne h18,
        Function.update_of_ne h14, Function.update_of_ne h18, Function.update_of_ne h14]
  have hr27_16 : r27 16 = 1000 * k := (hr27_fr 16 (by omega) (by omega)).trans (by simp [r16])
  have s28 := Exec.sub (P := P_prog) (B := valBound n) (m := r27) hc25.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [r27]; omega) (by rw [hr27_16]; omega)
  rw [show r27 18 = 198 * n by simp [r27], hr27_16] at s28
  let r28 := Function.update r27 6 (198 * n - 1000 * k)
  have s29 := Exec.const (P := P_prog) (B := valBound n) (m := r28) hc25.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let r29 := Function.update r28 0 0
  have s30 := Exec.const (P := P_prog) (B := valBound n) (m := r29) hc25.seq_right.seq_right.seq_right.seq_right (by omega) (by omega)
  let r30 := Function.update r29 2 21
  have e_s25 := s26.seq (s27.seq (s28.seq (s29.seq s30)))
  have e_s16 := s17.seq (s18.seq (s19.seq (s20.seq (s21.seq (s22.seq (s23.seq (s24.seq (s25.seq e_s25))))))))
  have e_s10 := s11.seq (s12.seq (s13.seq (s14.seq (s15.seq (s16.seq e_s16)))))
  have e_s1 := s1.seq (s2.seq (s3.seq (s4.seq (s5.seq (s6.seq (s7.seq (s8.seq (s9.seq (s10.seq e_s10)))))))))
  let totSteps := 1 + (1 + (1 + (1 + (1 + (1 + (1 + (sw + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1))))))))))))))))))))))))))))))))))))
  have htot_le : totSteps ≤ 8 * n + 50 := by
    dsimp only [totSteps]; linarith [hsw]
  have e_all : Exec P_prog base progCheckRatio.len (valBound n) m r30 totSteps := by
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (ew.seq e_s1))))))) using 1
    simp [progCheckRatio, Stmt.seqs, Stmt.len]
  refine ⟨r30, totSteps, htot_le, e_all,
    by dsimp only [r30]; rw [Function.update_of_ne (by omega)]; simp [r29],
    by simp [r30],
    by dsimp only [r30, r29]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [r28, k],
    fun r => by
      dsimp only [r30, r29, r28]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          hr27_fr _ (by omega) (by omega), hr16_fr _ (by omega) (by omega), hm8_ge20 _ (by omega)]⟩

/-! ## Section 3: Branching Two-Stage Combinator (`pre → sub1 (even) → mid → if [6]=0 then sub2B else sub2A (odd) → mov 0 21 ; halt`) -/

def branchTwoStageProg (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) : List Instr :=
  let midBase := pre.len + 1
  let endBase := midBase + mid.len + 2
  let base1 := endBase + 2
  let baseA := base1 + 4 * sub1.length + 1
  let baseB := baseA + 4 * sub2A.length + 1
  pre.compile 0 ++ [Instr.jz 0 base1] ++
  mid.compile midBase ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
  [Instr.add 0 21 0, Instr.halt] ++
  RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 midBase] ++
  RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 endBase] ++
  RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 endBase]

lemma branch_contains_pre (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    Contains (branchTwoStageProg pre mid sub1 sub2A sub2B) 0 pre := by
  intro k hk; unfold branchTwoStageProg; simp only [Nat.zero_add, List.append_assoc]
  rw [List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
      List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]

lemma branch_contains_mid (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    Contains (branchTwoStageProg pre mid sub1 sub2A sub2B) (pre.len + 1) mid := by
  intro k hk; unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1]).length = pre.len + 1 := by simp [Stmt.compile_length]
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1]) ++ (mid.compile (pre.len + 1) ++ ([Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)])) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
      List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]

lemma branch_contains_sub1 (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    RAMReloc.ContainsRelocOff 20 (branchTwoStageProg pre mid sub1 sub2A sub2B) (pre.len + 1 + mid.len + 2 + 2) sub1 := by
  intro k hk; unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
      [Instr.add 0 21 0, Instr.halt]).length = base1 := by simp [Stmt.compile_length, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt]) ++
      (RAMReloc.relocProgOff 20 base1 sub1 ++ ([Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)])) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

lemma branch_contains_sub2A (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    RAMReloc.ContainsRelocOff 21 (branchTwoStageProg pre mid sub1 sub2A sub2B)
      (pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length + 1) sub2A := by
  intro k hk; unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)]).length = baseA := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, baseA, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)]) ++
      (RAMReloc.relocProgOff 21 baseA sub2A ++ ([Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)])) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

lemma branch_contains_sub2B (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    RAMReloc.ContainsRelocOff 21 (branchTwoStageProg pre mid sub1 sub2A sub2B)
      (pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length + 1 + 4 * sub2A.length + 1) sub2B := by
  intro k hk; unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
      RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]).length = baseB := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, baseB, baseA, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]) ++
      (RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

lemma branch_jz1 (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 2 + 2)) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      pre.compile 0 ++ ([Instr.jz 0 base1] ++ (mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)])) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [Stmt.compile_length]), Stmt.compile_length, Nat.sub_self]; rfl

lemma branch_jz_midB (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len]? =
      some (Instr.jz 6 (pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length + 1 + 4 * sub2A.length + 1)) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1)).length = pre.len + 1 + mid.len := by
    simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1)) ++
      ([Instr.jz 6 baseB, Instr.jz 0 baseA] ++ [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++
        [Instr.jz 0 (pre.len + 1)] ++ RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma branch_jz_midA (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len + 1]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length + 1)) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1)).length = pre.len + 1 + mid.len := by
    simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1)) ++
      ([Instr.jz 6 baseB, Instr.jz 0 baseA] ++ [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++
        [Instr.jz 0 (pre.len + 1)] ++ RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, show pre.len + 1 + mid.len + 1 - (pre.len + 1 + mid.len) = 1 by omega]; rfl

lemma branch_add_end (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len + 2]? = some (Instr.add 0 21 0) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA]).length =
      pre.len + 1 + mid.len + 2 := by simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA]) ++
      ([Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma branch_halt (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len + 2 + 1]? = some Instr.halt := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA]).length =
      pre.len + 1 + mid.len + 2 := by simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA]) ++
      ([Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)]) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, show pre.len + 1 + mid.len + 2 + 1 - (pre.len + 1 + mid.len + 2) = 1 by omega]; rfl

lemma branch_jz_back1 (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length]? =
      some (Instr.jz 0 (pre.len + 1)) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1).length = base1 + 4 * sub1.length := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1) ++
      ([Instr.jz 0 (pre.len + 1)] ++ (RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)])) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma branch_jz_backA (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length + 1 + 4 * sub2A.length]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 2)) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
      RAMReloc.relocProgOff 21 baseA sub2A).length = baseA + 4 * sub2A.length := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, baseA, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
        RAMReloc.relocProgOff 21 baseB sub2B ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 baseA sub2A) ++
      ([Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++ (RAMReloc.relocProgOff 21 baseB sub2B ++
        [Instr.jz 0 (pre.len + 1 + mid.len + 2)])) by simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma branch_jz_backB (pre mid : Stmt) (sub1 sub2A sub2B : List Instr) :
    (branchTwoStageProg pre mid sub1 sub2A sub2B)[pre.len + 1 + mid.len + 2 + 2 + 4 * sub1.length + 1 + 4 * sub2A.length + 1 + 4 * sub2B.length]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 2)) := by
  unfold branchTwoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 2 + 2
  set baseA := base1 + 4 * sub1.length + 1
  set baseB := baseA + 4 * sub2A.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 6 baseB, Instr.jz 0 baseA] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
      RAMReloc.relocProgOff 21 baseA sub2A ++ [Instr.jz 0 (pre.len + 1 + mid.len + 2)] ++
      RAMReloc.relocProgOff 21 baseB sub2B).length = baseB + 4 * sub2B.length := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, baseB, baseA, base1]; omega
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

theorem haltsWithin_branchTwoStage {pre mid : Stmt} {sub1 sub2A sub2B : List Instr}
    {m0 m1 sub1In : ℕ → ℕ} {B tPre tMid sub1Budget sub2Budget ans : ℕ}
    {QSub1 : (ℕ → ℕ) → Prop}
    (ePre : Exec (branchTwoStageProg pre mid sub1 sub2A sub2B) 0 pre.len B m0 m1 tPre)
    (hbm1 : RAMReloc.BankMatchOff 20 sub1In m1)
    (hSub1 : HaltsWithin sub1 sub1In sub1Budget QSub1)
    (hMid : ∀ m2 sub1Out, RAMReloc.BankMatchOff 20 sub1Out m2 → QSub1 sub1Out →
      (∀ a, RAMReloc.PreservedOff 20 a → m2 a = m1 a) →
      ∃ m3 sub2In tMid', tMid' ≤ tMid ∧
        Exec (branchTwoStageProg pre mid sub1 sub2A sub2B) (pre.len + 1) mid.len B m2 m3 tMid' ∧
        RAMReloc.BankMatchOff 21 sub2In m3 ∧
        m3 6 ≤ B ∧
        (m3 6 ≠ 0 → HaltsWithin sub2A sub2In sub2Budget (fun mem => mem 0 = ans)) ∧
        (m3 6 = 0 → HaltsWithin sub2B sub2In sub2Budget (fun mem => mem 0 = ans))) :
    let midBase := pre.len + 1
    let endBase := midBase + mid.len + 2
    let base1 := endBase + 2
    let baseA := base1 + 4 * sub1.length + 1
    let baseB := baseA + 4 * sub2A.length + 1
    HaltsWithin (branchTwoStageProg pre mid sub1 sub2A sub2B) m0
      (tPre * (8 * logLen B) +
       (1 + logLen 0 + logLen 0 + logLen base1) +
       RAMReloc.costFactor base1 sub1.length * (sub1Budget + 1) +
       (1 + logLen 0 + logLen 0 + logLen midBase) +
       tMid * (8 * logLen B) +
       (1 + logLen 6 + logLen baseB + logLen B) +
       (1 + logLen 0 + logLen 0 + logLen baseA) +
       max (RAMReloc.costFactor baseA sub2A.length) (RAMReloc.costFactor baseB sub2B.length) * (sub2Budget + 1) +
       (1 + logLen 0 + logLen 0 + logLen endBase) +
       (1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans))
      (fun m => m 0 = ans) := by
  intro midBase endBase base1 baseA baseB
  let P := branchTwoStageProg pre mid sub1 sub2A sub2B
  rcases RAMReloc.relocProgOff_sim (by omega) (by omega) (branch_contains_sub1 pre mid sub1 sub2A sub2B) hbm1 hSub1 with
    ⟨tSub1, m2, sub1Out, hrun1, hbm2, hQ1, hPres1, hcost1⟩
  rcases hMid m2 sub1Out hbm2 hQ1 hPres1 with ⟨m3, sub2In, tMid', htMid', eMid, hbm3, hm3_6B, hSubA, hSubB⟩
  have hjz1_s : step P ⟨pre.len, m1⟩ = ⟨base1, m1⟩ := by
    simp [step, P, branch_jz1, hbm1.1, base1, endBase, midBase]
  have hjz1_c : stepCost P ⟨pre.len, m1⟩ = 1 + logLen 0 + logLen 0 + logLen base1 := by
    simp [stepCost, P, branch_jz1, hbm1.1, base1, endBase, midBase]; omega
  have hjzb1_s : step P ⟨base1 + 4 * sub1.length, m2⟩ = ⟨midBase, m2⟩ := by
    simp [step, P, branch_jz_back1, hbm2.1, base1, endBase, midBase]
  have hjzb1_c : stepCost P ⟨base1 + 4 * sub1.length, m2⟩ = 1 + logLen 0 + logLen 0 + logLen midBase := by
    simp [stepCost, P, branch_jz_back1, hbm2.1, base1, endBase, midBase]; omega
  have r1 : run P ⟨0, m0⟩ tPre = ⟨pre.len, m1⟩ := by simpa using ePre.1
  have r2 : run P ⟨0, m0⟩ (tPre + 1) = ⟨base1, m1⟩ := by rw [run_add, r1]; simp [run, hjz1_s]
  have r3 : run P ⟨0, m0⟩ (tPre + 1 + tSub1) = ⟨base1 + 4 * sub1.length, m2⟩ := by rw [run_add, r2]; exact hrun1
  have r4 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1) = ⟨midBase, m2⟩ := by rw [run_add, r3]; simp [run, hjzb1_s]
  have r5 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid') = ⟨midBase + mid.len, m3⟩ := by rw [run_add, r4]; exact eMid.1
  have hlog6 : logLen (m3 6) ≤ logLen B := logLen_mono hm3_6B
  by_cases hfl : m3 6 = 0
  · -- Branch B: jump directly to baseB
    rcases RAMReloc.relocProgOff_sim (by omega) (by omega) (branch_contains_sub2B pre mid sub1 sub2A sub2B) hbm3 (hSubB hfl) with
      ⟨tSub2, m4, sub2Out, hrun2, hbm4, hQ2, _, hcost2⟩
    have hm4_0 : m4 0 = 0 := hbm4.1
    have hm4_21 : m4 21 = ans := by have := hbm4.2.2 0; unfold RAMReloc.physOff at this; simpa [hQ2] using this
    have hjzB_s : step P ⟨midBase + mid.len, m3⟩ = ⟨baseB, m3⟩ := by
      simp [step, P, branch_jz_midB, hfl, baseB, baseA, base1, endBase, midBase]
    have hjzB_c : stepCost P ⟨midBase + mid.len, m3⟩ = 1 + logLen 6 + logLen baseB + logLen (m3 6) := by
      simp [stepCost, P, branch_jz_midB, baseB, baseA, base1, endBase, midBase]
    have hjzbB_s : step P ⟨baseB + 4 * sub2B.length, m4⟩ = ⟨endBase, m4⟩ := by
      simp [step, P, branch_jz_backB, hbm4.1, baseB, baseA, base1, endBase, midBase]
    have hjzbB_c : stepCost P ⟨baseB + 4 * sub2B.length, m4⟩ = 1 + logLen 0 + logLen 0 + logLen endBase := by
      simp [stepCost, P, branch_jz_backB, hbm4.1, baseB, baseA, base1, endBase, midBase]; omega
    let m5 := Function.update m4 0 ans
    have hadd_s : step P ⟨endBase, m4⟩ = ⟨endBase + 1, m5⟩ := by
      simp [step, P, branch_add_end, hm4_21, hm4_0, m5, endBase, midBase]
    have hadd_c : stepCost P ⟨endBase, m4⟩ = 1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans := by
      simp [stepCost, P, branch_add_end, hm4_21, hm4_0, endBase, midBase]
    have r6 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1) = ⟨baseB, m3⟩ := by rw [run_add, r5]; simp [run, hjzB_s]
    have r7 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2) = ⟨baseB + 4 * sub2B.length, m4⟩ := by rw [run_add, r6]; exact hrun2
    have r8 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1) = ⟨endBase, m4⟩ := by rw [run_add, r7]; simp [run, hjzbB_s]
    have r9 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1 + 1) = ⟨endBase + 1, m5⟩ := by rw [run_add, r8]; simp [run, hadd_s]
    refine ⟨tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1 + 1, ?_, ?_, ?_⟩
    · rw [r9]; left; exact branch_halt pre mid sub1 sub2A sub2B
    · rw [runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add,
          r1, r2, r3, r4, r5, r6, r7, r8]
      have hc1 : runCost P ⟨0, m0⟩ tPre ≤ tPre * (8 * logLen B) := ePre.2
      have hc2 : runCost P ⟨pre.len, m1⟩ 1 = 1 + logLen 0 + logLen 0 + logLen base1 := by simp [runCost, hjz1_c]
      have hc4 : runCost P ⟨base1 + 4 * sub1.length, m2⟩ 1 = 1 + logLen 0 + logLen 0 + logLen midBase := by simp [runCost, hjzb1_c]
      have hc5 : runCost P ⟨midBase, m2⟩ tMid' ≤ tMid * (8 * logLen B) := le_trans eMid.2 (Nat.mul_le_mul_right _ htMid')
      have hc6 : runCost P ⟨midBase + mid.len, m3⟩ 1 = 1 + logLen 6 + logLen baseB + logLen (m3 6) := by simp [runCost, hjzB_c]
      have hc7 : runCost P ⟨baseB, m3⟩ tSub2 ≤ max (RAMReloc.costFactor baseA sub2A.length) (RAMReloc.costFactor baseB sub2B.length) * (sub2Budget + 1) :=
        le_trans hcost2 (Nat.mul_le_mul_right _ (le_max_right _ _))
      have hc8 : runCost P ⟨baseB + 4 * sub2B.length, m4⟩ 1 = 1 + logLen 0 + logLen 0 + logLen endBase := by simp [runCost, hjzbB_c]
      have hc9 : runCost P ⟨endBase, m4⟩ 1 = 1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans := by simp [runCost, hadd_c]
      dsimp only [P, baseB, baseA, base1, endBase, midBase] at *
      omega
    · rw [r9]; simp [m5]
  · -- Branch A: fall through jz 6 baseB, then jz 0 baseA
    rcases RAMReloc.relocProgOff_sim (by omega) (by omega) (branch_contains_sub2A pre mid sub1 sub2A sub2B) hbm3 (hSubA hfl) with
      ⟨tSub2, m4, sub2Out, hrun2, hbm4, hQ2, _, hcost2⟩
    have hm4_0 : m4 0 = 0 := hbm4.1
    have hm4_21 : m4 21 = ans := by have := hbm4.2.2 0; unfold RAMReloc.physOff at this; simpa [hQ2] using this
    have hjzB_s : step P ⟨midBase + mid.len, m3⟩ = ⟨midBase + mid.len + 1, m3⟩ := by
      simp [step, P, branch_jz_midB, hfl, baseB, baseA, base1, endBase, midBase]
    have hjzB_c : stepCost P ⟨midBase + mid.len, m3⟩ = 1 + logLen 6 + logLen baseB + logLen (m3 6) := by
      simp [stepCost, P, branch_jz_midB, baseB, baseA, base1, endBase, midBase]
    have hjzA_s : step P ⟨midBase + mid.len + 1, m3⟩ = ⟨baseA, m3⟩ := by
      simp [step, P, branch_jz_midA, hbm3.1, baseA, base1, endBase, midBase]
    have hjzA_c : stepCost P ⟨midBase + mid.len + 1, m3⟩ = 1 + logLen 0 + logLen 0 + logLen baseA := by
      simp [stepCost, P, branch_jz_midA, hbm3.1, baseA, base1, endBase, midBase]; omega
    have hjzbA_s : step P ⟨baseA + 4 * sub2A.length, m4⟩ = ⟨endBase, m4⟩ := by
      simp [step, P, branch_jz_backA, hbm4.1, baseA, base1, endBase, midBase]
    have hjzbA_c : stepCost P ⟨baseA + 4 * sub2A.length, m4⟩ = 1 + logLen 0 + logLen 0 + logLen endBase := by
      simp [stepCost, P, branch_jz_backA, hbm4.1, baseA, base1, endBase, midBase]; omega
    let m5 := Function.update m4 0 ans
    have hadd_s : step P ⟨endBase, m4⟩ = ⟨endBase + 1, m5⟩ := by
      simp [step, P, branch_add_end, hm4_21, hm4_0, m5, endBase, midBase]
    have hadd_c : stepCost P ⟨endBase, m4⟩ = 1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans := by
      simp [stepCost, P, branch_add_end, hm4_21, hm4_0, endBase, midBase]
    have r6 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1) = ⟨midBase + mid.len + 1, m3⟩ := by rw [run_add, r5]; simp [run, hjzB_s]
    have r7 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + 1) = ⟨baseA, m3⟩ := by rw [run_add, r6]; simp [run, hjzA_s]
    have r8 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + 1 + tSub2) = ⟨baseA + 4 * sub2A.length, m4⟩ := by rw [run_add, r7]; exact hrun2
    have r9 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + 1 + tSub2 + 1) = ⟨endBase, m4⟩ := by rw [run_add, r8]; simp [run, hjzbA_s]
    have r10 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + 1 + tSub2 + 1 + 1) = ⟨endBase + 1, m5⟩ := by rw [run_add, r9]; simp [run, hadd_s]
    refine ⟨tPre + 1 + tSub1 + 1 + tMid' + 1 + 1 + tSub2 + 1 + 1, ?_, ?_, ?_⟩
    · rw [r10]; left; exact branch_halt pre mid sub1 sub2A sub2B
    · rw [runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add,
          r1, r2, r3, r4, r5, r6, r7, r8, r9]
      have hc1 : runCost P ⟨0, m0⟩ tPre ≤ tPre * (8 * logLen B) := ePre.2
      have hc2 : runCost P ⟨pre.len, m1⟩ 1 = 1 + logLen 0 + logLen 0 + logLen base1 := by simp [runCost, hjz1_c]
      have hc4 : runCost P ⟨base1 + 4 * sub1.length, m2⟩ 1 = 1 + logLen 0 + logLen 0 + logLen midBase := by simp [runCost, hjzb1_c]
      have hc5 : runCost P ⟨midBase, m2⟩ tMid' ≤ tMid * (8 * logLen B) := le_trans eMid.2 (Nat.mul_le_mul_right _ htMid')
      have hc6 : runCost P ⟨midBase + mid.len, m3⟩ 1 = 1 + logLen 6 + logLen baseB + logLen (m3 6) := by simp [runCost, hjzB_c]
      have hc7 : runCost P ⟨midBase + mid.len + 1, m3⟩ 1 = 1 + logLen 0 + logLen 0 + logLen baseA := by simp [runCost, hjzA_c]
      have hc8 : runCost P ⟨baseA, m3⟩ tSub2 ≤ max (RAMReloc.costFactor baseA sub2A.length) (RAMReloc.costFactor baseB sub2B.length) * (sub2Budget + 1) :=
        le_trans hcost2 (Nat.mul_le_mul_right _ (le_max_left _ _))
      have hc9 : runCost P ⟨baseA + 4 * sub2A.length, m4⟩ 1 = 1 + logLen 0 + logLen 0 + logLen endBase := by simp [runCost, hjzbA_c]
      have hc10 : runCost P ⟨endBase, m4⟩ 1 = 1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans := by simp [runCost, hadd_c]
      dsimp only [P, baseB, baseA, base1, endBase, midBase] at *
      omega
    · rw [r10]; simp [m5]

/-! ## Section 4: Main Theorem Proof for `CountingLinExt33.theorem_2` -/

def preTheorem2 : Stmt :=
  .seq progSaveOrderToOdd (.seq progCopyOddToEven progCopyOddToBank21)

lemma preTheorem2_len : preTheorem2.len = 127 := by
  simp only [preTheorem2, Stmt.len, progSaveOrderToOdd_len, progCopyOddToEven_len, progCopyOddToBank21_len]

set_option maxHeartbeats 2000000 in
theorem theorem_2_proved :
    CountsInStarTime (fun _ _ => True) (fun n _ => (1.89 : ℝ) ^ n) := by
  apply countsInStarTime_of_time_only
  · intro n _ _
    exact one_le_pow₀ (by norm_num)
  · rcases CountingLinExt33.lemma_3 with ⟨prog3, c3, d3, h3⟩
    rcases DeadlineDPTimeMain.deadline_dp_time_proved with ⟨progDP, cDP, dDP, hDP⟩
    rcases CountingLinExt33.order_ideal_dp with ⟨progOI, cOI, dOI, hOI⟩
    let prog := branchTwoStageProg preTheorem2 progCheckRatio prog3 progDP progOI
    let midBase := preTheorem2.len + 1
    let endBase := midBase + progCheckRatio.len + 2
    let base1 := endBase + 2
    let baseA := base1 + 4 * prog3.length + 1
    let baseB := baseA + 4 * progDP.length + 1
    let cf1 := RAMReloc.costFactor base1 prog3.length
    let cf2 := max (RAMReloc.costFactor baseA progDP.length) (RAMReloc.costFactor baseB progOI.length)
    let cSub := max cDP cOI
    let d := max d3 (max dDP (max dOI 6))
    let c := 1000000000 + cf1 * (c3 + 10) + cf2 * (cSub + 10) +
        logLen base1 + logLen midBase + logLen baseA + logLen baseB + logLen endBase
    refine ⟨prog, c, d, ?_⟩
    intro n P a hval _
    have h2M := valBound_ge_2M n
    have hlogVB := logLen_valBound_le n
    have hlogEC : logLen (extensionCount P) ≤ 40 * (n + 1) ^ 2 :=
      le_trans (logLen_mono (extensionCount_le_valBound' P)) hlogVB
    -- 1. Execute `preTheorem2`
    have hc_pre := branch_contains_pre preTheorem2 progCheckRatio prog3 progDP progOI
    rcases hoare_saveOrderToOdd (P_prog := prog) (base := 0) a (by omega)
        hc_pre.seq_left (inputMem (encodeOrder a)) rfl with
      ⟨m1, t1, ht1, e1, hm1B, hm1Odd, hm1Ev0, hm1Hi0⟩
    rcases hoare_copyOddToEven (P_prog := prog) (base := 72) a (m0 := m1) (by omega)
        (by simpa [progSaveOrderToOdd_len] using hc_pre.seq_right.seq_left)
        m1 ⟨hm1B, hm1Odd, hm1Ev0, fun _ => rfl⟩ with
      ⟨m2, t2, ht2, e2, hm2B, hm2BM, hm2Odd⟩
    have hm2Odd_ord : ∀ k < 2 + n * n, m2 (2 * k + 65) = inputMem (encodeOrder a) k := fun k hk => by
      rw [hm2Odd (2 * k + 65) (by omega) (by omega)]; exact hm1Odd k hk
    have hm2Hi0 : ∀ addr, 2 * (2 + n * n) + 79 ≤ addr → m2 addr = 0 := fun addr ha => by
      by_cases hpar : addr % 2 = 0
      · have haddr_eq : addr = 2 * ((addr - 20) / 2) + 20 := by omega
        rw [haddr_eq]
        have := hm2BM.2.2 ((addr - 20) / 2)
        unfold RAMReloc.physOff RAMReloc.bankOff at this
        rw [this, encodeOrder_getD_ge a (by omega)]
      · rw [hm2Odd addr (by omega) (by omega)]; exact hm1Hi0 addr ha
    rcases hoare_copyOddToBank21 (P_prog := prog) (base := 97) a (m0 := m2) (by omega)
        (by simpa [progSaveOrderToOdd_len, progCopyOddToEven_len] using hc_pre.seq_right.seq_right)
        m2 ⟨hm2B, hm2Odd_ord, hm2Hi0, fun _ => rfl⟩ with
      ⟨m3, t3, ht3, e3, hm3B, hm3Odd21, hm3Ev⟩
    have ePre : Exec prog 0 preTheorem2.len (valBound n) (inputMem (encodeOrder a)) m3 (t1 + (t2 + t3)) := by
      have e23 := e2.seq (by convert e3 using 1; simp [progCopyOddToEven_len])
      convert e1.seq (by convert e23 using 1; simp [progSaveOrderToOdd_len]) using 1
      simp [preTheorem2, Stmt.len, progSaveOrderToOdd_len, progCopyOddToEven_len, progCopyOddToBank21_len]
    have htPre : t1 + (t2 + t3) ≤ 40 * n * n + 20 * n + 400 := by clear * - ht1 ht2 ht3; nlinarith
    have hbm3 : RAMReloc.BankMatchOff 20 (inputMem (encodeOrder a)) m3 := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hm3Ev 0 (Or.inl rfl)]; exact hm2BM.1
      · rw [hm3Ev 2 (Or.inr (Or.inl rfl))]; exact hm2BM.2.1
      · intro r
        rw [hm3Ev (RAMReloc.physOff 20 r) (Or.inr (Or.inr ⟨by unfold RAMReloc.physOff; omega, by unfold RAMReloc.physOff; omega⟩))]
        exact hm2BM.2.2 r
    -- 2. Apply `haltsWithin_branchTwoStage`
    have hSub1 := (h3 n P a hval).1
    let sub2Budget := ⌊polyBound cSub d n * (1.89 : ℝ) ^ n⌋₊
    have htb := CountingLinExt33.theorem_2_bounds
    have h189_pos : (0 : ℝ) ≤ (1.89 : ℝ) ^ n := pow_nonneg (by norm_num) n
    have hpoly_nonneg : (0 : ℝ) ≤ polyBound cSub d n := by
      unfold polyBound; positivity
    have hts := haltsWithin_branchTwoStage
      (pre := preTheorem2) (mid := progCheckRatio) (sub1 := prog3) (sub2A := progDP) (sub2B := progOI)
      (tMid := 8 * n + 50) (sub2Budget := sub2Budget) (ans := extensionCount P)
      ePre hbm3 hSub1 (by
        intro m4 sub1Out hbm4 hQ1 hPres1
        rcases hQ1 with ⟨B, ch, hout, hmax, _, _⟩
        have hm4_21 : m4 21 = n := by
          rw [hPres1 21 (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          have := hm3Odd21 0; simpa [encodeOrder_getD_zero] using this
        have hm4_B : ∀ v : Fin n, m4 (2 * v.val + 20) = if v ∈ B then 1 else 0 := fun v => by
          have := hbm4.2.2 v.val; unfold RAMReloc.physOff at this; rw [this]
          exact outputIs_indicator_getD hout v
        rcases hoare_checkRatio (P_prog := prog) (base := preTheorem2.len + 1) (B := B) (m0 := m4)
            (by rw [preTheorem2_len]; omega)
            (branch_contains_mid preTheorem2 progCheckRatio prog3 progDP progOI)
            m4 ⟨hm4_21, hm4_B, fun _ => rfl⟩ with
          ⟨m5, tMid', htMid', eMid, hm5_0, hm5_2, hm5_6, hm5_Od⟩
        have hbm5 : RAMReloc.BankMatchOff 21 (inputMem (encodeOrder a)) m5 := by
          refine ⟨hm5_0, hm5_2, fun r => ?_⟩
          unfold RAMReloc.physOff
          rw [hm5_Od r, hPres1 (2 * r + 21) (by unfold RAMReloc.PreservedOff RAMReloc.rTmp; omega)]
          exact hm3Odd21 r
        have hm5_6B : m5 6 ≤ valBound n := by
          rw [hm5_6]
          refine le_trans (Nat.sub_le _ _) ?_
          have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
          have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
          unfold valBound; nlinarith
        refine ⟨m5, inputMem (encodeOrder a), tMid', htMid', eMid, hbm5, hm5_6B, ?_, ?_⟩
        · -- Branch A: `m5 6 ≠ 0`, i.e., `1000 * (n - width P) < 198 * n`
          intro hnz
          rw [hm5_6, hmax.2] at hnz
          have hlt_nat : 1000 * (n - width P) < 198 * n := by omega
          have hdom_dp : 2 * (n - width P) < n := by omega
          have hlt_real : ((n - width P : ℕ) : ℝ) < 0.198 * (n : ℝ) := by
            have : (1000 : ℝ) * ((n - width P : ℕ) : ℝ) < (198 : ℝ) * (n : ℝ) := by exact_mod_cast hlt_nat
            linarith
          have hbound_dp : (2 : ℝ) ^ (n - width P) * (Nat.choose n (n - width P) : ℝ) ≤ (1.89 : ℝ) ^ n := by
            have h1 := htb.2.2.2 n (n - width P) hlt_real
            have h2 : ((500 / 401 : ℝ) * (802 / 99 : ℝ) ^ (0.198 : ℝ)) ^ n ≤ (1.89 : ℝ) ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith [htb.2.1]) n
            exact le_trans h1 h2
          have hpoly_dp : polyBound cDP dDP n ≤ polyBound cSub d n := by
            unfold polyBound
            apply mul_le_mul
            · exact_mod_cast le_max_left cDP cOI
            · exact pow_le_pow_right₀ (by linarith) (le_trans (le_max_left dDP _) (le_max_right d3 _))
            · positivity
            · positivity
          have hDP_run := (hDP n P a hval hdom_dp).1
          rcases hDP_run with ⟨t, hh, hc, hq⟩
          refine ⟨t, hh, le_trans hc (Nat.floor_mono ?_), hq⟩
          exact mul_le_mul hpoly_dp hbound_dp (by positivity) hpoly_nonneg
        · -- Branch B: `m5 6 = 0`, i.e., `198 * n ≤ 1000 * (n - width P)`
          intro hz
          rw [hm5_6, hmax.2] at hz
          have hge_nat : 198 * n ≤ 1000 * (n - width P) := by omega
          have hge_real : (0.198 : ℝ) * (n : ℝ) ≤ ((n - width P : ℕ) : ℝ) := by
            have : (198 : ℝ) * (n : ℝ) ≤ (1000 : ℝ) * ((n - width P : ℕ) : ℝ) := by exact_mod_cast hge_nat
            linarith
          have hbound_oi : (idealCount P Finset.univ : ℝ) ≤ (1.89 : ℝ) ^ n := by
            have h1 := CountingLinExt33.eq_2 n P
            have h2 := htb.2.2.1 n (n - width P) hge_real
            have h3 : (2 * (3 / 4 : ℝ) ^ (0.198 : ℝ)) ^ n ≤ (1.89 : ℝ) ^ n :=
              pow_le_pow_left₀ (by positivity) (by linarith [htb.1]) n
            exact le_trans h1 (le_trans h2 h3)
          have hpoly_oi : polyBound cOI dOI n ≤ polyBound cSub d n := by
            unfold polyBound
            apply mul_le_mul
            · exact_mod_cast le_max_right cDP cOI
            · exact pow_le_pow_right₀ (by linarith) (le_trans (le_trans (le_max_left dOI 6) (le_max_right dDP _)) (le_max_right d3 _))
            · positivity
            · positivity
          have hOI_run := (hOI n P a hval trivial).1
          rcases hOI_run with ⟨t, hh, hc, hq⟩
          refine ⟨t, hh, le_trans hc (Nat.floor_mono ?_), hq⟩
          exact mul_le_mul hpoly_oi hbound_oi (by positivity) hpoly_nonneg)
    -- 3. Bound total cost by `⌊polyBound c d n * (1.89 : ℝ) ^ n⌋₊`
    rcases hts with ⟨t_tot, hh_tot, hc_tot, hq_tot⟩
    refine ⟨t_tot, hh_tot, le_trans hc_tot ?_, hq_tot⟩
    have hnp : 1 ≤ n + 1 := Nat.succ_pos n
    have h1d : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) hnp
    have hpow2 : (n + 1) ^ 2 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_trans (by omega : 2 ≤ 6) (le_trans (le_max_right dOI 6) (le_trans (le_max_right dDP _) (le_max_right d3 _))))
    have hpow4 : (n + 1) ^ 4 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_trans (by omega : 4 ≤ 6) (le_trans (le_max_right dOI 6) (le_trans (le_max_right dDP _) (le_max_right d3 _))))
    have hd3_d : (n + 1) ^ d3 ≤ (n + 1) ^ d := Nat.pow_le_pow_right hnp (le_max_left _ _)
    have hfloor_c3 : ⌊polyBound c3 d3 n⌋₊ ≤ c3 * (n + 1) ^ d := by
      have hcast : ((c3 * (n + 1) ^ d3 : ℕ) : ℝ) = polyBound c3 d3 n := by unfold polyBound; push_cast; ring
      rw [← hcast, Nat.floor_natCast]; exact Nat.mul_le_mul_left c3 hd3_d
    have hlog0 : logLen 0 = 1 := by decide
    have hlog6 : logLen 6 = 4 := by decide
    have hlog21 : logLen 21 = 6 := by decide
    have hpre_cost : (t1 + (t2 + t3)) * (8 * logLen (valBound n)) ≤ 200000 * (n + 1) ^ 4 := by
      have h1 : t1 + (t2 + t3) ≤ 500 * (n + 1) ^ 2 := by clear * - htPre; nlinarith
      calc (t1 + (t2 + t3)) * (8 * logLen (valBound n))
          ≤ (500 * (n + 1) ^ 2) * (8 * (40 * (n + 1) ^ 2)) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 160000 * (n + 1) ^ 4 := by ring
        _ ≤ 200000 * (n + 1) ^ 4 := by omega
    have hmid_cost : (8 * n + 50) * (8 * logLen (valBound n)) ≤ 100000 * (n + 1) ^ 4 := by
      have h1 : 8 * n + 50 ≤ 50 * (n + 1) ^ 2 := by clear * -; nlinarith
      calc (8 * n + 50) * (8 * logLen (valBound n))
          ≤ (50 * (n + 1) ^ 2) * (8 * (40 * (n + 1) ^ 2)) := Nat.mul_le_mul h1 (Nat.mul_le_mul_left 8 hlogVB)
        _ = 16000 * (n + 1) ^ 4 := by ring
        _ ≤ 100000 * (n + 1) ^ 4 := by omega
    have h189_ge1 : (1 : ℝ) ≤ (1.89 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have hfloor_sub2 : (sub2Budget : ℝ) ≤ polyBound cSub d n * (1.89 : ℝ) ^ n :=
      Nat.floor_le (mul_nonneg hpoly_nonneg h189_pos)
    apply Nat.le_floor
    -- Move to ℝ so we can combine `sub2Budget` cleanly with `(1.89 : ℝ) ^ n`
    have hbound_real :
        ((t1 + (t2 + t3)) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base1) +
         cf1 * (⌊polyBound c3 d3 n⌋₊ + 1) +
         (1 + logLen 0 + logLen 0 + logLen midBase) +
         (8 * n + 50) * (8 * logLen (valBound n)) +
         (1 + logLen 6 + logLen baseB + logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen baseA) +
         cf2 * (sub2Budget + 1) +
         (1 + logLen 0 + logLen 0 + logLen endBase) +
         (1 + logLen 0 + logLen 21 + logLen 0 + logLen (extensionCount P) + logLen 0 + logLen (extensionCount P)) : ℝ) ≤
        polyBound c d n * (1.89 : ℝ) ^ n := by
      have hX_ge1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n := by
        have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
        nlinarith
      have hpow4_r : (((n + 1) ^ 4 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n := by
        have h1 : (((n + 1) ^ 4 : ℕ) : ℝ) ≤ (((n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hpow4
        have h2 : (((n + 1) ^ d : ℕ) : ℝ) = ((n : ℝ) + 1) ^ d := by push_cast; ring
        nlinarith
      have hpow2_r : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n := by
        have h1 : (((n + 1) ^ 2 : ℕ) : ℝ) ≤ (((n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hpow2
        have h2 : (((n + 1) ^ d : ℕ) : ℝ) = ((n : ℝ) + 1) ^ d := by push_cast; ring
        nlinarith
      have hpre_r : (((t1 + (t2 + t3)) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 200000 * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        have h1 : (((t1 + (t2 + t3)) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 200000 * (((n + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hpre_cost
        linarith
      have hmid_r : (((8 * n + 50) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 100000 * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        have h1 : (((8 * n + 50) * (8 * logLen (valBound n)) : ℕ) : ℝ) ≤ 100000 * (((n + 1) ^ 4 : ℕ) : ℝ) := by exact_mod_cast hmid_cost
        linarith
      have hvb_r : ((logLen (valBound n) : ℕ) : ℝ) ≤ 40 * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        have h1 : ((logLen (valBound n) : ℕ) : ℝ) ≤ 40 * (((n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlogVB
        linarith
      have hec_r : ((logLen (extensionCount P) : ℕ) : ℝ) ≤ 40 * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        have h1 : ((logLen (extensionCount P) : ℕ) : ℝ) ≤ 40 * (((n + 1) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hlogEC
        linarith
      have hsub1_r : ((cf1 * (⌊polyBound c3 d3 n⌋₊ + 1) : ℕ) : ℝ) ≤ (cf1 : ℝ) * ((c3 : ℝ) + 10) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        have h1 : ((⌊polyBound c3 d3 n⌋₊ : ℕ) : ℝ) ≤ (c3 : ℝ) * ((n : ℝ) + 1) ^ d := by
          have : ((⌊polyBound c3 d3 n⌋₊ : ℕ) : ℝ) ≤ ((c3 * (n + 1) ^ d : ℕ) : ℝ) := by exact_mod_cast hfloor_c3
          push_cast at this; linarith
        have h2 : (c3 : ℝ) * ((n : ℝ) + 1) ^ d ≤ (c3 : ℝ) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
          rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) h189_ge1
        have h3 : ((⌊polyBound c3 d3 n⌋₊ : ℕ) : ℝ) + 1 ≤ ((c3 : ℝ) + 10) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
          linarith
        push_cast
        have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) cf1)
        linarith
      have hsub2_r : ((cf2 * (sub2Budget + 1) : ℕ) : ℝ) ≤ (cf2 : ℝ) * ((cSub : ℝ) + 10) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        have h1 : (sub2Budget : ℝ) + 1 ≤ ((cSub : ℝ) + 10) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
          unfold polyBound at hfloor_sub2; linarith
        push_cast
        have := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) cf2)
        linarith
      have hlog_l1 : ((logLen base1 : ℕ) : ℝ) ≤ (logLen base1 : ℝ) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
      have hlog_l2 : ((logLen midBase : ℕ) : ℝ) ≤ (logLen midBase : ℝ) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
      have hlog_l3 : ((logLen baseA : ℕ) : ℝ) ≤ (logLen baseA : ℝ) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
      have hlog_l4 : ((logLen baseB : ℕ) : ℝ) ≤ (logLen baseB : ℝ) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
      have hlog_l5 : ((logLen endBase : ℕ) : ℝ) ≤ (logLen endBase : ℝ) * (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) hX_ge1
      have hpoly_eq : polyBound c d n * (1.89 : ℝ) ^ n =
          (1000000000 + (cf1 : ℝ) * ((c3 : ℝ) + 10) + (cf2 : ℝ) * ((cSub : ℝ) + 10) +
            (logLen base1 : ℝ) + (logLen midBase : ℝ) + (logLen baseA : ℝ) + (logLen baseB : ℝ) + (logLen endBase : ℝ)) *
          (((n : ℝ) + 1) ^ d * (1.89 : ℝ) ^ n) := by
        unfold polyBound; dsimp only [c]; push_cast; ring
      rw [hpoly_eq, hlog0, hlog6, hlog21]
      push_cast at hpre_r hmid_r hvb_r hec_r hsub1_r hsub2_r ⊢
      linarith
    have hcast_eq :
        (((t1 + (t2 + t3)) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base1) +
         cf1 * (⌊polyBound c3 d3 n⌋₊ + 1) +
         (1 + logLen 0 + logLen 0 + logLen midBase) +
         (8 * n + 50) * (8 * logLen (valBound n)) +
         (1 + logLen 6 + logLen baseB + logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen baseA) +
         cf2 * (sub2Budget + 1) +
         (1 + logLen 0 + logLen 0 + logLen endBase) +
         (1 + logLen 0 + logLen 21 + logLen 0 + logLen (extensionCount P) + logLen 0 + logLen (extensionCount P)) : ℕ) : ℝ) =
        ((t1 + (t2 + t3)) * (8 * logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen base1) +
         cf1 * (⌊polyBound c3 d3 n⌋₊ + 1) +
         (1 + logLen 0 + logLen 0 + logLen midBase) +
         (8 * n + 50) * (8 * logLen (valBound n)) +
         (1 + logLen 6 + logLen baseB + logLen (valBound n)) +
         (1 + logLen 0 + logLen 0 + logLen baseA) +
         cf2 * (sub2Budget + 1) +
         (1 + logLen 0 + logLen 0 + logLen endBase) +
         (1 + logLen 0 + logLen 21 + logLen 0 + logLen (extensionCount P) + logLen 0 + logLen (extensionCount P)) : ℝ) := by
      push_cast; rfl
    dsimp only [cf1, cf2, baseB, baseA, base1, endBase, midBase] at hbound_real hcast_eq ⊢
    rw [hcast_eq]
    exact hbound_real

end Theorem2Main

open CountingLinExt33.Main MinrankTW CountingLinExt33 in
theorem solution :
    CountsInStarTime (fun _ _ => True) (fun n _ => (1.89 : ℝ) ^ n) :=
  Theorem2Main.theorem_2_proved
