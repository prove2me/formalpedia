-- Prove2me | Definitions.hex_56.hex_2b.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_I
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_I
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:26:02.308142+00:00
-- url     : https://prove2.me/theorems/562b1db7-5e30-58cc-afba-072594625d62
-- title:
--   ENUM library I: generic loops (copy, powers, binomials, absolute sums, doubling) and the ternary code table
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source. It contains RAM loops with verified cost for copying a frame, computing $2^m$ and $3^m$, binomial coefficients, $\sum_i |F_i|$, the power of two $2^{\lfloor\log_2 M\rfloor+1}$ by doubling, and the loop that tabulates the base-3 codes with at most $w$ nonzero digits.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_0c.hex_f5.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_FH
set_option maxHeartbeats 1000000

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def cpOps : List Op := [.add 3 8 5, .rd 4 7 3, .add 3 1 5, .wr 9 3 4]
def cpS : Stm := Stm.forS 5 6 11 (.ops cpOps)

def absS : Stm := Stm.forS 5 6 11 (.seq (.ops [.add 4 8 5, .rd 4 7 4])
  (.ite 4 (.ops [.add 3 3 4]) (.ops [.sub 3 3 4])))

def pw2S : Stm := Stm.forS 5 6 11 (.ops [.mul 3 3 12])

def binOps : List Op := [.sub 4 2 5, .mul 3 3 4, .add 4 5 11, .div 3 3 4]
def binS : Stm := Stm.forS 5 6 11 (.ops binOps)

def dblOps : List Op := [.mul 3 3 12, .sub 4 2 3, .add 4 4 11]
def dblS : Stm := .loop 4 (.ops dblOps)

section GEN
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem Sem_cp (SFr so DFr doff cnt V : ℕ) (σ : St) (hSK : SFr < K) (hS1 : SFr ≠ 1)
    (hD : 2 ≤ DFr) (hDK : DFr < K) (hSD : SFr ≠ DFr)
    (hval : ∀ i < cnt, |σ SFr (so + i)| ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : so + doff + cnt + SFr + DFr + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h5 : σ 1 5 = 0) (h6 : σ 1 6 = cnt) (h7 : σ 1 7 = SFr) (h8 : σ 1 8 = so)
    (h9 : σ 1 9 = DFr) (h1 : σ 1 1 = doff) :
    Sem K Wb low cpS σ (fun y =>
      (∀ j, y DFr j = if doff ≤ j ∧ j < doff + cnt then σ SFr (so + (j - doff)) else σ DFr j) ∧
      (∀ t i, t ≠ 1 → t ≠ DFr → y t i = σ t i) ∧ (∀ r, r ∉ [3, 4, 5, 6] → y 1 r = σ 1 r))
      ((cnt + 1) * (4 * U K Wb + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  let J : ℕ → St → Prop := fun k x =>
    (∀ j, x DFr j = if doff ≤ j ∧ j < doff + k then σ SFr (so + (j - doff)) else σ DFr j) ∧
    (∀ t i, t ≠ 1 → t ≠ DFr → x t i = σ t i) ∧ (∀ r, r ∉ [3, 4, 5, 6] → x 1 r = σ 1 r)
  refine Sem.cost_mono (Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.ops cpOps) cnt 0 le_rfl J (4 * U K Wb) (by positivity) σ _
    ?hJ ?h0 h6 h5 h11 (hb _ (by rw [abs_le]; constructor <;> push_cast <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> push_cast <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> push_cast <;> omega)) ?hbody ?hexit) (le_of_eq (by ring))
  case hJ =>
    rintro k x v w ⟨j1, j2, j3⟩
    refine ⟨fun i => by rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact j1 i,
      fun t i ht h2 => by rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact j2 t i ht h2,
      fun r hr => ?_⟩
    have a1 : r ≠ 6 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 5 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j3 r hr
  case h0 => exact ⟨fun j => by simp, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  case hexit => rintro x hx - - -; exact hx
  case hbody =>
    rintro k x hk ⟨j1, j2, j3⟩ hri hrc hone
    have r7 : x 1 7 = SFr := by rw [j3 7 (by decide), h7]
    have r8 : x 1 8 = so := by rw [j3 8 (by decide), h8]
    have r9 : x 1 9 = DFr := by rw [j3 9 (by decide), h9]
    have r1 : x 1 1 = doff := by rw [j3 1 (by decide), h1]
    have r5 : x 1 5 = k := by rw [hri]; simp
    have hxS : x SFr (so + k) = σ SFr (so + k) := j2 SFr _ (by omega) hSD
    have hv := hval k hk
    have a7 : (1 : ℕ) ≠ SFr := Ne.symm hS1
    have a9 : (1 : ℕ) ≠ DFr := by omega
    have hD1' : DFr ≠ 1 := by omega
    refine ⟨by simp [Op.regs, cpOps], ?_, ?_, by norm_num [cpOps]⟩
    · simp only [cpOps, okOps, Op.ok, Op.sem, vupd_apply]
      have hD1 : DFr ≠ 1 := by omega
      simp only [r7, r8, r9, r1, r5, a7, a9, hS1, hD1, Nat.reduceEqDiff, ↓reduceIte, true_and,
        and_true, false_and, and_false]
      simp only [show (so : ℤ) + k = ((so + k : ℕ) : ℤ) by push_cast; ring,
        show (doff : ℤ) + k = ((doff + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, hxS,
        hS1, hD1, a7, a9, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, false_and, and_false]
      repeat' apply And.intro
      all_goals first
        | (apply hb; assumption)
        | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
        | omega
    · simp only [cpOps, runOps, Op.sem]
      refine ⟨⟨fun j => ?_, fun t i ht h2 => ?_, fun r hr => ?_⟩, ?_, ?_, ?_⟩
      · have hD1 : DFr ≠ 1 := by omega
        simp only [vupd_apply, r7, r8, r9, r1, r5, a7, a9, hS1, hD1, Nat.reduceEqDiff, ↓reduceIte,
          true_and, and_true, false_and, and_false]
        simp only [show (so : ℤ) + k = ((so + k : ℕ) : ℤ) by push_cast; ring,
          show (doff : ℤ) + k = ((doff + k : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast, hxS,
          j1 j, hS1, hD1, a7, a9, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, false_and,
          and_false]
        by_cases hj : j = doff + k
        · subst hj; simp [show doff + k - doff = k by omega]
        · simp only [hj, and_false, if_false]
          split_ifs <;> first | rfl | (exfalso; omega)
      · simp [vupd_apply, ht, h2, r9, j2 t i ht h2]
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, j3 r, r9, hD1', a9]
      all_goals simp [vupd_apply, hone, r9, hD1', a9]

theorem Sem_pw2 (e V : ℕ) (σ : St) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 2 ^ (e + 1) + e + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h5 : σ 1 5 = 0) (h6 : σ 1 6 = e) (h3 : σ 1 3 = 1) :
    Sem K Wb low pw2S σ (fun y => y 1 3 = ((2 ^ e : ℕ) : ℤ) ∧ (∀ t i, t ≠ 1 → y t i = σ t i) ∧
      (∀ r, r ∉ [3, 5, 6] → y 1 r = σ 1 r))
      ((e + 1) * (1 * U K Wb + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hE : e + 2 ≤ V := by have h2 : 0 ≤ 2 ^ (e + 1) := Nat.zero_le _; linarith
  let J : ℕ → St → Prop := fun k x => x 1 3 = ((2 ^ k : ℕ) : ℤ) ∧
    (∀ t i, t ≠ 1 → x t i = σ t i) ∧ (∀ r, r ∉ [3, 5, 6] → x 1 r = σ 1 r)
  refine Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.ops [.mul 3 3 12]) e 0 le_rfl J (1 * U K Wb) (by positivity) σ _
    ?hJ ⟨by rw [h3]; simp, fun _ _ _ => rfl, fun _ _ => rfl⟩ h6 h5 h11
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega)) ?hbody ?hexit
  case hJ =>
    rintro k x v w ⟨j1, j2, j3⟩
    refine ⟨by simp [vupd_apply, j1], fun t i ht => by simp [vupd_apply, ht, j2 t i ht],
      fun r hr => ?_⟩
    have a1 : r ≠ 6 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 5 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j3 r hr
  case hexit => rintro x hx - - -; exact hx
  case hbody =>
    rintro k x hk ⟨j1, j2, j3⟩ hri hrc hone
    have r12 : x 1 12 = 2 := by rw [j3 12 (by decide), h12]
    have hpk : 2 ^ k ≤ 2 ^ (e + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hkV : 2 ^ k ≤ V := by omega
    refine ⟨by simp [Op.regs], ⟨⟨hb _ (by rw [j1, abs_of_nonneg (by positivity)]; exact_mod_cast hkV),
      hb _ (by rw [r12]; rw [abs_le]; constructor <;> omega)⟩, trivial⟩, ?_, by norm_num⟩
    simp only [runOps, Op.sem]
    refine ⟨⟨by simp [vupd_apply, j1, r12, pow_succ], fun t i ht => by simp [vupd_apply, ht, j2 t i ht],
      fun r hr => ?_⟩, by simp [vupd_apply], by simp [vupd_apply], by simp [vupd_apply, hone]⟩
    have a1 : r ≠ 3 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1]; exact j3 r hr

theorem Sem_bin (m e V : ℕ) (σ : St) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 2 ^ m * (m + 1) + m + e + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h5 : σ 1 5 = 0) (h6 : σ 1 6 = e) (h3 : σ 1 3 = 1) (h2 : σ 1 2 = m) :
    Sem K Wb low binS σ (fun y => y 1 3 = ((m.choose e : ℕ) : ℤ) ∧ (∀ t i, t ≠ 1 → y t i = σ t i) ∧
      (∀ r, r ∉ [3, 4, 5, 6] → y 1 r = σ 1 r))
      ((e + 1) * (4 * U K Wb + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  let J : ℕ → St → Prop := fun k x => x 1 3 = ((m.choose k : ℕ) : ℤ) ∧
    (∀ t i, t ≠ 1 → x t i = σ t i) ∧ (∀ r, r ∉ [3, 4, 5, 6] → x 1 r = σ 1 r)
  refine Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (.ops binOps) e 0 le_rfl J (4 * U K Wb) (by positivity) σ _
    ?hJ ⟨by rw [h3]; simp, fun _ _ _ => rfl, fun _ _ => rfl⟩ h6 h5 h11
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega)) ?hbody ?hexit
  case hJ =>
    rintro k x v w ⟨j1, j2, j3⟩
    refine ⟨by simp [vupd_apply, j1], fun t i ht => by simp [vupd_apply, ht, j2 t i ht],
      fun r hr => ?_⟩
    have a1 : r ≠ 6 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 5 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j3 r hr
  case hexit => rintro x hx - - -; exact hx
  case hbody =>
    rintro k x hk ⟨j1, j2, j3⟩ hri hrc hone
    have r2 : x 1 2 = m := by rw [j3 2 (by decide), h2]
    have r5 : x 1 5 = k := by rw [hri]; simp
    have hc1 : m.choose k ≤ 2 ^ m := Nat.choose_le_two_pow m k
    have hc2 : m.choose k * (m + 1) ≤ 2 ^ m * (m + 1) := Nat.mul_le_mul_right _ hc1
    have hcz : ((m.choose k : ℕ) : ℤ) * ((m : ℤ) - k) = ((m.choose (k + 1) * (k + 1) : ℕ) : ℤ) := by
      rcases le_or_gt k m with h | h
      · rw [Nat.choose_succ_right_eq]; push_cast [h]; ring
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    have hdiv : ((m.choose (k + 1) * (k + 1) : ℕ) : ℤ) / ((k : ℤ) + 1) = m.choose (k + 1) := by
      push_cast; rw [Int.mul_ediv_cancel _ (by omega)]
    have hab1 : |((m.choose k : ℕ) : ℤ) * ((m : ℤ) - k)| ≤ V := by
      rw [hcz, abs_of_nonneg (by positivity)]
      have : m.choose (k + 1) * (k + 1) ≤ 2 ^ m * (m + 1) := by
        rcases le_or_gt (k + 1) m with h | h
        · exact Nat.mul_le_mul (Nat.choose_le_two_pow m _) (by omega)
        · rcases Nat.lt_or_ge m (k + 1) with h' | h'
          · rw [Nat.choose_eq_zero_of_lt h']; simp
          · have : m = k + 1 := by omega
            subst this; rw [Nat.choose_self, one_mul]
            exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
      exact_mod_cast (show m.choose (k + 1) * (k + 1) ≤ V by omega)
    refine ⟨by simp [Op.regs, binOps], ?_, ?_, by norm_num [binOps]⟩
    · have hcV : m.choose k ≤ V := by
        have := Nat.le_mul_of_pos_right (2 ^ m) (show 0 < m + 1 by omega); omega
      simp only [binOps, okOps, Op.ok, Op.sem, vupd_apply]
      simp only [r2, r5, j1, hone, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true]
      repeat' apply And.intro
      all_goals first
        | (apply hb; exact hab1)
        | (apply hb; rw [abs_le]; constructor <;> omega)
        | (apply hb; rw [abs_of_nonneg (by positivity)]; exact_mod_cast hcV)
    · simp only [binOps, runOps, Op.sem]
      refine ⟨⟨?_, fun t i ht => by simp [vupd_apply, ht, j2 t i ht], fun r hr => ?_⟩, ?_, ?_, ?_⟩
      · simp only [vupd_apply, r2, r5, j1, hone, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true]
        rw [hcz, hdiv]
      · have hr' := hr
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
        simp [vupd_apply, hr.1, hr.2.1, j3 r hr']
      all_goals simp [vupd_apply, hone]

theorem Sem_abs (F off cnt V : ℕ) (a0 : ℤ) (σ : St) (hFK : F < K) (hF1 : F ≠ 1)
    (hval : ∀ i < cnt, |σ F (off + i)| ≤ V)
    (hsum : |a0| + ∑ i ∈ Finset.range cnt, |σ F (off + i)| ≤ V) (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : off + cnt + F + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h5 : σ 1 5 = 0) (h6 : σ 1 6 = cnt) (h7 : σ 1 7 = F) (h8 : σ 1 8 = off)
    (h3 : σ 1 3 = a0) :
    Sem K Wb low absS σ (fun y => y 1 3 = a0 + ∑ i ∈ Finset.range cnt, |σ F (off + i)| ∧
      (∀ t i, t ≠ 1 → y t i = σ t i) ∧ (∀ r, r ∉ [3, 4, 5, 6] → y 1 r = σ 1 r))
      ((cnt + 1) * ((2 * U K Wb + (1 * U K Wb + U K Wb)) + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have a7 : (1 : ℕ) ≠ F := Ne.symm hF1
  have hpart : ∀ k ≤ cnt, abs (a0 + ∑ i ∈ Finset.range k, |σ F (off + i)|) ≤ V := fun k hk => by
    have h1 : ∑ i ∈ Finset.range k, |σ F (off + i)| ≤ ∑ i ∈ Finset.range cnt, |σ F (off + i)| :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk) (fun _ _ _ => abs_nonneg _)
    have h2 : 0 ≤ ∑ i ∈ Finset.range k, |σ F (off + i)| :=
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    calc abs (a0 + ∑ i ∈ Finset.range k, |σ F (off + i)|) ≤ |a0| + abs (∑ i ∈ Finset.range k, |σ F (off + i)|) :=
          abs_add_le _ _
      _ ≤ V := by rw [abs_of_nonneg h2]; linarith
  let J : ℕ → St → Prop := fun k x => x 1 3 = a0 + ∑ i ∈ Finset.range k, |σ F (off + i)| ∧
    (∀ t i, t ≠ 1 → x t i = σ t i) ∧ (∀ r, r ∉ [3, 4, 5, 6] → x 1 r = σ 1 r)
  refine Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) _ cnt 0 le_rfl J (2 * U K Wb + (1 * U K Wb + U K Wb))
    (by positivity) σ _ ?hJ ⟨by rw [h3]; simp, fun _ _ _ => rfl, fun _ _ => rfl⟩ h6 h5 h11
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega))
    (hb _ (by rw [abs_le]; constructor <;> omega)) ?hbody ?hexit
  case hJ =>
    rintro k x v w ⟨j1, j2, j3⟩
    refine ⟨by simp [vupd_apply, j1], fun t i ht => by simp [vupd_apply, ht, j2 t i ht],
      fun r hr => ?_⟩
    have a1 : r ≠ 6 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 5 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j3 r hr
  case hexit => rintro x hx - - -; exact hx
  case hbody =>
    rintro k x hk ⟨j1, j2, j3⟩ hri hrc hone
    have r7 : x 1 7 = F := by rw [j3 7 (by decide), h7]
    have r8 : x 1 8 = off := by rw [j3 8 (by decide), h8]
    have r5 : x 1 5 = k := by rw [hri]; simp
    have hxF : x F (off + k) = σ F (off + k) := j2 F _ hF1
    have hv := hval k hk
    have e1 : (off : ℤ) + k = ((off + k : ℕ) : ℤ) := by push_cast; ring
    refine Sem.seq' (R₁ := fun y => y = runOps low [.add 4 8 5, .rd 4 7 4] x)
      ⟨by simp [Op.regs], ?_, rfl, by norm_num⟩ fun σ₁ hσ₁ => ?_
    · simp only [okOps, Op.ok, Op.sem, vupd_apply]
      simp only [r7, r8, r5, a7, hF1, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, e1,
        Int.toNat_natCast, hxF, false_and, and_false]
      repeat' apply And.intro
      all_goals first
        | (apply hb; assumption)
        | (apply hb; rw [abs_le]; constructor <;> push_cast <;> omega)
        | omega
    have s4 : σ₁ 1 4 = σ F (off + k) := by
      rw [hσ₁]; simp only [runOps, Op.sem, vupd_apply]
      simp only [r7, r8, r5, a7, hF1, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, e1,
        Int.toNat_natCast, hxF, false_and, and_false]
    have s3 : σ₁ 1 3 = x 1 3 := by rw [hσ₁]; simp [runOps, Op.sem, vupd_apply]
    have sfr : ∀ t i, t ≠ 1 → σ₁ t i = x t i := fun t i ht => by
      rw [hσ₁]; simp [runOps, Op.sem, vupd_apply, ht]
    have sreg : ∀ r, r ≠ 4 → σ₁ 1 r = x 1 r := fun r hr => by
      rw [hσ₁]; simp [runOps, Op.sem, vupd_apply, hr]
    have hJ1 : |x 1 3| ≤ V := by rw [j1]; exact hpart k hk.le
    have hJ2 := hpart (k + 1) hk
    rw [Finset.sum_range_succ] at hJ2
    have post : ∀ y : St, y 1 3 = x 1 3 + |σ F (off + k)| → (∀ t i, t ≠ 1 → y t i = σ₁ t i) →
        (∀ r, r ≠ 3 → y 1 r = σ₁ 1 r) →
        J (k + 1) y ∧ y 1 5 = x 1 5 ∧ y 1 6 = x 1 6 ∧ y 1 11 = 1 := by
      intro y y3 yfr yreg
      refine ⟨⟨by rw [y3, j1, Finset.sum_range_succ]; ring, fun t i ht => by rw [yfr t i ht, sfr t i ht,
        j2 t i ht], fun r hr => ?_⟩, by rw [yreg 5 (by decide), sreg 5 (by decide)],
        by rw [yreg 6 (by decide), sreg 6 (by decide)],
        by rw [yreg 11 (by decide), sreg 11 (by decide), hone]⟩
      have a3 : r ≠ 3 := fun h => hr (by subst h; decide)
      have a4 : r ≠ 4 := fun h => hr (by subst h; decide)
      rw [yreg r a3, sreg r a4, j3 r hr]
    refine ⟨by norm_num, by rw [s4]; exact hb _ (by linarith [abs_nonneg (σ F (off + k))]),
      fun hp => ⟨by simp [Op.regs], ⟨⟨hb _ (by rw [s3]; exact hJ1), hb _ (by rw [s4]; exact hv)⟩, trivial⟩,
        post _ (by simp [runOps, Op.sem, vupd_apply, s3, s4, abs_of_pos (s4 ▸ hp)])
          (fun t i ht => by simp [runOps, Op.sem, vupd_apply, ht])
          (fun r hr => by simp [runOps, Op.sem, vupd_apply, hr]), by norm_num⟩,
      fun hn => ⟨by simp [Op.regs], ⟨⟨hb _ (by rw [s3]; exact hJ1), hb _ (by rw [s4]; exact hv)⟩, trivial⟩,
        post _ (by simp [runOps, Op.sem, vupd_apply, s3, s4, abs_of_nonpos (s4 ▸ hn)]; ring)
          (fun t i ht => by simp [runOps, Op.sem, vupd_apply, ht])
          (fun r hr => by simp [runOps, Op.sem, vupd_apply, hr]), by norm_num⟩⟩

theorem Sem_dbl (M V : ℕ) (σ : St) (hM : 1 ≤ M) (hVW : wordLen (V : ℤ) ≤ Wb) (hV : 2 * M + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h2 : σ 1 2 = M) (h3 : σ 1 3 = 1) (h4 : σ 1 4 = M) :
    Sem K Wb low dblS σ (fun y => y 1 3 = ((2 ^ (Nat.log 2 M + 1) : ℕ) : ℤ) ∧
      (∀ t i, t ≠ 1 → y t i = σ t i) ∧ (∀ r, r ∉ [3, 4] → y 1 r = σ 1 r))
      (((Nat.log 2 M + 1 : ℕ) + 1) * (3 * U K Wb + U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  set L := Nat.log 2 M with hL
  have hML : M < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) M
  have hLM : 2 ^ L ≤ M := Nat.pow_log_le_self 2 (by omega)
  have h2L : 2 ^ (L + 1) ≤ 2 * M := by rw [pow_succ]; omega
  let I : St → Prop := fun x => ∃ k ≤ L + 1, x 1 3 = ((2 ^ k : ℕ) : ℤ) ∧
    x 1 4 = (M : ℤ) - ((2 ^ k : ℕ) : ℤ) + 1 ∧
    (∀ t i, t ≠ 1 → x t i = σ t i) ∧ (∀ r, r ∉ [3, 4] → x 1 r = σ 1 r)
  refine ⟨by norm_num, I, fun x => L + 1 - Nat.log 2 (x 1 3).toNat, 3 * U K Wb,
    ⟨0, by omega, by rw [h3]; simp, by rw [h4]; simp, fun _ _ _ => rfl, fun _ _ => rfl⟩,
    by positivity, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨k, hk, x3, x4, -, -⟩
    have : 2 ^ k ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) hk
    have hP : 2 ^ k ≤ 2 * M := le_trans this h2L
    generalize 2 ^ k = P at hP x4
    apply hb; rw [x4, abs_le]; constructor <;> omega
  · rintro x ⟨k, hk, x3, x4, xfr, xreg⟩ hpos
    have r2 : x 1 2 = M := by rw [xreg 2 (by decide), h2]
    have r12 : x 1 12 = 2 := by rw [xreg 12 (by decide), h12]
    have r11 : x 1 11 = 1 := by rw [xreg 11 (by decide), h11]
    have hkM : 2 ^ k ≤ M := by rw [x4] at hpos; omega
    have hkL : k ≤ L := Nat.le_log_of_pow_le (by norm_num) hkM
    have hpk : 2 ^ (k + 1) ≤ 2 * M := by rw [pow_succ]; omega
    refine ⟨by simp [Op.regs, dblOps], ?_, ?_, by norm_num [dblOps]⟩
    · simp only [dblOps, okOps, Op.ok, Op.sem, vupd_apply]
      simp only [x3, r12, r2, r11, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true]
      have : ((2 ^ k : ℕ) : ℤ) * 2 = ((2 ^ (k + 1) : ℕ) : ℤ) := by rw [pow_succ]; push_cast; ring
      simp only [this]
      generalize 2 ^ (k + 1) = P1 at hpk ⊢
      generalize 2 ^ k = P0 at hkM ⊢
      repeat' apply And.intro
      all_goals (apply hb; rw [abs_le]; constructor <;> omega)
    · simp only [dblOps, runOps, Op.sem]
      have e3 : ((2 ^ k : ℕ) : ℤ) * 2 = ((2 ^ (k + 1) : ℕ) : ℤ) := by rw [pow_succ]; push_cast; ring
      have v3 : ∀ y : St, y = vupd (vupd (vupd x 1 3 (x 1 3 * x 1 12)) 1 4
          (vupd x 1 3 (x 1 3 * x 1 12) 1 2 - vupd x 1 3 (x 1 3 * x 1 12) 1 3)) 1 4
          (vupd (vupd x 1 3 (x 1 3 * x 1 12)) 1 4 (vupd x 1 3 (x 1 3 * x 1 12) 1 2 -
            vupd x 1 3 (x 1 3 * x 1 12) 1 3) 1 4 +
          vupd (vupd x 1 3 (x 1 3 * x 1 12)) 1 4 (vupd x 1 3 (x 1 3 * x 1 12) 1 2 -
            vupd x 1 3 (x 1 3 * x 1 12) 1 3) 1 11) →
          y 1 3 = ((2 ^ (k + 1) : ℕ) : ℤ) ∧ y 1 4 = (M : ℤ) - ((2 ^ (k + 1) : ℕ) : ℤ) + 1 ∧
          (∀ t i, t ≠ 1 → y t i = x t i) ∧ (∀ r, r ≠ 3 → r ≠ 4 → y 1 r = x 1 r) := by
        rintro y rfl
        refine ⟨?_, ?_, fun t i ht => by simp [vupd_apply, ht], fun r h3 h4 => by
          simp [vupd_apply, h3, h4]⟩
        · simp only [vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, x3, r12, e3]
        · simp only [vupd_apply, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true, x3, r12, e3,
            r2, r11, and_false, false_and]
      obtain ⟨y3, y4, yfr, yreg⟩ := v3 _ rfl
      refine ⟨⟨k + 1, by omega, y3, y4, fun t i ht => by rw [yfr t i ht, xfr t i ht],
        fun r hr => ?_⟩, ?_⟩
      · have a3 : r ≠ 3 := fun h => hr (by subst h; decide)
        have a4 : r ≠ 4 := fun h => hr (by subst h; decide)
        rw [yreg r a3 a4, xreg r hr]
      · show L + 1 - Nat.log 2 (_ : ℤ).toNat < L + 1 - Nat.log 2 (x 1 3).toNat
        rw [y3, x3, Int.toNat_natCast, Int.toNat_natCast, Nat.log_pow (by norm_num : 1 < 2),
          Nat.log_pow (by norm_num : 1 < 2)]
        omega
  · rintro x ⟨k, hk, x3, x4, xfr, xreg⟩ hle
    have hkM : M < 2 ^ k := by rw [x4] at hle; omega
    have hkL : L + 1 ≤ k := by
      by_contra h
      have : 2 ^ k ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine ⟨by rw [x3, show k = L + 1 by omega], xfr, xreg⟩
  · simp only [h3, Int.toNat_one, Nat.log_one_right, Nat.sub_zero]
    push_cast; exact le_rfl

end GEN

end VM
end SubsetSumPartialMatch.SubsetSum

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

def tcSet : List Op := [.set 60 3, .add 61 87 44, .set 62 0, .set 63 0, .add 64 80 44,
  .set 65 1, .set 66 0, .set 68 0, .set 69 0]

def tcTest : List Op := [.sub 85 83 69, .add 85 85 11]

def tcBody : Stm :=
  .seq (.ops tcSet) (.seq dlS (.seq (.ops tcTest) (.ite 85 (.ops [.wr 84 82 80, .add 82 82 11])
    (.ops []))))

def tcS : Stm := Stm.forS 80 81 11 tcBody

def tcScr : List ℕ := [60, 61, 62, 63, 64, 65, 66, 68, 69, 70, 71, 72, 73, 74, 75, 80, 81, 82, 85]

def tcl (tl w k : ℕ) : List ℕ := (List.range k).filter (fun c => tnz tl c ≤ w)

theorem tcl_succ (tl w k : ℕ) :
    tcl tl w (k + 1) = tcl tl w k ++ (if tnz tl k ≤ w then [k] else []) := by
  unfold tcl; rw [List.range_succ, List.filter_append]
  congr 1; split_ifs with h <;> simp [h]

theorem tcl_length_le (tl w k : ℕ) : (tcl tl w k).length ≤ k :=
  (List.length_filter_le _ _).trans (by simp)

theorem tcl_mem_lt {tl w k c : ℕ} (h : c ∈ tcl tl w k) : c < k := by
  unfold tcl at h; simp only [List.mem_filter, List.mem_range] at h; exact h.1

theorem tnz_le (tl c : ℕ) : tnz tl c ≤ tl := by
  unfold tnz
  calc ∑ j ∈ Finset.range tl, nzd (dig 3 c j) ≤ ∑ _j ∈ Finset.range tl, 1 :=
        Finset.sum_le_sum fun j _ => by rw [nzd_eq (dig3_lt c j)]; split_ifs <;> omega
    _ = tl := by simp

section TC
variable {K Wb : ℕ} {low : ℕ → ℤ}

theorem tcSet_run (x : St) (h44 : x 1 44 = 0) :
    (runOps low tcSet x) 1 60 = 3 ∧ (runOps low tcSet x) 1 61 = x 1 87 ∧
    (runOps low tcSet x) 1 62 = 0 ∧ (runOps low tcSet x) 1 63 = 0 ∧
    (runOps low tcSet x) 1 64 = x 1 80 ∧ (runOps low tcSet x) 1 65 = 1 ∧
    (runOps low tcSet x) 1 66 = 0 ∧ (runOps low tcSet x) 1 68 = 0 ∧
    (runOps low tcSet x) 1 69 = 0 ∧
    (∀ r, r ∉ [60, 61, 62, 63, 64, 65, 66, 68, 69] → (runOps low tcSet x) 1 r = x 1 r) ∧
    (∀ t i, t ≠ 1 → (runOps low tcSet x) t i = x t i) := by
  simp only [tcSet, runOps, Op.sem]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr => ?_, fun t i ht => ?_⟩
  all_goals try (simp [vupd_apply, h44]; done)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    simp [vupd_apply, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1,
      hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2.2]
  · simp [vupd_apply, ht]

set_option maxHeartbeats 4000000 in
theorem Sem_tc (tl w TCR SF ZT V Zmax : ℕ) (σ : St)
    (hSF : 2 ≤ SF) (hSFK : SF < K) (hZTK : ZT < K) (hZT2 : 2 ≤ ZT) (hT : 2 ≤ TCR) (hTK : TCR < K)
    (hSZ : SF ≠ ZT) (hST : SF ≠ TCR) (hTZ : TCR ≠ ZT)
    (hZ : ∀ i, |σ ZT i| ≤ Zmax) (hT0 : ∀ i, σ TCR i = 0)
    (hVW : wordLen (V : ℤ) ≤ Wb)
    (hV : 3 ^ tl + tl + SF + ZT + TCR + Zmax + 4 + tl * Zmax + tl + w + 2 ≤ V)
    (h11 : σ 1 11 = 1) (h12 : σ 1 12 = 2) (h13 : σ 1 13 = 3) (h44 : σ 1 44 = 0)
    (h67 : σ 1 67 = SF) (h76 : σ 1 76 = ZT) (h82 : σ 1 82 = 0) (h83 : σ 1 83 = w)
    (h84 : σ 1 84 = TCR) (h87 : σ 1 87 = tl) (h80 : σ 1 80 = 0)
    (h81 : σ 1 81 = ((3 ^ tl : ℕ) : ℤ)) :
    Sem K Wb low tcS σ (fun y =>
      y 1 82 = (tcodes tl w).length ∧ (∀ i, y TCR i = (tcodes tl w).getD i 0) ∧
      (∀ t i, t ≠ 1 → t ≠ TCR → t ≠ SF → y t i = σ t i) ∧
      (∀ r, r ∉ tcScr → y 1 r = σ 1 r))
      ((3 ^ tl + 1) * ((9 * U K Wb + ((tl + 1) * (15 * U K Wb + 3 * U K Wb) +
        (2 * U K Wb + (U K Wb + 2 * U K Wb)))) + 3 * U K Wb)) := by
  have hU := U_nonneg (K := K) Wb
  have hb : ∀ v : ℤ, |v| ≤ V → wordLen v ≤ Wb := fun v hv => wlV hVW hv
  have hW2 : 2 ≤ Wb := two_le_Wb hVW (by clear h81; generalize 3 ^ tl = A at hV; omega)
  let J : ℕ → St → Prop := fun k x =>
    x 1 82 = (tcl tl w k).length ∧ (∀ i, x TCR i = (tcl tl w k).getD i 0) ∧
    (∀ t i, t ≠ 1 → t ≠ TCR → t ≠ SF → x t i = σ t i) ∧
    (∀ r, r ∉ tcScr → x 1 r = σ 1 r)
  have htc : tcodes tl w = tcl tl w (3 ^ tl) := rfl
  rw [htc]
  generalize hT3 : 3 ^ tl = T3 at hV h81 ⊢
  have hV' : ((T3 : ℕ) : ℤ) ≤ V := by exact_mod_cast (show T3 ≤ V by omega)
  refine Sem.cost_mono (Sem_for (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) tcBody T3 0 le_rfl J
    (9 * U K Wb + ((tl + 1) * (15 * U K Wb + 3 * U K Wb) + (2 * U K Wb + (U K Wb + 2 * U K Wb))))
    (by positivity) σ _ ?hJ ?h0 h81 h80 h11
    (wlV hVW (by rw [zero_add, abs_of_nonneg (by positivity)]; exact hV'))
    (wlV hVW (by rw [abs_of_nonneg (by positivity)]; exact hV')) (wlV hVW (by norm_num; omega))
    ?hbody ?hexit) (le_of_eq (by rw [← hT3]; push_cast; ring))
  case hJ =>
    rintro k x v w' ⟨j1, j2, j3, j4⟩
    refine ⟨by rw [vupd_reg_ne _ _ _ _ (by decide), vupd_reg_ne _ _ _ _ (by decide)]; exact j1,
      fun i => by rw [vupd_ne_t _ _ _ _ _ _ (by omega), vupd_ne_t _ _ _ _ _ _ (by omega)]; exact j2 i,
      fun t i ht h2 h3 => by rw [vupd_ne_t _ _ _ _ _ _ ht, vupd_ne_t _ _ _ _ _ _ ht]; exact j3 t i ht h2 h3,
      fun r hr => ?_⟩
    have a1 : r ≠ 81 := fun h => hr (by subst h; decide)
    have a2 : r ≠ 80 := fun h => hr (by subst h; decide)
    rw [vupd_reg_ne _ _ _ _ a1, vupd_reg_ne _ _ _ _ a2]; exact j4 r hr
  case h0 =>
    refine ⟨by rw [h82]; simp [tcl], fun i => by rw [hT0]; simp [tcl], fun _ _ _ _ _ => rfl,
      fun _ _ => rfl⟩
  case hexit =>
    rintro x ⟨j1, j2, j3, j4⟩ _ _ _
    exact ⟨j1, j2, j3, j4⟩
  case hbody =>
    rintro k x hk ⟨j1, j2, j3, j4⟩ hri hrc hone
    have rr : ∀ r, r ∉ tcScr → x 1 r = σ 1 r := j4
    have r11 : x 1 11 = 1 := by rw [rr 11 (by decide), h11]
    have r12 : x 1 12 = 2 := by rw [rr 12 (by decide), h12]
    have r13 : x 1 13 = 3 := by rw [rr 13 (by decide), h13]
    have r44 : x 1 44 = 0 := by rw [rr 44 (by decide), h44]
    have r67 : x 1 67 = SF := by rw [rr 67 (by decide), h67]
    have r76 : x 1 76 = ZT := by rw [rr 76 (by decide), h76]
    have r83 : x 1 83 = w := by rw [rr 83 (by decide), h83]
    have r84 : x 1 84 = TCR := by rw [rr 84 (by decide), h84]
    have r87 : x 1 87 = tl := by rw [rr 87 (by decide), h87]
    have r80 : x 1 80 = k := by rw [hri]; simp
    have hZx : ∀ i, x ZT i = σ ZT i := fun i => j3 ZT i (by omega) (Ne.symm hTZ) (Ne.symm hSZ)
    have hlen := tcl_length_le tl w k
    obtain ⟨s60, s61, s62, s63, s64, s65, s66, s68, s69, sreg, sfr⟩ := tcSet_run (low := low) x r44
    generalize hx1 : runOps low tcSet x = x1 at s60 s61 s62 s63 s64 s65 s66 s68 s69 sreg sfr
    refine Sem.seq' (R₁ := fun y => y = x1) ⟨by simp [Op.regs, tcSet], ?_, hx1, by norm_num [tcSet]⟩
      fun σ₁ hσ₁ => ?_
    · simp only [tcSet, okOps, Op.ok, Op.sem, vupd_apply]
      norm_num [r87, r80, r44]
      repeat' apply And.intro
      all_goals first
        | trivial
        | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> omega)
        | omega
    rw [hσ₁]
    have x1_11 : x1 1 11 = 1 := by rw [sreg 11 (by decide), r11]
    have x1_12 : x1 1 12 = 2 := by rw [sreg 12 (by decide), r12]
    have x1_13 : x1 1 13 = 3 := by rw [sreg 13 (by decide), r13]
    have x1_67 : x1 1 67 = SF := by rw [sreg 67 (by decide), r67]
    have x1_76 : x1 1 76 = ZT := by rw [sreg 76 (by decide), r76]
    have hZ1 : ∀ i, |x1 ZT i| ≤ Zmax := fun i => by rw [sfr ZT i (by omega), hZx]; exact hZ i
    have hdl := Sem_dl (K := K) (Wb := Wb) (low := low) 3 k tl 0 1 0 SF ZT V Zmax 0 0 x1
      (Or.inr rfl) le_rfl hSF hSFK hZTK hSZ (by omega) hZ1 hVW
      (by simp; push_cast; omega) s60 (by rw [s61, r87]) s62 x1_11 x1_12 x1_13
      (by rw [s63]; simp) (by rw [s64, r80]) (by rw [s65]; simp) (by rw [s66]; simp) x1_67 x1_76
      s68 s69
    refine Sem.seq' hdl fun σ₂ hσ₂ => ?_
    obtain ⟨-, d69, -, dfr, dreg⟩ := hσ₂
    have hnz : σ₂ 1 69 = (tnz tl k : ℤ) := by rw [d69, tnz]; push_cast; ring
    have y83 : σ₂ 1 83 = w := by rw [dreg 83 (by decide), sreg 83 (by decide), r83]
    have y84 : σ₂ 1 84 = TCR := by rw [dreg 84 (by decide), sreg 84 (by decide), r84]
    have y11 : σ₂ 1 11 = 1 := by rw [dreg 11 (by decide), x1_11]
    have y80 : σ₂ 1 80 = x 1 80 := by rw [dreg 80 (by decide), sreg 80 (by decide)]
    have y81 : σ₂ 1 81 = x 1 81 := by rw [dreg 81 (by decide), sreg 81 (by decide)]
    have y82 : σ₂ 1 82 = x 1 82 := by rw [dreg 82 (by decide), sreg 82 (by decide)]
    have yT : ∀ i, σ₂ TCR i = x TCR i := fun i => by
      rw [dfr TCR i (by omega), if_neg (fun h => hST h.1.symm), sfr TCR i (by omega)]
    have htz := tnz_le tl k
    have regs2 : ∀ r, r ∉ tcScr → σ₂ 1 r = σ 1 r := fun r hr => by
      have h1 : r ∉ dlScr := fun h => hr ((by decide : (dlScr : List ℕ) ⊆ tcScr) h)
      have h2 : r ∉ [60, 61, 62, 63, 64, 65, 66, 68, 69] := fun h => hr ((by decide : ([60, 61, 62, 63, 64, 65, 66, 68, 69] : List ℕ) ⊆ tcScr) h)
      rw [dreg r h1, sreg r h2, j4 r hr]
    have fr2 : ∀ t i, t ≠ 1 → t ≠ TCR → t ≠ SF → σ₂ t i = σ t i := fun t i ht h2 h3 => by
      rw [dfr t i ht, if_neg (fun h => h3 h.1), sfr t i ht, j3 t i ht h2 h3]

    refine Sem.seq' (R₁ := fun y => y = runOps low tcTest σ₂) ⟨by simp [Op.regs, tcTest], ?_, rfl,
      by norm_num [tcTest]⟩ fun σ₃ hσ₃ => ?_
    · simp only [tcTest, okOps, Op.ok, Op.sem, vupd_apply]
      simp only [y83, hnz, y11, Nat.reduceEqDiff, ↓reduceIte, true_and, and_true]
      repeat' apply And.intro
      all_goals (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> omega)
    have t85 : σ₃ 1 85 = (w : ℤ) - tnz tl k + 1 := by
      rw [hσ₃]; simp [tcTest, runOps, Op.sem, vupd_apply, y83, hnz, y11]
    have treg : ∀ r, r ≠ 85 → σ₃ 1 r = σ₂ 1 r := fun r hr => by
      rw [hσ₃]; simp [tcTest, runOps, Op.sem, vupd_apply, hr]
    have tfr : ∀ t i, t ≠ 1 → σ₃ t i = σ₂ t i := fun t i ht => by
      rw [hσ₃]; simp [tcTest, runOps, Op.sem, vupd_apply, ht]
    have regs3 : ∀ r, r ∉ tcScr → σ₃ 1 r = σ 1 r := fun r hr => by
      rw [treg r (fun h => hr (by subst h; decide)), regs2 r hr]
    have hc : (2 * U K Wb + (U K Wb + 2 * U K Wb) : ℝ) - 2 * U K Wb - U K Wb = 2 * U K Wb := by ring
    refine ⟨by norm_num, wlV hVW (by rw [t85, abs_le]; constructor <;> push_cast <;> omega),
      fun hpos => ?_, fun hneg => ?_⟩
    · have hin : tnz tl k ≤ w := by rw [t85] at hpos; omega
      have hT1 : (1 : ℕ) ≠ TCR := by omega
      have hT1' : TCR ≠ 1 := by omega
      have s82 : σ₃ 1 82 = (tcl tl w k).length := by rw [treg 82 (by decide), y82, j1]
      have s84 : σ₃ 1 84 = TCR := by rw [treg 84 (by decide), y84]
      have s80 : σ₃ 1 80 = k := by rw [treg 80 (by decide), y80, r80]
      have s11 : σ₃ 1 11 = 1 := by rw [treg 11 (by decide), y11]
      refine ⟨by simp [Op.regs], ?_, ⟨⟨?_, fun i => ?_, fun t i ht h2 h3 => ?_, fun r hr => ?_⟩,
        ?_, ?_, ?_⟩, by norm_num <;> linarith⟩
      · simp only [okOps, Op.ok, Op.sem, vupd_apply, s82, s84, s80, s11]
        simp only [Int.toNat_natCast, hT1, hT1', hT1', Nat.reduceEqDiff, ↓reduceIte, false_and, and_false,
          true_and, and_true, s82, s11]
        repeat' apply And.intro
        all_goals first
          | (apply wlV hVW; rw [abs_le]; constructor <;> push_cast <;> omega)
          | omega
      · simp only [runOps, Op.sem, vupd_apply, s82, s84, s80, s11, Int.toNat_natCast, hT1, hT1', hT1',
          Nat.reduceEqDiff, ↓reduceIte, false_and, and_false, true_and, and_true]
        rw [tcl_succ, if_pos hin, List.length_append]
        try simp
      · simp only [runOps, Op.sem, vupd_apply, s82, s84, s80, s11, Int.toNat_natCast, hT1, hT1',
          Nat.reduceEqDiff, ↓reduceIte, false_and, and_false, true_and, and_true]
        rw [tcl_succ, if_pos hin, tfr TCR i (by omega), yT, j2]
        by_cases hi : i = (tcl tl w k).length
        · subst hi; simp
        · simp only [hi, if_false]
          rcases lt_or_gt_of_ne hi with h | h
          · rw [List.getD_append _ _ _ _ h]
          · have g1 : (tcl tl w k ++ [k]).length ≤ i := by simp; omega
            have g2 : (tcl tl w k).length ≤ i := by omega
            rw [List.getD_eq_default _ _ g1, List.getD_eq_default _ _ g2]
      · simp only [runOps, Op.sem, vupd_apply, s84, Int.toNat_natCast, ht, false_and, if_false]
        rw [if_neg (fun h => h2 (by rw [h.1])), tfr t i ht, fr2 t i ht h2 h3]
      · have a1 : r ≠ 82 := fun h => hr (by subst h; decide)
        simp only [runOps, Op.sem, vupd_apply, s84, Int.toNat_natCast, hT1, hT1', a1, false_and, and_false,
          if_false, Nat.reduceEqDiff, ↓reduceIte]
        exact regs3 r hr
      · simp [runOps, Op.sem, vupd_apply, s84, hT1, hT1', treg 80 (by decide), y80]
      · simp [runOps, Op.sem, vupd_apply, s84, hT1, hT1', treg 81 (by decide), y81]
      · simp [runOps, Op.sem, vupd_apply, s84, hT1, hT1', s11]
    · have hnin : ¬ tnz tl k ≤ w := by rw [t85] at hneg; omega
      refine ⟨by simp, trivial, ⟨⟨?_, fun i => ?_, fun t i ht h2 h3 => ?_, regs3⟩, ?_, ?_, ?_⟩,
        by norm_num; linarith⟩
      · simp only [runOps]; rw [treg 82 (by decide), y82, j1, tcl_succ, if_neg hnin]; simp
      · simp only [runOps]; rw [tfr TCR i (by omega), yT, j2, tcl_succ, if_neg hnin]; simp
      · simp only [runOps]; rw [tfr t i ht, fr2 t i ht h2 h3]
      · simp only [runOps]; rw [treg 80 (by decide), y80]
      · simp only [runOps]; rw [treg 81 (by decide), y81]
      · simp only [runOps]; rw [treg 11 (by decide), y11]

end TC

end VM
end SubsetSumPartialMatch.SubsetSum


