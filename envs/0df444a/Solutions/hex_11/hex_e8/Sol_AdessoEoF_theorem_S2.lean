-- Prove2me | solution 1 for AdessoEoF.theorem_S2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:35:11.14325+00:00
-- url     : https://prove2.me/submissions/fb1c5a9e-bc02-42b3-847c-8cbbae50f4f8

import Mathlib
import Definitions.hex_e5.hex_85.Def_AdessoEoF_Scalars

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open AdessoEoF

namespace WS2

/-- Weight sum over `[a, b)`. -/
def SW (w : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ n ∈ Finset.Ico a b, w n

/-- Weighted sum over `[a, b)`. -/
def SR (w r : ℕ → ℝ) (a b : ℕ) : ℝ := ∑ n ∈ Finset.Ico a b, w n * r n

lemma SW_pos (w : ℕ → ℝ) (hw : ∀ n, 0 < w n) (a b : ℕ) (h : a < b) : 0 < SW w a b :=
  Finset.sum_pos (fun n _ => hw n) (Finset.nonempty_Ico.mpr h)

lemma SW_succ (w : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) : SW w a (b + 1) = SW w a b + w b :=
  Finset.sum_Ico_succ_top h _

lemma SR_succ (w r : ℕ → ℝ) (a b : ℕ) (h : a ≤ b) : SR w r a (b + 1) = SR w r a b + w b * r b :=
  Finset.sum_Ico_succ_top h _

lemma SW_cons (w : ℕ → ℝ) (a b k : ℕ) (h1 : a ≤ b) (h2 : b ≤ k) :
    SW w a k = SW w a b + SW w b k := (Finset.sum_Ico_consecutive _ h1 h2).symm

lemma SR_cons (w r : ℕ → ℝ) (a b k : ℕ) (h1 : a ≤ b) (h2 : b ≤ k) :
    SR w r a k = SR w r a b + SR w r b k := (Finset.sum_Ico_consecutive _ h1 h2).symm

lemma SR_const (w s : ℕ → ℝ) (L : ℝ) (a k : ℕ) (hs : ∀ n, a ≤ n → n < k → s n = L) :
    SR w s a k = L * SW w a k := by
  unfold SR SW
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_Ico] at hn
  rw [hs n hn.1 hn.2]; ring

lemma SR_congr (w s s' : ℕ → ℝ) (a k : ℕ) (hs : ∀ n, a ≤ n → n < k → s n = s' n) :
    SR w s a k = SR w s' a k := by
  unfold SR
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_Ico] at hn
  rw [hs n hn.1 hn.2]

/-- The Dirichlet-type term of the fitted levels. -/
noncomputable def dterm (w s : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * w (n + 1) * (Real.sqrt (s n) - Real.sqrt (s (n + 1))) ^ 2

/-- The positive-part Dirichlet-type term of the data. -/
noncomputable def dterm' (w r : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * w (n + 1) * (max (Real.sqrt (r n) - Real.sqrt (r (n + 1))) 0) ^ 2

lemma dterm'_nonneg (w r : ℕ → ℝ) (hw : ∀ n, 0 < w n) (n : ℕ) : 0 ≤ dterm' w r n := by
  unfold dterm'
  have := hw (n + 1)
  positivity

/-- Weighted antitonic fit by maximal-average blocks. -/
theorem fit (M : ℕ) (w r : ℕ → ℝ) (hw : ∀ n, 0 < w n) (hr : ∀ n, 0 ≤ r n)
    (hrz : ∀ n, M < n → r n = 0) :
    ∀ d a, M - a = d → a ≤ M → ∃ s : ℕ → ℝ,
      (∀ n, 0 ≤ s n) ∧ (∀ n, M < n → s n = 0) ∧ (∀ n, a ≤ n → s (n + 1) ≤ s n) ∧
      (∀ K, a ≤ K → K ≤ M → SR w r a (K + 1) ≤ SR w s a (K + 1)) ∧
      SR w s a (M + 1) = SR w r a (M + 1) ∧
      ∑ n ∈ Finset.Ico a (M + 1), dterm w s n ≤ ∑ n ∈ Finset.Ico a (M + 1), dterm' w r n ∧
      (∀ b, a ≤ b → b ≤ M → SR w r a (b + 1) ≤ s a * SW w a (b + 1)) ∧
      (∃ b, a ≤ b ∧ b ≤ M ∧ SR w r a (b + 1) = s a * SW w a (b + 1)) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a hd haM
  obtain ⟨b, hbmem, hbmax⟩ := Finset.exists_max_image (Finset.Icc a M)
    (fun b => SR w r a (b + 1) / SW w a (b + 1)) ⟨a, Finset.mem_Icc.mpr ⟨le_refl a, haM⟩⟩
  obtain ⟨hab, hbM⟩ := Finset.mem_Icc.mp hbmem
  set L := SR w r a (b + 1) / SW w a (b + 1) with hLdef
  have hSWpos : ∀ b', a ≤ b' → 0 < SW w a (b' + 1) := fun b' h => SW_pos w hw a (b' + 1) (by omega)
  have hL : SR w r a (b + 1) = L * SW w a (b + 1) := by
    rw [hLdef]; field_simp [(hSWpos b hab).ne']
  have hmax : ∀ b', a ≤ b' → b' ≤ M → SR w r a (b' + 1) ≤ L * SW w a (b' + 1) := by
    intro b' h1 h2
    have := hbmax b' (Finset.mem_Icc.mpr ⟨h1, h2⟩)
    rwa [div_le_iff₀ (hSWpos b' h1)] at this
  have hL0 : 0 ≤ L :=
    div_nonneg (Finset.sum_nonneg fun n _ => mul_nonneg (hw n).le (hr n)) (hSWpos b hab).le
  -- the last element of the block is at least the level
  have hrb : L ≤ r b := by
    rcases Nat.eq_or_lt_of_le hab with h | h
    · subst h
      have e1 : SR w r a (a + 1) = w a * r a := by simp [SR]
      have e2 : SW w a (a + 1) = w a := by simp [SW]
      rw [e1, e2] at hL
      have := hw a
      nlinarith
    · have h1 := hmax (b - 1) (by omega) (by omega)
      have e1 : b - 1 + 1 = b := by omega
      rw [e1] at h1
      rw [SR_succ w r a b (by omega), SW_succ w a b (by omega)] at hL
      have := hw b
      nlinarith
  rcases Nat.eq_or_lt_of_le hbM with hbM' | hbM'
  · -- the block reaches the end
    subst hbM'
    refine ⟨fun n => if n ≤ b then L else 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; dsimp only; split_ifs <;> linarith
    · intro n hn; simp [show ¬ n ≤ b by omega]
    · intro n hn
      dsimp only
      by_cases h1 : n + 1 ≤ b
      · simp [h1, show n ≤ b by omega]
      · by_cases h2 : n ≤ b
        · simp [h1, h2, hL0]
        · simp [h1, h2]
    · intro K hK1 hK2
      rw [SR_const w (fun n => if n ≤ b then L else 0) L a (K + 1)
        (fun n h1 h2 => by simp [show n ≤ b by omega])]
      exact hmax K hK1 hK2
    · rw [SR_const w (fun n => if n ≤ b then L else 0) L a (b + 1)
        (fun n h1 h2 => by simp [show n ≤ b by omega]), hL]
    · -- Dirichlet
      rw [Finset.sum_Ico_succ_top hab, Finset.sum_Ico_succ_top hab]
      have hz : ∑ n ∈ Finset.Ico a b, dterm w (fun n => if n ≤ b then L else 0) n = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [Finset.mem_Ico] at hn
        simp [dterm, show n ≤ b by omega, show n + 1 ≤ b by omega]
      rw [hz, zero_add]
      have hlast : dterm w (fun n => if n ≤ b then L else 0) b ≤ dterm' w r b := by
        unfold dterm dterm'
        simp only [le_refl, if_true, show ¬ (b + 1 ≤ b) by omega, if_false, Real.sqrt_zero,
          sub_zero]
        rw [hrz (b + 1) (by omega), Real.sqrt_zero, sub_zero]
        have hs : 0 ≤ Real.sqrt (r b) := Real.sqrt_nonneg _
        rw [max_eq_left hs, Real.sq_sqrt hL0, Real.sq_sqrt (hr b)]
        have := hw (b + 1)
        have : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
        gcongr
      have hrest : 0 ≤ ∑ n ∈ Finset.Ico a b, dterm' w r n :=
        Finset.sum_nonneg fun n _ => dterm'_nonneg w r hw n
      linarith
    · intro b' h1 h2
      simp only [show a ≤ b by omega, if_true]
      exact hmax b' h1 h2
    · exact ⟨b, hab, le_refl b, by simp only [show a ≤ b by omega, if_true]; exact hL⟩
  · -- the block ends before `M`: recurse on the tail
    obtain ⟨s', hs'0, hs'z, hs'mono, hs'maj, hs'eq, hs'dir, hs'up, hs'att⟩ :=
      ih (M - (b + 1)) (by omega) (b + 1) rfl (by omega)
    -- the junction
    obtain ⟨b'', hb''1, hb''2, hb''eq⟩ := hs'att
    have hjun : s' (b + 1) ≤ L := by
      have h1 := hmax b'' (by omega) hb''2
      rw [SR_cons w r a (b + 1) (b'' + 1) (by omega) (by omega),
        SW_cons w a (b + 1) (b'' + 1) (by omega) (by omega), hL, hb''eq] at h1
      have hpos : 0 < SW w (b + 1) (b'' + 1) := SW_pos w hw _ _ (by omega)
      nlinarith
    have hrb1 : r (b + 1) ≤ s' (b + 1) := by
      have h1 := hs'up (b + 1) (le_refl _) (by omega)
      have e1 : SR w r (b + 1) (b + 1 + 1) = w (b + 1) * r (b + 1) := by simp [SR]
      have e2 : SW w (b + 1) (b + 1 + 1) = w (b + 1) := by simp [SW]
      rw [e1, e2] at h1
      have := hw (b + 1)
      nlinarith
    refine ⟨fun n => if n ≤ b then L else s' n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro n; dsimp only; split_ifs
      · exact hL0
      · exact hs'0 n
    · intro n hn; simp [show ¬ n ≤ b by omega, hs'z n hn]
    · intro n hn
      dsimp only
      by_cases h1 : n + 1 ≤ b
      · simp [h1, show n ≤ b by omega]
      · by_cases h2 : n ≤ b
        · have : n = b := by omega
          subst this
          simp [h1, hjun]
        · simp only [h1, h2, if_false]
          exact hs'mono n (by omega)
    · intro K hK1 hK2
      by_cases hKb : K ≤ b
      · rw [SR_const w (fun n => if n ≤ b then L else s' n) L a (K + 1)
          (fun n h1 h2 => by simp [show n ≤ b by omega])]
        exact hmax K hK1 hK2
      · rw [SR_cons w (fun n => if n ≤ b then L else s' n) a (b + 1) (K + 1) (by omega) (by omega),
          SR_cons w r a (b + 1) (K + 1) (by omega) (by omega),
          SR_const w (fun n => if n ≤ b then L else s' n) L a (b + 1)
            (fun n h1 h2 => by simp [show n ≤ b by omega]),
          SR_congr w (fun n => if n ≤ b then L else s' n) s' (b + 1) (K + 1)
            (fun n h1 h2 => by simp [show ¬ n ≤ b by omega]), hL]
        linarith [hs'maj K (by omega) hK2]
    · rw [SR_cons w (fun n => if n ≤ b then L else s' n) a (b + 1) (M + 1) (by omega) (by omega),
        SR_cons w r a (b + 1) (M + 1) (by omega) (by omega),
        SR_const w (fun n => if n ≤ b then L else s' n) L a (b + 1)
          (fun n h1 h2 => by simp [show n ≤ b by omega]),
        SR_congr w (fun n => if n ≤ b then L else s' n) s' (b + 1) (M + 1)
          (fun n h1 h2 => by simp [show ¬ n ≤ b by omega]), hL, hs'eq]
    · -- Dirichlet
      have hsplit : ∀ f : ℕ → ℝ, ∑ n ∈ Finset.Ico a (M + 1), f n =
          ∑ n ∈ Finset.Ico a b, f n + f b + ∑ n ∈ Finset.Ico (b + 1) (M + 1), f n := by
        intro f
        rw [← Finset.sum_Ico_consecutive f (show a ≤ b + 1 by omega) (show b + 1 ≤ M + 1 by omega),
          Finset.sum_Ico_succ_top hab]
      rw [hsplit, hsplit]
      have hz : ∑ n ∈ Finset.Ico a b, dterm w (fun n => if n ≤ b then L else s' n) n = 0 := by
        apply Finset.sum_eq_zero
        intro n hn
        rw [Finset.mem_Ico] at hn
        simp [dterm, show n ≤ b by omega, show n + 1 ≤ b by omega]
      have htail : ∑ n ∈ Finset.Ico (b + 1) (M + 1), dterm w (fun n => if n ≤ b then L else s' n) n =
          ∑ n ∈ Finset.Ico (b + 1) (M + 1), dterm w s' n := by
        apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_Ico] at hn
        simp [dterm, show ¬ n ≤ b by omega, show ¬ n + 1 ≤ b by omega]
      have hjterm : dterm w (fun n => if n ≤ b then L else s' n) b ≤ dterm' w r b := by
        unfold dterm dterm'
        simp only [le_refl, if_true, show ¬ (b + 1 ≤ b) by omega, if_false]
        have h1 : Real.sqrt (s' (b + 1)) ≤ Real.sqrt L := Real.sqrt_le_sqrt hjun
        have h2 : Real.sqrt L ≤ Real.sqrt (r b) := Real.sqrt_le_sqrt hrb
        have h3 : Real.sqrt (r (b + 1)) ≤ Real.sqrt (s' (b + 1)) := Real.sqrt_le_sqrt hrb1
        have h4 : 0 ≤ Real.sqrt L - Real.sqrt (s' (b + 1)) := by linarith
        have h5 : Real.sqrt L - Real.sqrt (s' (b + 1)) ≤
            max (Real.sqrt (r b) - Real.sqrt (r (b + 1))) 0 :=
          le_max_of_le_left (by linarith)
        have := hw (b + 1)
        have : (0 : ℝ) ≤ (b : ℝ) + 1 := by positivity
        gcongr
      have hrest : 0 ≤ ∑ n ∈ Finset.Ico a b, dterm' w r n :=
        Finset.sum_nonneg fun n _ => dterm'_nonneg w r hw n
      rw [hz, htail]
      linarith
    · intro b' h1 h2
      simp only [show a ≤ b by omega, if_true]
      exact hmax b' h1 h2
    · exact ⟨b, hab, by omega, by simp only [show a ≤ b by omega, if_true]; exact hL⟩

lemma supergrad (x y : ℝ) (hx : 0 ≤ x) (hy : 0 < y) :
    Real.negMulLog x ≤ Real.negMulLog y + (-Real.log y - 1) * (x - y) := by
  unfold Real.negMulLog
  rcases eq_or_lt_of_le hx with h0 | hpos
  · subst h0
    simp
    nlinarith
  · have hl := Real.log_le_sub_one_of_pos (div_pos hy hpos)
    rw [Real.log_div hy.ne' hpos.ne'] at hl
    have h2 : x * (Real.log y - Real.log x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hl hx
    have h3 : x * (y / x - 1) = y - x := by field_simp
    rw [h3] at h2
    nlinarith

lemma abel_sum (g x y : ℕ → ℝ) (K : ℕ) :
    ∑ n ∈ Finset.range (K + 1), g n * (x n - y n) =
      ∑ n ∈ Finset.range K, (g n - g (n + 1)) *
          (∑ i ∈ Finset.range (n + 1), x i - ∑ i ∈ Finset.range (n + 1), y i) +
        g K * (∑ i ∈ Finset.range (K + 1), x i - ∑ i ∈ Finset.range (K + 1), y i) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ (fun n => (g n - g (n + 1)) * _)]
    rw [Finset.sum_range_succ x (K + 1), Finset.sum_range_succ y (K + 1)]
    ring

theorem karamata (M : ℕ) (x y : ℕ → ℝ) (hx0 : ∀ n, 0 ≤ x n) (hy0 : ∀ n, 0 ≤ y n)
    (hym : ∀ n, n < M → y (n + 1) ≤ y n)
    (hmaj : ∀ K, K ≤ M → ∑ n ∈ Finset.range (K + 1), y n ≤ ∑ n ∈ Finset.range (K + 1), x n)
    (heq : ∑ n ∈ Finset.range (M + 1), x n = ∑ n ∈ Finset.range (M + 1), y n) :
    ∑ n ∈ Finset.range (M + 1), Real.negMulLog (x n) ≤
      ∑ n ∈ Finset.range (M + 1), Real.negMulLog (y n) := by
  -- zero tails
  have htail : ∀ n, n ≤ M → y n = 0 → ∀ k, n ≤ k → k ≤ M → y k = 0 := by
    intro n hn hyn k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base => exact hyn
    | succ k hk ih =>
      have := hym k (by omega)
      have := hy0 (k + 1)
      have := ih (by omega)
      linarith
  have hzero : ∀ n, n ≤ M → y n = 0 → x n = 0 := by
    intro n hn hyn
    have hysplit := Finset.sum_range_add_sum_Ico y (show n ≤ M + 1 by omega)
    have hxsplit := Finset.sum_range_add_sum_Ico x (show n ≤ M + 1 by omega)
    have hyt : ∑ k ∈ Finset.Ico n (M + 1), y k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      rw [Finset.mem_Ico] at hk
      exact htail n hn hyn k hk.1 (by omega)
    have hxt : x n ≤ ∑ k ∈ Finset.Ico n (M + 1), x k :=
      Finset.single_le_sum (fun k _ => hx0 k) (Finset.mem_Ico.mpr ⟨le_refl n, by omega⟩)
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at hysplit hxsplit
      have := hx0 0
      linarith
    · have hm := hmaj (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega] at hm
      have := hx0 n
      linarith
  -- supergradients
  set C := ∑ k ∈ Finset.range (M + 1), |-Real.log (y k) - 1| with hC
  set g : ℕ → ℝ := fun n => if 0 < y n then -Real.log (y n) - 1 else C with hg
  have hgC : ∀ n, n ≤ M → 0 < y n → -Real.log (y n) - 1 ≤ C := by
    intro n hn hpos
    calc -Real.log (y n) - 1 ≤ |-Real.log (y n) - 1| := le_abs_self _
      _ ≤ C := Finset.single_le_sum (f := fun k => |-Real.log (y k) - 1|)
          (fun k _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  have hgmono : ∀ n, n < M → g n ≤ g (n + 1) := by
    intro n hn
    simp only [hg]
    by_cases h1 : 0 < y (n + 1)
    · have h0 : 0 < y n := lt_of_lt_of_le h1 (hym n hn)
      simp only [h1, h0, if_true]
      have := Real.log_le_log h1 (hym n hn)
      linarith
    · simp only [h1, if_false]
      by_cases h0 : 0 < y n
      · simp only [h0, if_true]; exact hgC n (by omega) h0
      · simp [h0]
  have htan : ∀ n, n ≤ M → Real.negMulLog (x n) ≤ Real.negMulLog (y n) + g n * (x n - y n) := by
    intro n hn
    by_cases h0 : 0 < y n
    · simp only [hg, h0, if_true]
      exact supergrad (x n) (y n) (hx0 n) h0
    · have hy : y n = 0 := le_antisymm (not_lt.mp h0) (hy0 n)
      rw [hzero n hn hy, hy]
      simp
  have habel := abel_sum g x y M
  have hneg : ∑ n ∈ Finset.range (M + 1), g n * (x n - y n) ≤ 0 := by
    rw [habel, heq, sub_self, mul_zero, add_zero]
    apply Finset.sum_nonpos
    intro n hn
    rw [Finset.mem_range] at hn
    have h1 := hgmono n hn
    have h2 := hmaj n (by omega)
    nlinarith
  calc ∑ n ∈ Finset.range (M + 1), Real.negMulLog (x n)
      ≤ ∑ n ∈ Finset.range (M + 1), (Real.negMulLog (y n) + g n * (x n - y n)) :=
        Finset.sum_le_sum fun n hn => htan n (by rw [Finset.mem_range] at hn; omega)
    _ = ∑ n ∈ Finset.range (M + 1), Real.negMulLog (y n) +
          ∑ n ∈ Finset.range (M + 1), g n * (x n - y n) := Finset.sum_add_distrib
    _ ≤ ∑ n ∈ Finset.range (M + 1), Real.negMulLog (y n) := by linarith

end WS2

open WS2 in
theorem solution (M : ℕ) (c : ℕ → ℝ) (hc0 : ∀ n, 0 ≤ c n)
    (hmono : ∀ n, n < M → c (n + 1) ≤ c n) (hzero : ∀ n, M < n → c n = 0)
    (hnorm : ∑ n ∈ Finset.range (M + 1), c n ^ 2 = 1) :
    (∀ t : ℝ, 0 < t → t < 1 →
      ∃ ct : ℕ → ℝ, (∀ n, 0 ≤ ct n) ∧ (∀ n, M < n → ct n = 0) ∧
        ∑ n ∈ Finset.range (M + 1), ct n ^ 2 = 1 ∧
        (∀ n, ct (n + 1) ≤ t * ct n) ∧
        ∑ n ∈ Finset.range (M + 1), Real.negMulLog (ct n ^ 2) ≤
          ∑ n ∈ Finset.range (M + 1), Real.negMulLog (c n ^ 2) ∧
        ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (t * ct n - ct (n + 1)) ^ 2 ≤
          ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2) ∧
    ((∀ n, c (n + 1) ≤ 1 * c n) ∧
      ∑ n ∈ Finset.range (M + 1), Real.negMulLog (c n ^ 2) ≤
        ∑ n ∈ Finset.range (M + 1), Real.negMulLog (c n ^ 2) ∧
      ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (1 * c n - c (n + 1)) ^ 2 ≤
        ∑ n ∈ Finset.range (M + 1), ((n : ℝ) + 1) * (max (1 * c n - c (n + 1)) 0) ^ 2) := by
  have hcm : ∀ n, c (n + 1) ≤ c n := by
    intro n
    by_cases h : n < M
    · exact hmono n h
    · rw [hzero (n + 1) (by omega)]; exact hc0 n
  refine ⟨?_, ⟨fun n => by simpa using hcm n, le_refl _, ?_⟩⟩
  swap
  · apply Finset.sum_le_sum
    intro n _
    have : 0 ≤ 1 * c n - c (n + 1) := by linarith [hcm n]
    rw [max_eq_left this]
  intro t ht0 ht1
  set w : ℕ → ℝ := fun n => t ^ (2 * n) with hw
  have hwpos : ∀ n, 0 < w n := fun n => by simp only [hw]; positivity
  set r : ℕ → ℝ := fun n => c n ^ 2 / w n with hr
  have hr0 : ∀ n, 0 ≤ r n := fun n => div_nonneg (sq_nonneg _) (hwpos n).le
  have hrz : ∀ n, M < n → r n = 0 := fun n hn => by simp only [hr, hzero n hn]; simp
  have hwr : ∀ n, w n * r n = c n ^ 2 := fun n => by
    simp only [hr]; field_simp [(hwpos n).ne']
  have hcr : ∀ n, c n = t ^ n * Real.sqrt (r n) := by
    intro n
    simp only [hr, hw]
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (hc0 n), show 2 * n = n * 2 by ring, pow_mul,
      Real.sqrt_sq (by positivity)]
    field_simp
  obtain ⟨s, hs0, hsz, hsmono, hsmaj, hseq, hsdir, -, -⟩ :=
    fit M w r hwpos hr0 hrz (M - 0) 0 rfl (Nat.zero_le M)
  have hrange : ∀ K, Finset.range K = Finset.Ico 0 K := fun K => Finset.range_eq_Ico K
  have hSR0 : ∀ (f : ℕ → ℝ) K, SR w f 0 K = ∑ n ∈ Finset.range K, w n * f n := by
    intro f K; unfold SR; rw [hrange]
  have hct2 : ∀ n, (t ^ n * Real.sqrt (s n)) ^ 2 = w n * s n := by
    intro n
    rw [mul_pow, Real.sq_sqrt (hs0 n)]
    simp only [hw]; ring
  refine ⟨fun n => t ^ n * Real.sqrt (s n), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; positivity
  · intro n hn; simp [hsz n hn]
  · simp only [hct2]
    have := hseq
    rw [hSR0, hSR0] at this
    rw [this]
    simp only [hwr]
    exact hnorm
  · intro n
    have h1 : Real.sqrt (s (n + 1)) ≤ Real.sqrt (s n) := Real.sqrt_le_sqrt (hsmono n (Nat.zero_le n))
    show t ^ (n + 1) * Real.sqrt (s (n + 1)) ≤ t * (t ^ n * Real.sqrt (s n))
    rw [pow_succ]
    have : 0 ≤ t ^ n := by positivity
    calc t ^ n * t * Real.sqrt (s (n + 1)) ≤ t ^ n * t * Real.sqrt (s n) := by gcongr
      _ = t * (t ^ n * Real.sqrt (s n)) := by ring
  · simp only [hct2]
    apply karamata M (fun n => w n * s n) (fun n => c n ^ 2)
    · intro n; exact mul_nonneg (hwpos n).le (hs0 n)
    · intro n; exact sq_nonneg _
    · intro n hn
      have := hmono n hn
      have := hc0 (n + 1)
      nlinarith
    · intro K hK
      have h := hsmaj K (Nat.zero_le K) hK
      rw [hSR0, hSR0] at h
      simp only [hwr] at h
      exact h
    · have := hseq
      rw [hSR0, hSR0] at this
      rw [this]
      simp only [hwr]
  · have hL : ∀ n : ℕ, ((n : ℝ) + 1) * (t * (t ^ n * Real.sqrt (s n)) -
        t ^ (n + 1) * Real.sqrt (s (n + 1))) ^ 2 = dterm w s n := by
      intro n
      unfold dterm
      simp only [hw]
      have : t * (t ^ n * Real.sqrt (s n)) - t ^ (n + 1) * Real.sqrt (s (n + 1)) =
          t ^ (n + 1) * (Real.sqrt (s n) - Real.sqrt (s (n + 1))) := by ring
      rw [this, mul_pow, show 2 * (n + 1) = (n + 1) * 2 by ring, pow_mul]
      ring
    have hR : ∀ n : ℕ, ((n : ℝ) + 1) * (max (t * c n - c (n + 1)) 0) ^ 2 = dterm' w r n := by
      intro n
      unfold dterm'
      simp only [hw]
      rw [hcr n, hcr (n + 1)]
      have : t * (t ^ n * Real.sqrt (r n)) - t ^ (n + 1) * Real.sqrt (r (n + 1)) =
          t ^ (n + 1) * (Real.sqrt (r n) - Real.sqrt (r (n + 1))) := by ring
      rw [this]
      have htp : 0 < t ^ (n + 1) := by positivity
      rw [show (0 : ℝ) = t ^ (n + 1) * 0 by ring, ← mul_max_of_nonneg _ _ htp.le, mul_pow,
        show 2 * (n + 1) = (n + 1) * 2 by ring, pow_mul]
      ring
    simp only [hL, hR]
    rw [hrange]
    exact hsdir
