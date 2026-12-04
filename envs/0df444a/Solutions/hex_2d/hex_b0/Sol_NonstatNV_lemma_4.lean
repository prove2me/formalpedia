-- Prove2me | solution 1 for NonstatNV.lemma_4
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T09:35:54.557913+00:00
-- url     : https://prove2.me/submissions/269dfa80-21e9-4351-beba-4c1d2733d01e

import Definitions.hex_fe.hex_a9.Def_NonstatNV_demandVariation
import Definitions.hex_4d.hex_69.Def_NonstatNV_windowSize

namespace NNVAux
open NonstatNV

/-- Sum of the squared increments of `μ` along consecutive entries of a list. -/
def g (μ : ℕ → ℝ) (l : List ℕ) : ℝ := ((l.zip l.tail).map fun p => (μ p.2 - μ p.1) ^ 2).sum

/-- The arithmetic progression `a, a + j, …` with `m` terms. -/
def prog (j : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | a, m + 1 => a :: prog j (a + j) m

lemma g_step (μ : ℕ → ℝ) (j a m : ℕ) :
    g μ (prog j a (m + 1 + 1)) = (μ (a + j) - μ a) ^ 2 + g μ (prog j (a + j) (m + 1)) := by
  first
    | rfl
    | simp [g, prog]

lemma g_prog (μ : ℕ → ℝ) (j : ℕ) : ∀ m a : ℕ,
    g μ (prog j a (m + 1)) = ∑ i ∈ Finset.range m, (μ (a + j * (i + 1)) - μ (a + j * i)) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro a
    simp [g, prog]
  | succ m ih =>
    intro a
    rw [g_step, ih (a + j), Finset.sum_range_succ', add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      have e1 : a + j + j * (i + 1) = a + j * (i + 1 + 1) := by ring
      have e2 : a + j + j * i = a + j * (i + 1) := by ring
      rw [e1, e2]
    · simp

lemma mem_prog (j : ℕ) : ∀ m a x : ℕ, x ∈ prog j a m → a ≤ x ∧ x + j ≤ a + j * m := by
  intro m
  induction m with
  | zero =>
    intro a x hx
    simp [prog] at hx
  | succ m ih =>
    intro a x hx
    have hx' : x = a ∨ x ∈ prog j (a + j) m := List.mem_cons.mp hx
    rw [Nat.mul_succ]
    rcases hx' with h | h
    · subst h
      exact ⟨le_refl _, by omega⟩
    · have := ih (a + j) x h
      omega

lemma pairwise_prog (j : ℕ) (hj : 0 < j) : ∀ m a : ℕ, (prog j a m).Pairwise (· < ·) := by
  intro m
  induction m with
  | zero =>
    intro a
    exact List.Pairwise.nil
  | succ m ih =>
    intro a
    refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih (a + j)⟩
    have := (mem_prog j m (a + j) x hx).1
    omega

lemma dv_nonneg (μ : ℕ → ℝ) (T : ℕ) : 0 ≤ demandVariation μ T := by
  have e : ((((∅ : Finset ℕ).sort).zip ((∅ : Finset ℕ).sort).tail).map
      fun p => (μ p.2 - μ p.1) ^ 2).sum = 0 := by simp
  unfold demandVariation
  exact le_of_eq_of_le e.symm
    (Finset.le_sup' (fun S : Finset ℕ =>
      (((S.sort).zip (S.sort).tail).map fun p => (μ p.2 - μ p.1) ^ 2).sum)
      (Finset.empty_mem_powerset (Finset.Icc 1 T)))

/-- Along one arithmetic progression inside `[1, T]`, the squared increments sum to at most the
demand variation. -/
lemma classBound (μ : ℕ → ℝ) (T j : ℕ) (hj : 0 < j) (r : ℕ) (hr : 1 ≤ r) (c : ℕ)
    (hc : r + j * c ≤ T) :
    ∑ i ∈ Finset.range c, (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 ≤ demandVariation μ T := by
  rw [← g_prog]
  have hsort : ((prog j r (c + 1)).toFinset).sort = prog j r (c + 1) :=
    ((prog j r (c + 1)).toFinset).sortedLT_sort.eq_of_mem_iff
      (List.sortedLT_iff_pairwise.mpr (pairwise_prog j hj (c + 1) r)) (by simp)
  have hmem : (prog j r (c + 1)).toFinset ∈ (Finset.Icc 1 T).powerset := by
    refine Finset.mem_powerset.mpr (fun x hx => ?_)
    have h := mem_prog j (c + 1) r x (List.mem_toFinset.mp hx)
    rw [Nat.mul_succ] at h
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h := Finset.le_sup' (fun S : Finset ℕ =>
      (((S.sort).zip (S.sort).tail).map fun p => (μ p.2 - μ p.1) ^ 2).sum) hmem
  have e : ((((prog j r (c + 1)).toFinset.sort).zip ((prog j r (c + 1)).toFinset.sort).tail).map
      fun p => (μ p.2 - μ p.1) ^ 2).sum = g μ (prog j r (c + 1)) := by
    rw [hsort]
    rfl
  unfold demandVariation
  exact le_of_eq_of_le e.symm h

/-- All increments at lag `j`: split by residue class. -/
lemma shiftSum (μ : ℕ → ℝ) (T j : ℕ) (hj : 0 < j) :
    ∑ t ∈ Finset.Icc (j + 1) T, (μ t - μ (t - j)) ^ 2 ≤ (j : ℝ) * demandVariation μ T := by
  have hD0 := dv_nonneg μ T
  have hmaps : ∀ t ∈ Finset.Icc (j + 1) T, (t - 1) % j + 1 ∈ Finset.Icc 1 j := by
    intro t _
    have := Nat.mod_lt (t - 1) hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hcls : ∀ r ∈ Finset.Icc 1 j,
      ∑ t ∈ (Finset.Icc (j + 1) T).filter (fun t => (t - 1) % j + 1 = r), (μ t - μ (t - j)) ^ 2 ≤
        demandVariation μ T := by
    intro r hr
    obtain ⟨hr1, hrj⟩ := Finset.mem_Icc.mp hr
    have hsub : (Finset.Icc (j + 1) T).filter (fun t => (t - 1) % j + 1 = r) ⊆
        (Finset.range ((T - r) / j)).image (fun i => r + j * (i + 1)) := by
      intro t ht
      obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
      obtain ⟨hta, htb⟩ := Finset.mem_Icc.mp ht1
      have hdm := Nat.div_add_mod (t - 1) j
      have hq : 0 < (t - 1) / j := Nat.div_pos (by omega) hj
      have ht : t = r + j * ((t - 1) / j) := by omega
      refine Finset.mem_image.mpr ⟨(t - 1) / j - 1, Finset.mem_range.mpr ?_, ?_⟩
      · have h1 : (t - 1) / j ≤ (T - r) / j := by
          rw [Nat.le_div_iff_mul_le hj, mul_comm]
          omega
        omega
      · rw [Nat.sub_add_cancel hq]
        exact ht.symm
    have hinj : ∀ x ∈ Finset.range ((T - r) / j), ∀ y ∈ Finset.range ((T - r) / j),
        r + j * (x + 1) = r + j * (y + 1) → x = y := by
      intro x _ y _ h
      have h2 : j * (x + 1) = j * (y + 1) := by omega
      have h3 := Nat.eq_of_mul_eq_mul_left hj h2
      omega
    calc ∑ t ∈ (Finset.Icc (j + 1) T).filter (fun t => (t - 1) % j + 1 = r),
          (μ t - μ (t - j)) ^ 2
        ≤ ∑ t ∈ (Finset.range ((T - r) / j)).image (fun i => r + j * (i + 1)),
          (μ t - μ (t - j)) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ i ∈ Finset.range ((T - r) / j),
          (μ (r + j * (i + 1)) - μ (r + j * (i + 1) - j)) ^ 2 := Finset.sum_image hinj
      _ = ∑ i ∈ Finset.range ((T - r) / j), (μ (r + j * (i + 1)) - μ (r + j * i)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          have e : r + j * (i + 1) - j = r + j * i := by
            rw [Nat.mul_succ]
            omega
          rw [e]
      _ ≤ demandVariation μ T := by
          by_cases hrT : r ≤ T
          · have h1 : j * ((T - r) / j) ≤ T - r := Nat.mul_div_le _ _
            exact classBound μ T j hj r hr1 _ (by omega)
          · have h0 : (T - r) / j = 0 := by
              have : T - r = 0 := by omega
              rw [this, Nat.zero_div]
            rw [h0, Finset.sum_range_zero]
            exact hD0
  calc ∑ r ∈ Finset.Icc 1 j,
        ∑ t ∈ (Finset.Icc (j + 1) T).filter (fun t => (t - 1) % j + 1 = r), (μ t - μ (t - j)) ^ 2
      ≤ ∑ _r ∈ Finset.Icc 1 j, demandVariation μ T := Finset.sum_le_sum hcls
    _ = (j : ℝ) * demandVariation μ T := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]

lemma main (κ : ℝ) (hκ : 0 < κ) (T : ℕ) (hT : 1 ≤ T) (v : ℝ) (hv : v ∈ Set.Icc (0 : ℝ) 1)
    (μ : ℕ → ℝ) (hD : demandVariation μ T ≤ (T : ℝ) ^ v) :
    ∑ t ∈ Finset.Icc (windowSize T v κ + 1) T,
        |(1 / (windowSize T v κ : ℝ)) *
          ∑ s ∈ Finset.Ico (t - windowSize T v κ) t, (μ s - μ t)| ≤
      Real.sqrt (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
  have hX : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
  have hX0 : (0 : ℝ) < (T : ℝ) := by linarith
  have hP1 : 1 ≤ (T : ℝ) ^ ((1 - v) / 2) := Real.one_le_rpow hX (by linarith [hv.2])
  have hPpos : 0 < (T : ℝ) ^ ((1 - v) / 2) := by linarith
  have hD0 := dv_nonneg μ T
  have hTv : 0 ≤ (T : ℝ) ^ v := le_trans hD0 hD
  have hceil := Nat.ceil_lt_add_one (mul_nonneg hκ.le hPpos.le)
  have hcpos : 0 < ⌈κ * (T : ℝ) ^ ((1 - v) / 2)⌉₊ := Nat.ceil_pos.mpr (mul_pos hκ hPpos)
  obtain ⟨n, hn⟩ : ∃ n, n = windowSize T v κ := ⟨_, rfl⟩
  have hn' : n = ⌈κ * (T : ℝ) ^ ((1 - v) / 2)⌉₊ := hn
  rw [← hn]
  rw [← hn'] at hceil hcpos
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hcpos
  have hn0 : (n : ℝ) ≠ 0 := hnR.ne'
  have hnle : (n : ℝ) ≤ (κ + 1) * (T : ℝ) ^ ((1 - v) / 2) := by nlinarith
  have hpow : (T : ℝ) * ((T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v) =
      (T : ℝ) ^ ((3 + v) / 4) * (T : ℝ) ^ ((3 + v) / 4) := by
    calc (T : ℝ) * ((T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v)
        = (T : ℝ) ^ (1 : ℝ) * ((T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v) := by rw [Real.rpow_one]
      _ = (T : ℝ) ^ ((1 : ℝ) + ((1 - v) / 2 + v)) := by
          rw [Real.rpow_add hX0, Real.rpow_add hX0]
      _ = (T : ℝ) ^ ((3 + v) / 4 + (3 + v) / 4) := by
          congr 1
          ring
      _ = (T : ℝ) ^ ((3 + v) / 4) * (T : ℝ) ^ ((3 + v) / 4) := Real.rpow_add hX0 _ _
  have hB : ∀ j ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t| ≤
      Real.sqrt ((T : ℝ) * ((n : ℝ) * (T : ℝ) ^ v)) := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
    have h1 : (∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t|) ^ 2 ≤
        ((Finset.Icc (n + 1) T).card : ℝ) * ∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t| ^ 2 :=
      sq_sum_le_card_mul_sum_sq
    have h2 : ∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t| ^ 2 ≤ (n : ℝ) * (T : ℝ) ^ v := by
      calc ∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t| ^ 2
          = ∑ t ∈ Finset.Icc (n + 1) T, (μ t - μ (t - j)) ^ 2 :=
            Finset.sum_congr rfl (fun t _ => by rw [sq_abs]; ring)
        _ ≤ ∑ t ∈ Finset.Icc (j + 1) T, (μ t - μ (t - j)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc (by omega) le_rfl)
              (fun _ _ _ => sq_nonneg _)
        _ ≤ (j : ℝ) * demandVariation μ T := shiftSum μ T j (by omega)
        _ ≤ (n : ℝ) * (T : ℝ) ^ v := mul_le_mul (by exact_mod_cast hjn) hD hD0 hnR.le
    have h3 : ((Finset.Icc (n + 1) T).card : ℝ) ≤ (T : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : T + 1 - (n + 1) ≤ T)
    have h4 : (∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t|) ^ 2 ≤
        (T : ℝ) * ((n : ℝ) * (T : ℝ) ^ v) :=
      le_trans h1 (mul_le_mul h3 h2 (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hX0.le)
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt h4)
  have hre : ∀ t ∈ Finset.Icc (n + 1) T, ∑ s ∈ Finset.Ico (t - n) t, (μ s - μ t) =
      ∑ j ∈ Finset.Icc 1 n, (μ (t - j) - μ t) := by
    intro t ht
    have htn := (Finset.mem_Icc.mp ht).1
    apply Finset.sum_nbij' (fun s => t - s) (fun j => t - j)
    · intro s hs
      have := Finset.mem_Ico.mp hs
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j hj
      have := Finset.mem_Icc.mp hj
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro s hs
      have := Finset.mem_Ico.mp hs
      show t - (t - s) = s
      omega
    · intro j hj
      have := Finset.mem_Icc.mp hj
      show t - (t - j) = j
      omega
    · intro s hs
      have := Finset.mem_Ico.mp hs
      have e : t - (t - s) = s := by omega
      show μ s - μ t = μ (t - (t - s)) - μ t
      rw [e]
  have hinv : 0 < 1 / (n : ℝ) := one_div_pos.mpr hnR
  have hQ : 0 ≤ (T : ℝ) ^ ((3 + v) / 4) := (Real.rpow_pos_of_pos hX0 _).le
  have hle : (T : ℝ) * ((n : ℝ) * (T : ℝ) ^ v) ≤
      (κ + 1) * ((T : ℝ) ^ ((3 + v) / 4) * (T : ℝ) ^ ((3 + v) / 4)) := by
    rw [← hpow]
    have h5 : (n : ℝ) * (T : ℝ) ^ v ≤ (κ + 1) * (T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v :=
      mul_le_mul_of_nonneg_right hnle hTv
    have h6 := mul_le_mul_of_nonneg_left h5 hX0.le
    have e : (T : ℝ) * ((κ + 1) * (T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v) =
        (κ + 1) * ((T : ℝ) * ((T : ℝ) ^ ((1 - v) / 2) * (T : ℝ) ^ v)) := by ring
    rw [e] at h6
    exact h6
  calc ∑ t ∈ Finset.Icc (n + 1) T, |(1 / (n : ℝ)) * ∑ s ∈ Finset.Ico (t - n) t, (μ s - μ t)|
      ≤ ∑ t ∈ Finset.Icc (n + 1) T, (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, |μ (t - j) - μ t| :=
        Finset.sum_le_sum (fun t ht => by
          rw [hre t ht, abs_mul, abs_of_pos hinv]
          exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hinv.le)
    _ = (1 / (n : ℝ)) * ∑ j ∈ Finset.Icc 1 n, ∑ t ∈ Finset.Icc (n + 1) T, |μ (t - j) - μ t| := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1 / (n : ℝ)) * ∑ _j ∈ Finset.Icc 1 n, Real.sqrt ((T : ℝ) * ((n : ℝ) * (T : ℝ) ^ v)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB) hinv.le
    _ = Real.sqrt ((T : ℝ) * ((n : ℝ) * (T : ℝ) ^ v)) := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_assoc,
          one_div, inv_mul_cancel₀ hn0, one_mul]
    _ ≤ Real.sqrt ((κ + 1) * ((T : ℝ) ^ ((3 + v) / 4) * (T : ℝ) ^ ((3 + v) / 4))) :=
        Real.sqrt_le_sqrt hle
    _ = Real.sqrt (κ + 1) * (T : ℝ) ^ ((3 + v) / 4) := by
        rw [Real.sqrt_mul (by linarith), Real.sqrt_mul_self hQ]

end NNVAux

open NonstatNV

theorem solution (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ T : ℕ, 1 ≤ T → ∀ v ∈ Set.Icc (0 : ℝ) 1, ∀ μ : ℕ → ℝ,
      demandVariation μ T ≤ (T : ℝ) ^ v →
        ∑ t ∈ Finset.Icc (windowSize T v κ + 1) T,
            |(1 / (windowSize T v κ : ℝ)) *
              ∑ s ∈ Finset.Ico (t - windowSize T v κ) t, (μ s - μ t)| ≤
          C₂ * (T : ℝ) ^ ((3 + v) / 4) := by
  refine ⟨Real.sqrt (κ + 1), Real.sqrt_pos.mpr (by linarith), ?_⟩
  intro T hT v hv μ hD
  exact NNVAux.main κ hκ T hT v hv μ hD
