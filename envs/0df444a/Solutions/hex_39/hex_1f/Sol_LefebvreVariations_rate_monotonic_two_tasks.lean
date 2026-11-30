-- Prove2me | solution 1 for LefebvreVariations.rate_monotonic_two_tasks
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:39:25.561421+00:00
-- url     : https://prove2.me/submissions/c6a627c7-dd68-480d-95f9-8a0ee81bd1ab

import Mathlib

theorem rm2_rel (t T : ℕ) (hT : 1 ≤ T) :
    ((Finset.range (t + 1)).filter (fun k => k * T ≤ t)).card = t / T + 1 := by
  have : (Finset.range (t + 1)).filter (fun k => k * T ≤ t) = Finset.range (t / T + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    simp only [Nat.lt_succ_iff]
    rw [Nat.le_div_iff_mul_le (by omega)]
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      nlinarith
  rw [this, Finset.card_range]

theorem rm2_succ (σ : ℕ → Option (Fin 2)) (i : Fin 2) (t : ℕ) :
    ((Finset.range (t + 1)).filter (fun s => σ s = some i)).card =
      ((Finset.range t).filter (fun s => σ s = some i)).card + if σ t = some i then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem rm2_mono (σ : ℕ → Option (Fin 2)) (i : Fin 2) {a b : ℕ} (h : a ≤ b) :
    ((Finset.range a).filter (fun s => σ s = some i)).card ≤
      ((Finset.range b).filter (fun s => σ s = some i)).card := by
  apply Finset.card_le_card
  intro x
  simp only [Finset.mem_filter, Finset.mem_range]
  exact fun hx => ⟨by omega, hx.2⟩

/-- Liu–Layland bound for n = 2 as an integer inequality. -/
theorem rm2_int (Ch Cl T q r : ℕ) (hCh : Ch ≤ T) (hr : r < T) (hq : 1 ≤ q)
    (hU : (Ch : ℝ) / T + (Cl : ℝ) / (q * T + r) ≤ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) - 1)) :
    Cl + q * Ch + min r Ch ≤ q * T + r := by
  set s : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 2) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs2 : s * s = 2 := by
    rw [hs, ← Real.rpow_add (by norm_num)]; norm_num
  have hs1 : s < 3 / 2 := by nlinarith
  have hT : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTl : (0 : ℝ) < q * T + r := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  by_contra hcon
  rw [not_le] at hcon
  rw [div_add_div _ _ hT.ne' hTl.ne', div_le_iff₀ (by positivity)] at hU
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hrT : (r : ℝ) < T := by exact_mod_cast hr
  have hChT : (Ch : ℝ) ≤ T := by exact_mod_cast hCh
  have hr0 : (0 : ℝ) ≤ r := by positivity
  have hsq : 0 ≤ ((r : ℝ) - (s - 1) * T) ^ 2 := sq_nonneg _
  rcases le_total r Ch with h | h
  · rw [min_eq_left h] at hcon
    have h' : (q * T + r + 1 : ℝ) ≤ Cl + q * Ch + r := by exact_mod_cast hcon
    have hrc : (r : ℝ) ≤ Ch := by exact_mod_cast h
    -- Ch*Tl + Cl*T ≥ q T² + r² + T
    have key : (q : ℝ) * T ^ 2 + r ^ 2 + T ≤ Ch * (q * T + r) + Cl * T := by
      nlinarith [mul_le_mul_of_nonneg_right h' hT.le, mul_le_mul_of_nonneg_left hrc hr0]
    nlinarith [mul_nonneg (sub_nonneg.2 hqr) (sq_nonneg (T : ℝ)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hqr) (sq_nonneg (T : ℝ))) (by nlinarith : (0:ℝ) ≤ 3 - 2 * s)]
  · rw [min_eq_right h] at hcon
    have h' : (q * T + r + 1 : ℝ) ≤ Cl + q * Ch + Ch := by exact_mod_cast hcon
    have hrc : (Ch : ℝ) ≤ r := by exact_mod_cast h
    have key : (T : ℝ) * (q * T + r) - r * (T - r) + T ≤ Ch * (q * T + r) + Cl * T := by
      nlinarith [mul_le_mul_of_nonneg_right h' hT.le,
        mul_le_mul_of_nonneg_right hrc (sub_nonneg.2 hrT.le)]
    nlinarith [mul_nonneg (sub_nonneg.2 hqr) (sq_nonneg (T : ℝ)),
      mul_nonneg (mul_nonneg (sub_nonneg.2 hqr) (sq_nonneg (T : ℝ))) (by nlinarith : (0:ℝ) ≤ 3 - 2 * s)]

theorem rm2_core (C T : Fin 2 → ℕ) (h l : Fin 2) (hhl : h ≠ l)
    (hpri : T h < T l ∨ (T h = T l ∧ h < l))
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i)
    (hU : (C h : ℝ) / (T h : ℝ) + (C l : ℝ) / (T l : ℝ) ≤ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) - 1))
    (σ : ℕ → Option (Fin 2))
    (hσ : ∀ (t : ℕ) (i : Fin 2), σ t = some i ↔
      (((Finset.range t).filter (fun s => σ s = some i)).card <
          C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card) ∧
      ∀ j : Fin 2, (T j < T i ∨ (T j = T i ∧ j < i)) →
        C j * ((Finset.range (t + 1)).filter (fun k => k * T j ≤ t)).card ≤
          ((Finset.range t).filter (fun s => σ s = some j)).card)
    (k : ℕ) :
    (k + 1) * C h ≤ ((Finset.range ((k + 1) * T h)).filter (fun s => σ s = some h)).card ∧
    (k + 1) * C l ≤ ((Finset.range ((k + 1) * T l)).filter (fun s => σ s = some l)).card := by
  set S : Fin 2 → ℕ → ℕ := fun i t => ((Finset.range t).filter (fun s => σ s = some i)).card
    with hSdef
  have hSsucc : ∀ i t, S i (t + 1) = S i t + if σ t = some i then 1 else 0 :=
    fun i t => rm2_succ σ i t
  have hSmono : ∀ i a b, a ≤ b → S i a ≤ S i b := fun i a b hab => rm2_mono σ i hab
  have hhv : h.val ≠ l.val := fun e => hhl (Fin.ext e)
  have hj : ∀ j : Fin 2, j = h ∨ j = l := by
    intro j
    have := j.isLt; have := h.isLt; have := l.isLt
    rcases Nat.lt_or_ge j.val 1 with a | a
    · rcases Nat.lt_or_ge h.val 1 with b | b
      · left; exact Fin.ext (by omega)
      · right; exact Fin.ext (by omega)
    · rcases Nat.lt_or_ge h.val 1 with b | b
      · right; exact Fin.ext (by omega)
      · left; exact Fin.ext (by omega)
  have hCh := hC h
  have hCl := hC l
  have hCTh := hCT h
  have hCTl := hCT l
  have hTh : 1 ≤ T h := le_trans hCh hCTh
  have hTl : 1 ≤ T l := le_trans hCl hCTl
  have hThl : T h ≤ T l := by rcases hpri with a | a <;> omega
  -- σ characterisation for h
  have hσh : ∀ t, σ t = some h ↔ S h t < C h * (t / T h + 1) := by
    intro t
    rw [hσ t h, rm2_rel t _ hTh]
    constructor
    · exact fun hh => hh.1
    · intro hh
      refine ⟨hh, ?_⟩
      intro j hjj
      exfalso
      rcases hj j with rfl | rfl
      · rcases hjj with a | a
        · omega
        · exact lt_irrefl _ a.2
      · rcases hjj with a | ⟨a, b⟩
        · omega
        · rcases hpri with c | ⟨_, d⟩
          · omega
          · exact lt_asymm b d
  -- σ for l (the direction we need)
  have hσl : ∀ t, S l t < C l * (t / T l + 1) → C h * (t / T h + 1) ≤ S h t → σ t = some l := by
    intro t h1 h0
    rw [hσ t l, rm2_rel t _ hTl]
    refine ⟨h1, ?_⟩
    intro j hjj
    rcases hj j with rfl | rfl
    · simpa [rm2_rel t _ hTh] using h0
    · exfalso
      rcases hjj with a | a
      · omega
      · exact lt_irrefl _ a.2
  -- exact service of h
  have hS0 : ∀ q r, r ≤ T h → S h (q * T h + r) = q * C h + min r (C h) := by
    intro q
    induction q with
    | zero =>
      intro r hr
      induction r with
      | zero => simp [hSdef]
      | succ r ih =>
        have ih' := ih (by omega)
        simp only [zero_mul, zero_add] at ih' ⊢
        rw [hSsucc]
        have hdiv : r / T h = 0 := Nat.div_eq_of_lt (by omega)
        by_cases hrc : r < C h
        · have : σ r = some h := (hσh r).2 (by rw [ih', hdiv]; omega)
          rw [if_pos this, ih']; omega
        · have : ¬ σ r = some h := fun hh => by
            have := (hσh r).1 hh; rw [ih', hdiv] at this; omega
          rw [if_neg this, ih']; omega
    | succ q ihq =>
      intro r hr
      induction r with
      | zero =>
        have := ihq (T h) le_rfl
        rw [show (q + 1) * T h + 0 = q * T h + T h by ring, this]
        rw [min_eq_right hCTh]; simp; ring
      | succ r ih =>
        have ih' := ih (by omega)
        rw [show (q + 1) * T h + (r + 1) = (q + 1) * T h + r + 1 by ring, hSsucc]
        have hdiv : ((q + 1) * T h + r) / T h = q + 1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega)]
          simp
        have e : C h * (q + 1 + 1) = (q + 1) * C h + C h := by ring
        by_cases hrc : r < C h
        · have : σ ((q + 1) * T h + r) = some h :=
            (hσh _).2 (by rw [ih', hdiv]; omega)
          rw [if_pos this, ih']; omega
        · have : ¬ σ ((q + 1) * T h + r) = some h := fun hh => by
            have := (hσh _).1 hh; rw [ih', hdiv] at this; omega
          rw [if_neg this, ih']; omega
  -- subadditivity of h's service
  have hsub : ∀ a L, S h (a + L) ≤ S h a + S h L := by
    intro a L
    have ea := Nat.div_add_mod a (T h)
    have eL := Nat.div_add_mod L (T h)
    have ra := Nat.mod_lt a (show T h > 0 by omega)
    have rL := Nat.mod_lt L (show T h > 0 by omega)
    set q1 := a / T h
    set r1 := a % T h
    set q2 := L / T h
    set r2 := L % T h
    have Sa : S h a = q1 * C h + min r1 (C h) := by
      rw [← hS0 q1 r1 ra.le, ← ea, Nat.mul_comm]
    have SL : S h L = q2 * C h + min r2 (C h) := by
      rw [← hS0 q2 r2 rL.le, ← eL, Nat.mul_comm]
    rw [Sa, SL]
    rcases le_or_gt (r1 + r2) (T h) with hle | hgt
    · have e : a + L = (q1 + q2) * T h + (r1 + r2) := by
        rw [← ea, ← eL]; ring
      rw [e, hS0 _ _ hle, Nat.add_mul]
      omega
    · have e : a + L = (q1 + q2 + 1) * T h + (r1 + r2 - T h) := by
        rw [Nat.add_mul, Nat.add_mul, one_mul, Nat.mul_comm q1, Nat.mul_comm q2]
        omega
      rw [e, hS0 _ _ (by omega), Nat.add_mul, Nat.add_mul, one_mul]
      omega
  refine ⟨?_, ?_⟩
  · show (k + 1) * C h ≤ S h ((k + 1) * T h)
    have := hS0 (k + 1) 0 (by omega)
    simp only [add_zero, min_eq_left (Nat.zero_le _)] at this
    omega
  · show (k + 1) * C l ≤ S l ((k + 1) * T l)
    -- integer form of the utilization bound
    have eTl := Nat.div_add_mod (T l) (T h)
    have hrl := Nat.mod_lt (T l) (show T h > 0 by omega)
    have hq1 : 1 ≤ T l / T h := (Nat.one_le_div_iff (by omega)).2 hThl
    have hint : C l + S h (T l) ≤ T l := by
      have hS := hS0 (T l / T h) (T l % T h) hrl.le
      rw [Nat.mul_comm, eTl] at hS
      rw [hS]
      have := rm2_int (C h) (C l) (T h) (T l / T h) (T l % T h) hCTh hrl hq1 (by
        have e : ((T l / T h : ℕ) : ℝ) * (T h : ℝ) + ((T l % T h : ℕ) : ℝ) = (T l : ℝ) := by
          exact_mod_cast (by rw [Nat.mul_comm]; exact eTl)
        rw [e]; exact hU)
      rw [Nat.mul_comm (T l / T h) (T h), eTl] at this
      omega
    -- inside window m, l runs whenever h is idle and l still owes work
    have hwin : ∀ m d, d ≤ T l →
        C l * (m + 1) ≤ S l (m * T l + d) ∨
          S l (m * T l) + S h (m * T l) + d ≤ S l (m * T l + d) + S h (m * T l + d) := by
      intro m d
      induction d with
      | zero => intro _; right; simp
      | succ d ih =>
        intro hd
        have ih' := ih (by omega)
        set t := m * T l + d with ht
        rw [show m * T l + (d + 1) = t + 1 by omega, hSsucc, hSsucc]
        by_cases hD : C l * (m + 1) ≤ S l t
        · left; split_ifs <;> omega
        · rcases ih' with a | a
          · omega
          · right
            by_cases hh : σ t = some h
            · rw [if_pos hh]; split_ifs <;> omega
            · have hdiv : t / T l = m := by
                apply Nat.div_eq_of_lt_le
                · rw [ht]; nlinarith
                · rw [ht]; nlinarith
              have h0 : C h * (t / T h + 1) ≤ S h t := by
                by_contra hc; exact hh ((hσh t).2 (by omega))
              have := hσl t (by rw [hdiv]; omega) h0
              rw [if_pos this]; split_ifs <;> omega
    have hmain : ∀ m, m * C l ≤ S l (m * T l) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hw := hwin m (T l) le_rfl
        have hs := hsub (m * T l) (T l)
        have e1 : (m + 1) * T l = m * T l + T l := by ring
        have e2 : (m + 1) * C l = C l * (m + 1) := by ring
        have e3 : C l * (m + 1) = m * C l + C l := by ring
        rw [e1]
        omega
    exact hmain (k + 1)

theorem solution (C T : Fin 2 → ℕ)
    (hC : ∀ i, 1 ≤ C i) (hCT : ∀ i, C i ≤ T i)
    (hU : ∑ i, (C i : ℝ) / (T i : ℝ) ≤ 2 * ((2 : ℝ) ^ ((1 : ℝ) / 2) - 1))
    (σ : ℕ → Option (Fin 2))
    (hσ : ∀ (t : ℕ) (i : Fin 2), σ t = some i ↔
      (((Finset.range t).filter (fun s => σ s = some i)).card <
          C i * ((Finset.range (t + 1)).filter (fun k => k * T i ≤ t)).card) ∧
      ∀ j : Fin 2, (T j < T i ∨ (T j = T i ∧ j < i)) →
        C j * ((Finset.range (t + 1)).filter (fun k => k * T j ≤ t)).card ≤
          ((Finset.range t).filter (fun s => σ s = some j)).card)
    (i : Fin 2) (k : ℕ) :
    (k + 1) * C i ≤
      ((Finset.range ((k + 1) * T i)).filter (fun s => σ s = some i)).card := by
  rw [Fin.sum_univ_two] at hU
  rcases lt_or_ge (T 1) (T 0) with h10 | h01
  · have hc := rm2_core C T 1 0 (by decide) (Or.inl h10) hC hCT (by rw [add_comm]; exact hU)
      σ hσ k
    fin_cases i
    · exact hc.2
    · exact hc.1
  · have hc := rm2_core C T 0 1 (by decide)
      (by rcases lt_or_eq_of_le h01 with a | a
          · exact Or.inl a
          · exact Or.inr ⟨a, by decide⟩) hC hCT hU σ hσ k
    fin_cases i
    · exact hc.1
    · exact hc.2
