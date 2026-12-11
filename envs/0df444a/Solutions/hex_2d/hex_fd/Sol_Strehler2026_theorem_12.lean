-- Prove2me | solution 1 for Strehler2026.theorem_12
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:48:08.195834+00:00
-- url     : https://prove2.me/submissions/3fb82cb5-a4b9-4d5d-a81f-8a934dbce6e0

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Theorems.hex_0d.hex_16.Thm_Strehler2026_lower_bound
import Theorems.hex_0b.hex_e8.Thm_Strehler2026_time_reversal
import Theorems.hex_4c.hex_b5.Thm_Strehler2026_sigma_start_goal
import Theorems.hex_9d.hex_8c.Thm_Strehler2026_values_small
import Mathlib

namespace Strehler2026
namespace T12

/-- Position given by the low/high card functions (piles are 0-based). -/
def pos (n : ℕ) (L H : ℕ → ℕ) : Position :=
  (List.range n).map fun i => ({L i, H i} : Multiset ℕ)

theorem pos_congr {n : ℕ} {L H L' H' : ℕ → ℕ}
    (h : ∀ x, x < n → L' x = L x ∧ H' x = H x) : pos n L' H' = pos n L H := by
  unfold pos
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [(h i hi).1, (h i hi).2]

theorem pos_split (n j : ℕ) (L H : ℕ → ℕ) (hj : j + 1 < n) :
    pos n L H = pos j L H ++ ({L j, H j} : Multiset ℕ) :: ({L (j + 1), H (j + 1)} : Multiset ℕ) ::
      (List.range (n - j - 2)).map
        (fun i => ({L (j + 2 + i), H (j + 2 + i)} : Multiset ℕ)) := by
  obtain ⟨r, rfl⟩ : ∃ r, n = j + (2 + r) := ⟨n - j - 2, by omega⟩
  have e : j + (2 + r) - j - 2 = r := by omega
  rw [e]
  unfold pos
  rw [List.range_add, List.map_append, List.range_add, List.map_append, List.map_append]
  simp [List.range_succ, Nat.add_assoc]

theorem mono_append {js ks : List ℕ} {p q r : Position}
    (h1 : MonoStdRun js p q) (h2 : MonoStdRun ks q r) : MonoStdRun (js ++ ks) p r := by
  induction h1 with
  | nil p => simpa using h2
  | cons hm _ ih => exact MonoStdRun.cons hm (ih h2)

/-- `Run k P Q`: `k` monotone standard moves lead from `P` to `Q`. -/
def Run (k : ℕ) (P Q : Position) : Prop := ∃ js : List ℕ, js.length = k ∧ MonoStdRun js P Q

theorem Run.refl (P : Position) : Run 0 P P := ⟨[], rfl, MonoStdRun.nil P⟩

theorem Run.trans {k l : ℕ} {P Q R : Position} (h1 : Run k P Q) (h2 : Run l Q R) :
    Run (k + l) P R := by
  obtain ⟨js, hj, h1⟩ := h1
  obtain ⟨ks, hk, h2⟩ := h2
  exact ⟨js ++ ks, by simp [hj, hk], mono_append h1 h2⟩

theorem Run.single {j : ℕ} {P Q : Position} (h : IsMonoStdMoveAt j P Q) : Run 1 P Q :=
  ⟨[j], rfl, MonoStdRun.cons h (MonoStdRun.nil Q)⟩

theorem Run.cast {k l : ℕ} {P Q : Position} (h : Run k P Q) (e : k = l) : Run l P Q := e ▸ h

theorem step_at (n j : ℕ) (L H L' H' : ℕ → ℕ) (hj : j + 1 < n)
    (h1 : L j ≤ H j) (h2 : L (j + 1) ≤ H (j + 1)) (h3 : L (j + 1) < H j)
    (h4 : L (j + 1) ≤ L j) (h5 : H (j + 1) ≤ H j)
    (e1 : L' j = L (j + 1)) (e2 : H' j = L j) (e3 : L' (j + 1) = H (j + 1))
    (e4 : H' (j + 1) = H j)
    (e5 : ∀ x, x ≠ j → x ≠ j + 1 → L' x = L x ∧ H' x = H x) :
    IsMonoStdMoveAt j (pos n L H) (pos n L' H') := by
  refine ⟨pos j L H, (List.range (n - j - 2)).map
      (fun i => ({L (j + 2 + i), H (j + 2 + i)} : Multiset ℕ)),
    L j, H j, L (j + 1), H (j + 1), by simp [pos], h1, h2, h3, h4, h5, pos_split n j L H hj, ?_⟩
  rw [pos_split n j L' H' hj, e1, e2, e3, e4]
  have hpre : pos j L' H' = pos j L H := pos_congr (fun x hx => e5 x (by omega) (by omega))
  have hpost : (List.range (n - j - 2)).map
      (fun i => ({L' (j + 2 + i), H' (j + 2 + i)} : Multiset ℕ)) =
      (List.range (n - j - 2)).map
      (fun i => ({L (j + 2 + i), H (j + 2 + i)} : Multiset ℕ)) := by
    apply List.map_congr_left
    intro i _
    rw [(e5 (j + 2 + i) (by omega) (by omega)).1, (e5 (j + 2 + i) (by omega) (by omega)).2]
  rw [hpre, hpost]

/-- Low cards after the wave `W(a ← b)` (0-based piles `a < b`). -/
def waveL (a b : ℕ) (L H : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = a then L b else if x = b then H b else L x

/-- High cards after the wave `W(a ← b)`. -/
def waveH (a b : ℕ) (L H : ℕ → ℕ) (x : ℕ) : ℕ :=
  if x = a then L a else if a < x ∧ x ≤ b then H (x - 1) else H x

theorem wave_run_aux (n b : ℕ) (L H : ℕ → ℕ) (hb : b < n) (w5 : L b ≤ H b)
    (w6 : H b ≤ H (b - 1)) :
    ∀ d a, a + (d + 1) = b →
    (∀ x, a ≤ x → x < b → L b ≤ L x) → (∀ x, a ≤ x → x < b → L x ≤ H x) →
    (∀ x, a ≤ x → x < b → L b < H x) → (∀ x, a ≤ x → x + 1 < b → L (x + 1) ≤ H x) →
    Run (d + 1) (pos n L H) (pos n (waveL a b L H) (waveH a b L H)) := by
  intro d
  induction d with
  | zero =>
    intro a hab w1 w2 w3 w4
    have hba : b = a + 1 := by omega
    subst hba
    apply Run.single (j := a)
    apply step_at n a L H _ _ hb (w2 a le_rfl (by omega)) w5 (w3 a le_rfl (by omega))
      (w1 a le_rfl (by omega)) (by simpa using w6)
    · simp [waveL]
    · simp [waveH]
    · simp [waveL]
    · simp [waveH]
    · intro x hx1 hx2
      constructor
      · simp [waveL, hx1, hx2]
      · have : ¬ (a < x ∧ x ≤ a + 1) := by omega
        simp [waveH, hx1, this]
  | succ d ih =>
    intro a hab w1 w2 w3 w4
    have h := ih (a + 1) (by omega) (fun x hx => w1 x (by omega)) (fun x hx => w2 x (by omega))
      (fun x hx => w3 x (by omega)) (fun x hx => w4 x (by omega))
    have ha1 : a ≠ a + 1 := by omega
    have hab' : a ≠ b := by omega
    have hab'' : a + 1 ≠ b := by omega
    have hstep : IsMonoStdMoveAt a (pos n (waveL (a + 1) b L H) (waveH (a + 1) b L H))
        (pos n (waveL a b L H) (waveH a b L H)) := by
      apply step_at n a _ _ _ _ (by omega)
      · have : ¬ (a + 1 < a ∧ a ≤ b) := by omega
        simpa [waveL, waveH, hab', this] using w2 a le_rfl (by omega)
      · simpa [waveL, waveH] using w1 (a + 1) (by omega) (by omega)
      · have : ¬ (a + 1 < a ∧ a ≤ b) := by omega
        simpa [waveL, waveH, hab', this] using w3 a le_rfl (by omega)
      · simpa [waveL, waveH, hab'] using w1 a le_rfl (by omega)
      · have : ¬ (a + 1 < a ∧ a ≤ b) := by omega
        simpa [waveL, waveH, hab', this] using w4 a le_rfl (by omega)
      · simp [waveL]
      · simp [waveL, waveH, hab']
      · simp [waveL, waveH, hab'']
      · have h1 : ¬ (a + 1 < a ∧ a ≤ b) := by omega
        have h2 : a + 1 ≤ b := by omega
        simp [waveH, h1, h2]
      · intro x hx1 hx2
        constructor
        · simp [waveL, hx1, hx2]
        · by_cases hx : a < x ∧ x ≤ b
          · have hx' : a + 1 < x ∧ x ≤ b := by omega
            simp [waveH, hx1, hx2, hx, hx']
          · have hx' : ¬ (a + 1 < x ∧ x ≤ b) := by omega
            simp [waveH, hx1, hx2, hx, hx']
    exact Run.trans h (Run.single hstep)

/-- A wave `W(a ← b)` is a run of `b - a` monotone standard moves. -/
theorem wave_run (n a b : ℕ) (L H L' H' : ℕ → ℕ) (hab : a < b) (hb : b < n)
    (w1 : ∀ x, a ≤ x → x < b → L b ≤ L x) (w2 : ∀ x, a ≤ x → x < b → L x ≤ H x)
    (w3 : ∀ x, a ≤ x → x < b → L b < H x) (w4 : ∀ x, a ≤ x → x + 1 < b → L (x + 1) ≤ H x)
    (w5 : L b ≤ H b) (w6 : H b ≤ H (b - 1))
    (hL : ∀ x, x < n → L' x = waveL a b L H x) (hH : ∀ x, x < n → H' x = waveH a b L H x) :
    Run (b - a) (pos n L H) (pos n L' H') := by
  have h := wave_run_aux n b L H hb w5 w6 (b - a - 1) a (by omega) w1 w2 w3 w4
  rw [pos_congr (fun x hx => ⟨hL x hx, hH x hx⟩)]
  exact h.cast (by omega)

end T12
end Strehler2026

namespace Strehler2026
namespace T12

/-- Low cards after `i` waves of a fold of the block of piles `(p, p + 2r]`. -/
def foldL (p r i : ℕ) (L H : ℕ → ℕ) (x : ℕ) : ℕ :=
  if p < x ∧ x ≤ p + i then L (2 * p + 2 * r + 1 - x)
  else if p + 2 * r - i < x ∧ x ≤ p + 2 * r then H (2 * x - p - 2 * r)
  else L x

/-- High cards after `i` waves of a fold of the block of piles `(p, p + 2r]`. -/
def foldH (p r i : ℕ) (L H : ℕ → ℕ) (x : ℕ) : ℕ :=
  if p < x ∧ x ≤ p + i then L x
  else if p + i < x ∧ x ≤ p + 2 * r - i then H (x - i)
  else if p + 2 * r - i < x ∧ x ≤ p + 2 * r then H (2 * x - p - 2 * r - 1)
  else H x

theorem fold_step_L (p r i : ℕ) (L H : ℕ → ℕ) (hi : i < r) (x : ℕ) :
    foldL p r (i + 1) L H x =
      waveL (p + 1 + i) (p + 2 * r - i) (foldL p r i L H) (foldH p r i L H) x := by
  unfold waveL
  simp only [foldL, foldH]
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

theorem fold_step_H (p r i : ℕ) (L H : ℕ → ℕ) (hi : i < r) (x : ℕ) :
    foldH p r (i + 1) L H x =
      waveH (p + 1 + i) (p + 2 * r - i) (foldL p r i L H) (foldH p r i L H) x := by
  unfold waveH
  simp only [foldL, foldH]
  split_ifs <;> first | rfl | omega | (congr 1 <;> omega)

theorem fold_run (n p r : ℕ) (L H : ℕ → ℕ) (hn : p + 2 * r < n)
    (hl : ∀ x y, p < x → x < y → y ≤ p + 2 * r → L y < L x)
    (hh : ∀ x y, p < x → x < y → y ≤ p + 2 * r → H y < H x)
    (hlh : ∀ x, p < x → x ≤ p + 2 * r → L x < H x) :
    ∀ i, i ≤ r → ∃ c, c + i * i = 2 * r * i ∧
      Run c (pos n L H) (pos n (foldL p r i L H) (foldH p r i L H)) := by
  have hh' : ∀ x y, p < x → x ≤ y → y ≤ p + 2 * r → H y ≤ H x := by
    intro x y hx hxy hy
    rcases Nat.eq_or_lt_of_le hxy with h | h
    · subst h; exact le_rfl
    · exact (hh x y hx h hy).le
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨0, by simp, ?_⟩
    have : pos n (foldL p r 0 L H) (foldH p r 0 L H) = pos n L H := by
      apply pos_congr
      intro x hx
      constructor
      · unfold foldL; split_ifs <;> first | rfl | omega
      · unfold foldH; split_ifs <;> first | rfl | omega
    rw [this]; exact Run.refl _
  | succ i ih =>
    intro hi
    obtain ⟨c, hc, hrun⟩ := ih (by omega)
    have hLmid : ∀ x, p + i < x → x ≤ p + 2 * r - i → foldL p r i L H x = L x := by
      intro x h1 h2
      unfold foldL
      rw [if_neg (by omega), if_neg (by omega)]
    have hHmid : ∀ x, p + i < x → x ≤ p + 2 * r - i → foldH p r i L H x = H (x - i) := by
      intro x h1 h2
      unfold foldH
      rw [if_neg (by omega), if_pos (by omega)]
    refine ⟨c + (2 * r - 2 * i - 1), ?_, Run.trans hrun ?_⟩
    · have e1 : (i + 1) * (i + 1) = i * i + 2 * i + 1 := by ring
      have e2 : 2 * r * (i + 1) = 2 * r * i + 2 * r := by ring
      omega
    · have hw := wave_run n (p + 1 + i) (p + 2 * r - i) (foldL p r i L H) (foldH p r i L H)
        (foldL p r (i + 1) L H) (foldH p r (i + 1) L H) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact hw.cast (by omega)
      · intro x h1 h2
        rw [hLmid _ (by omega) (by omega), hLmid _ (by omega) (by omega)]
        exact (hl x _ (by omega) (by omega) (by omega)).le
      · intro x h1 h2
        rw [hLmid _ (by omega) (by omega), hHmid _ (by omega) (by omega)]
        exact (hlh x (by omega) (by omega)).le.trans (hh' (x - i) x (by omega) (by omega) (by omega))
      · intro x h1 h2
        rw [hLmid _ (by omega) (by omega), hHmid _ (by omega) (by omega)]
        exact (hl x _ (by omega) (by omega) (by omega)).trans_le
          ((hlh x (by omega) (by omega)).le.trans (hh' (x - i) x (by omega) (by omega) (by omega)))
      · intro x h1 h2
        rw [hLmid _ (by omega) (by omega), hHmid _ (by omega) (by omega)]
        exact (hl x (x + 1) (by omega) (by omega) (by omega)).le.trans
          ((hlh x (by omega) (by omega)).le.trans (hh' (x - i) x (by omega) (by omega) (by omega)))
      · rw [hLmid _ (by omega) (by omega), hHmid _ (by omega) (by omega)]
        exact (hlh _ (by omega) (by omega)).le.trans
          (hh' (p + 2 * r - i - i) (p + 2 * r - i) (by omega) (by omega) (by omega))
      · rw [hHmid _ (by omega) (by omega), hHmid _ (by omega) (by omega)]
        exact hh' _ _ (by omega) (by omega) (by omega)
      · intro x _
        exact fold_step_L p r i L H (by omega) x
      · intro x _
        exact fold_step_H p r i L H (by omega) x

theorem fold_full (n p r : ℕ) (L H : ℕ → ℕ) (hn : p + 2 * r < n)
    (hl : ∀ x y, p < x → x < y → y ≤ p + 2 * r → L y < L x)
    (hh : ∀ x y, p < x → x < y → y ≤ p + 2 * r → H y < H x)
    (hlh : ∀ x, p < x → x ≤ p + 2 * r → L x < H x) :
    Run (r * r) (pos n L H) (pos n (foldL p r r L H) (foldH p r r L H)) := by
  obtain ⟨c, hc, h⟩ := fold_run n p r L H hn hl hh hlh r le_rfl
  have e : 2 * r * r = r * r + r * r := by ring
  have : c = r * r := by omega
  exact this ▸ h

/-- Iterated folding of a block of `2 ^ j` piles (stage (C) of the construction). -/
theorem tower (n σ : ℕ) : ∀ (j s p : ℕ) (L H : ℕ → ℕ), s = 2 ^ j → p + s < n →
    (∀ x y, p < x → x < y → y ≤ p + s → L y < L x) →
    (∀ x y, p < x → x < y → y ≤ p + s → H y < H x) →
    (∀ x, p < x → x ≤ p + s → L x < H x) →
    (∀ x y, p < x → x ≤ p + s → p < y → y ≤ p + s → x + y = 2 * p + s + 1 → L x + L y = σ) →
    (∀ x y, p < x → x ≤ p + s → p < y → y ≤ p + s → x + y = 2 * p + s + 2 → H x + H y = σ) →
    ∃ (c : ℕ) (L' H' : ℕ → ℕ), 3 * c + 1 = s * s ∧ Run c (pos n L H) (pos n L' H') ∧
      (∀ x, ¬ (p < x ∧ x ≤ p + s) → L' x = L x ∧ H' x = H x) ∧
      (∀ x, p < x → x < p + s → L' x + H' x = σ) ∧
      H' (p + s) = H (p + 1) ∧ 2 * L' (p + s) = σ := by
  intro j
  induction j with
  | zero =>
    intro s p L H hs hn hl hh hlh h3 h4
    have hs1 : s = 1 := by simpa using hs
    subst hs1
    refine ⟨0, L, H, by simp, Run.refl _, fun x _ => ⟨rfl, rfl⟩, ?_, rfl, ?_⟩
    · intro x h1 h2; omega
    · have := h3 (p + 1) (p + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      omega
  | succ j ih =>
    intro s p L H hs hn hl hh hlh h3 h4
    obtain ⟨r, hr, hsr⟩ : ∃ r, r = 2 ^ j ∧ s = 2 * r := ⟨2 ^ j, rfl, by rw [hs, pow_succ]; ring⟩
    subst hsr
    have hfold := fold_full n p r L H hn hl hh hlh
    have fL1 : ∀ x, p < x → x ≤ p + r → foldL p r r L H x = L (2 * p + 2 * r + 1 - x) := by
      intro x h1 h2
      unfold foldL
      rw [if_pos (by omega)]
    have fH1 : ∀ x, p < x → x ≤ p + r → foldH p r r L H x = L x := by
      intro x h1 h2
      unfold foldH
      rw [if_pos (by omega)]
    have fL2 : ∀ x, p + r < x → x ≤ p + 2 * r → foldL p r r L H x = H (2 * x - p - 2 * r) := by
      intro x h1 h2
      unfold foldL
      rw [if_neg (by omega), if_pos (by omega)]
    have fH2 : ∀ x, p + r < x → x ≤ p + 2 * r →
        foldH p r r L H x = H (2 * x - p - 2 * r - 1) := by
      intro x h1 h2
      unfold foldH
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    have fout : ∀ x, ¬ (p < x ∧ x ≤ p + 2 * r) →
        foldL p r r L H x = L x ∧ foldH p r r L H x = H x := by
      intro x h
      constructor
      · unfold foldL
        rw [if_neg (by omega), if_neg (by omega)]
      · unfold foldH
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    have hr1 : 1 ≤ r := by rw [hr]; exact Nat.one_le_two_pow
    have hl' : ∀ x y, p + r < x → x < y → y ≤ p + r + r →
        foldL p r r L H y < foldL p r r L H x := by
      intro x y h1 h2 h3'
      rw [fL2 x (by omega) (by omega), fL2 y (by omega) (by omega)]
      exact hh _ _ (by omega) (by omega) (by omega)
    have hh' : ∀ x y, p + r < x → x < y → y ≤ p + r + r →
        foldH p r r L H y < foldH p r r L H x := by
      intro x y h1 h2 h3'
      rw [fH2 x (by omega) (by omega), fH2 y (by omega) (by omega)]
      exact hh _ _ (by omega) (by omega) (by omega)
    have hlh' : ∀ x, p + r < x → x ≤ p + r + r → foldL p r r L H x < foldH p r r L H x := by
      intro x h1 h2
      rw [fL2 x (by omega) (by omega), fH2 x (by omega) (by omega)]
      exact hh _ _ (by omega) (by omega) (by omega)
    have h3' : ∀ x y, p + r < x → x ≤ p + r + r → p + r < y → y ≤ p + r + r →
        x + y = 2 * (p + r) + r + 1 → foldL p r r L H x + foldL p r r L H y = σ := by
      intro x y h1 h2 h1' h2' hxy
      rw [fL2 x (by omega) (by omega), fL2 y (by omega) (by omega)]
      exact h4 _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    have h4' : ∀ x y, p + r < x → x ≤ p + r + r → p + r < y → y ≤ p + r + r →
        x + y = 2 * (p + r) + r + 2 → foldH p r r L H x + foldH p r r L H y = σ := by
      intro x y h1 h2 h1' h2' hxy
      rw [fH2 x (by omega) (by omega), fH2 y (by omega) (by omega)]
      exact h4 _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    obtain ⟨c, L', H', hc, hrun, hframe, hsum, hH, hL⟩ :=
      ih r (p + r) (foldL p r r L H) (foldH p r r L H) hr (by omega) hl' hh' hlh' h3' h4'
    refine ⟨r * r + c, L', H', ?_, Run.trans hfold hrun, ?_, ?_, ?_, ?_⟩
    · have e : 2 * r * (2 * r) = 3 * (r * r) + r * r := by ring
      omega
    · intro x hx
      have h1 := hframe x (by omega)
      have h2 := fout x hx
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    · intro x h1 h2
      by_cases hx : x ≤ p + r
      · have h1' := hframe x (by omega)
        rw [h1'.1, h1'.2, fL1 x h1 hx, fH1 x h1 hx]
        exact h3 _ x (by omega) (by omega) h1 (by omega) (by omega)
      · exact hsum x (by omega) (by omega)
    · have e : p + 2 * r = p + r + r := by omega
      rw [e, hH, fH2 _ (by omega) (by omega)]
      congr 1
      omega
    · have e : p + 2 * r = p + r + r := by omega
      rw [e]
      exact hL

end T12
end Strehler2026

namespace Strehler2026
namespace T12

/-! ### Stage (A): the opening waves -/

/-- Cards of the start position for `n = 2N + 1`. -/
def SL (N x : ℕ) : ℕ := 2 * N + 1 - x

def EL (N s x : ℕ) : ℕ := if x ≤ s then 2 * N - 2 * x else 2 * N + 1 - x

def EH (N s x : ℕ) : ℕ :=
  if x ≤ s then 2 * N + 1 - 2 * x else if x ≤ 2 * s + 1 then 2 * N + x - 2 * s else 2 * N + 1 - x

def OL (N s x : ℕ) : ℕ :=
  if x < s then 2 * N - 2 * x else if x = s then 2 * N + 1 - 2 * s else 2 * N + 1 - x

def OH (N s x : ℕ) : ℕ :=
  if x < s then 2 * N + 1 - 2 * x else if x = s then 2 * N + 1 - s
  else if x ≤ 2 * s then 2 * N + 1 + x - 2 * s else 2 * N + 1 - x

theorem start_eq (N : ℕ) : start (2 * N + 1) = pos (2 * N + 1) (SL N) (SL N) := rfl

theorem stageA0 (N : ℕ) (hN : 1 ≤ N) :
    Run 1 (pos (2 * N + 1) (SL N) (SL N)) (pos (2 * N + 1) (EL N 0) (EH N 0)) := by
  have h := wave_run (2 * N + 1) 0 1 (SL N) (SL N) (EL N 0) (EH N 0) (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h
  · intro x h1 h2; simp only [SL]; omega
  · intro x h1 h2; simp only [SL]; omega
  · intro x h1 h2; simp only [SL]; omega
  · intro x h1 h2; simp only [SL]; omega
  · simp only [SL]; omega
  · simp only [SL]; omega
  · intro x hx; simp only [EL, waveL, SL]; split_ifs <;> omega
  · intro x hx; simp only [EH, waveH, SL]; split_ifs <;> omega

theorem stepEO (N s : ℕ) (hs : s + 2 ≤ N) :
    Run (s + 1) (pos (2 * N + 1) (EL N s) (EH N s)) (pos (2 * N + 1) (OL N (s + 1)) (OH N (s + 1))) := by
  have h := wave_run (2 * N + 1) (s + 1) (2 * s + 2) (EL N s) (EH N s) (OL N (s + 1)) (OH N (s + 1))
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.cast (by omega)
  · intro x h1 h2; simp only [EL, EH]; split_ifs <;> omega
  · intro x h1 h2; simp only [EL, EH]; split_ifs <;> omega
  · intro x h1 h2; simp only [EL, EH]; split_ifs <;> omega
  · intro x h1 h2; simp only [EL, EH]; split_ifs <;> omega
  · simp only [EL, EH]; split_ifs <;> omega
  · simp only [EL, EH]; split_ifs <;> omega
  · intro x hx; simp only [OL, waveL, EL, EH]; split_ifs <;> omega
  · intro x hx; simp only [OH, waveH, EL, EH]; split_ifs <;> omega

theorem stepOE (N s : ℕ) (hs : s + 2 ≤ N) (hs1 : 1 ≤ s) :
    Run (s + 1) (pos (2 * N + 1) (OL N s) (OH N s)) (pos (2 * N + 1) (EL N s) (EH N s)) := by
  have h := wave_run (2 * N + 1) s (2 * s + 1) (OL N s) (OH N s) (EL N s) (EH N s)
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h.cast (by omega)
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · simp only [OL, OH]; split_ifs <;> omega
  · simp only [OL, OH]; split_ifs <;> omega
  · intro x hx; simp only [EL, waveL, OL, OH]; split_ifs <;> omega
  · intro x hx; simp only [EH, waveH, OL, OH]; split_ifs <;> omega

theorem stageA (N : ℕ) : ∀ s, s + 2 ≤ N →
    Run ((s + 1) * (s + 1)) (pos (2 * N + 1) (SL N) (SL N)) (pos (2 * N + 1) (EL N s) (EH N s)) := by
  intro s
  induction s with
  | zero => intro h; exact (stageA0 N (by omega)).cast (by norm_num)
  | succ s ih =>
    intro h
    exact (Run.trans (Run.trans (ih (by omega)) (stepEO N s (by omega)))
      (stepOE N (s + 1) h (by omega))).cast (by ring)

/-! ### Stage (A'): the long wave `W(1 ← n-1)` -/

def P1L (N x : ℕ) : ℕ :=
  if x = 0 then 2 else if x < N - 1 then 2 * N - 2 * x else if x = N - 1 then 3 else 2 * N + 1 - x

def P1H (N x : ℕ) : ℕ :=
  if x = 0 then 2 * N else if x < N then 2 * N + 3 - 2 * x
  else if x ≤ 2 * N - 1 then x + 2 else 2 * N + 1 - x

theorem stageA1 (N : ℕ) (hN : 2 ≤ N) :
    Run (2 * N - 1) (pos (2 * N + 1) (OL N (N - 1)) (OH N (N - 1)))
      (pos (2 * N + 1) (P1L N) (P1H N)) := by
  have h := wave_run (2 * N + 1) 0 (2 * N - 1) (OL N (N - 1)) (OH N (N - 1)) (P1L N) (P1H N)
    (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact h
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · intro x h1 h2; simp only [OL, OH]; split_ifs <;> omega
  · simp only [OL, OH]; split_ifs <;> omega
  · simp only [OL, OH]; split_ifs <;> omega
  · intro x hx; simp only [P1L, waveL, OL, OH]; split_ifs <;> omega
  · intro x hx; simp only [P1H, waveH, OL, OH]; split_ifs <;> omega

/-! ### Stage (B): the first fold -/

def P2L (K x : ℕ) : ℕ :=
  if x < K then 2 * x + 2 else if x < 2 * K then 8 * K - 4 * x - 1 else 4 * K + 1 - x

def P2H (K x : ℕ) : ℕ :=
  if x < K then 4 * K - 2 * x else if x < 2 * K then 8 * K - 4 * x + 1
  else if x ≤ 4 * K - 1 then x + 2 else 4 * K + 1 - x

theorem P2L_fold (K : ℕ) (hK : 1 ≤ K) (x : ℕ) (hx : x < 4 * K + 1) :
    P2L K x = foldL 0 (K - 1) (K - 1) (P1L (2 * K)) (P1H (2 * K)) x := by
  simp only [foldL, P1L, P1H, P2L]; split_ifs <;> omega

theorem P2H_fold (K : ℕ) (hK : 1 ≤ K) (x : ℕ) (hx : x < 4 * K + 1) :
    P2H K x = foldH 0 (K - 1) (K - 1) (P1L (2 * K)) (P1H (2 * K)) x := by
  unfold foldH
  by_cases hA : 0 < x ∧ x ≤ 0 + (K - 1)
  · rw [if_pos hA]
    simp only [P1L, P2H]; split_ifs <;> omega
  · rw [if_neg hA, if_neg (by omega)]
    by_cases hC : 0 + 2 * (K - 1) - (K - 1) < x ∧ x ≤ 0 + 2 * (K - 1)
    · rw [if_pos hC]
      simp only [P1H, P2H]; split_ifs <;> omega
    · rw [if_neg hC]
      simp only [P1H, P2H]; split_ifs <;> omega

theorem P1_hl (K : ℕ) (hK : 1 ≤ K) : ∀ x y, 0 < x → x < y → y ≤ 0 + 2 * (K - 1) →
    P1L (2 * K) y < P1L (2 * K) x := by
  intro x y h1 h2 h3; simp only [P1L]; split_ifs <;> omega

theorem P1_hh (K : ℕ) (hK : 1 ≤ K) : ∀ x y, 0 < x → x < y → y ≤ 0 + 2 * (K - 1) →
    P1H (2 * K) y < P1H (2 * K) x := by
  intro x y h1 h2 h3; simp only [P1H]; split_ifs <;> omega

theorem P1_hlh (K : ℕ) (hK : 1 ≤ K) : ∀ x, 0 < x → x ≤ 0 + 2 * (K - 1) →
    P1L (2 * K) x < P1H (2 * K) x := by
  intro x h1 h2; simp only [P1L, P1H]; split_ifs <;> omega

theorem stageB (K : ℕ) (hK : 1 ≤ K) :
    Run ((K - 1) * (K - 1)) (pos (4 * K + 1) (P1L (2 * K)) (P1H (2 * K)))
      (pos (4 * K + 1) (P2L K) (P2H K)) := by
  have h := fold_full (4 * K + 1) 0 (K - 1) (P1L (2 * K)) (P1H (2 * K)) (by omega)
    (P1_hl K hK) (P1_hh K hK) (P1_hlh K hK)
  rw [pos_congr (fun x hx => ⟨P2L_fold K hK x hx, P2H_fold K hK x hx⟩)]
  exact h

end T12
end Strehler2026

namespace Strehler2026
namespace T12

theorem move_at (n j : ℕ) (L H L' H' : ℕ → ℕ) (hj : j + 1 < n) (x y z w : ℕ) (hxy : x ≠ y)
    (e1 : ({L j, H j} : Multiset ℕ) = {x, z})
    (e2 : ({L (j + 1), H (j + 1)} : Multiset ℕ) = {y, w})
    (e3 : ({L' j, H' j} : Multiset ℕ) = {y, z})
    (e4 : ({L' (j + 1), H' (j + 1)} : Multiset ℕ) = {x, w})
    (e5 : ∀ i, i < n → i ≠ j → i ≠ j + 1 → L' i = L i ∧ H' i = H i) :
    IsMove (pos n L H) (pos n L' H') := by
  refine ⟨pos j L H, (List.range (n - j - 2)).map
      (fun i => ({L (j + 2 + i), H (j + 2 + i)} : Multiset ℕ)), x, y, z, w, hxy, ?_, ?_⟩
  · rw [pos_split n j L H hj, e1, e2]
  · rw [pos_split n j L' H' hj, e3, e4]
    have hpre : pos j L' H' = pos j L H :=
      pos_congr (fun i hi => e5 i (by omega) (by omega) (by omega))
    have hpost : (List.range (n - j - 2)).map
        (fun i => ({L' (j + 2 + i), H' (j + 2 + i)} : Multiset ℕ)) =
        (List.range (n - j - 2)).map
        (fun i => ({L (j + 2 + i), H (j + 2 + i)} : Multiset ℕ)) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      rw [(e5 (j + 2 + i) (by omega) (by omega) (by omega)).1,
        (e5 (j + 2 + i) (by omega) (by omega) (by omega)).2]
    rw [hpre, hpost]

theorem sigma_pos (n : ℕ) (L H : ℕ → ℕ) :
    sigma n (pos n L H) = pos n (fun x => n + 1 - H x) (fun x => n + 1 - L x) := by
  unfold sigma pos
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  show Multiset.map (fun v => n + 1 - v) {L i, H i} = {n + 1 - H i, n + 1 - L i}
  rw [Multiset.pair_comm (n + 1 - H i)]
  rfl

theorem isMove_of_std {j : ℕ} {p q : Position} (h : IsStdMoveAt j p q) : IsMove p q := by
  obtain ⟨pre, post, l, h, l', h', -, -, -, hlt, rfl, rfl⟩ := h
  refine ⟨pre, post, h, l', l, h', by omega, ?_, ?_⟩
  · rw [Multiset.pair_comm h l]
  · rw [Multiset.pair_comm h h']

theorem std_of_mono {j : ℕ} {p q : Position} (h : IsMonoStdMoveAt j p q) : IsStdMoveAt j p q := by
  obtain ⟨pre, post, l, h, l', h', h1, h2, h3, h4, -, -, h5, h6⟩ := h
  exact ⟨pre, post, l, h, l', h', h1, h2, h3, h4, h5, h6⟩

theorem reach_of_std {js : List ℕ} {p q : Position} (h : StdRun js p q) :
    ReachIn js.length p q := by
  induction h with
  | nil p => exact ReachIn.refl p
  | cons hm _ ih => exact ReachIn.step (isMove_of_std hm) ih

theorem reach_of_mono {js : List ℕ} {p q : Position} (h : MonoStdRun js p q) :
    ReachIn js.length p q := by
  induction h with
  | nil p => exact ReachIn.refl p
  | cons hm _ ih => exact ReachIn.step (isMove_of_std (std_of_mono hm)) ih

theorem reach_trans {k l : ℕ} {p q r : Position} (h1 : ReachIn k p q) (h2 : ReachIn l q r) :
    ReachIn (k + l) p r := by
  induction h1 with
  | refl p => simpa using h2
  | @step k p q r' hm _ ih =>
    have h := ReachIn.step hm (ih h2)
    have e : k + 1 + l = k + l + 1 := by omega
    rw [e]
    exact h

theorem P2_hl (K : ℕ) : ∀ x y, K - 1 < x → x < y → y ≤ K - 1 + K → P2L K y < P2L K x := by
  intro x y h1 h2 h3; simp only [P2L]; split_ifs <;> omega

theorem P2_hh (K : ℕ) : ∀ x y, K - 1 < x → x < y → y ≤ K - 1 + K → P2H K y < P2H K x := by
  intro x y h1 h2 h3; simp only [P2H]; split_ifs <;> omega

theorem P2_hlh (K : ℕ) : ∀ x, K - 1 < x → x ≤ K - 1 + K → P2L K x < P2H K x := by
  intro x h1 h2; simp only [P2L, P2H]; split_ifs <;> omega

theorem P2_h3 (K : ℕ) : ∀ x y, K - 1 < x → x ≤ K - 1 + K → K - 1 < y → y ≤ K - 1 + K →
    x + y = 2 * (K - 1) + K + 1 → P2L K x + P2L K y = 4 * K + 2 := by
  intro x y h1 h2 h1' h2' hxy; simp only [P2L]; split_ifs <;> omega

theorem P2_h4 (K : ℕ) : ∀ x y, K - 1 < x → x ≤ K - 1 + K → K - 1 < y → y ≤ K - 1 + K →
    x + y = 2 * (K - 1) + K + 2 → P2H K x + P2H K y = 4 * K + 2 := by
  intro x y h1 h2 h1' h2' hxy; simp only [P2H]; split_ifs <;> omega

/-- Stage (C): the position after the iterated folds. -/
theorem stageC (j K : ℕ) (hK : K = 2 ^ j) :
    ∃ (c : ℕ) (L' H' : ℕ → ℕ), 3 * c + 1 = K * K ∧
      Run c (pos (4 * K + 1) (P2L K) (P2H K)) (pos (4 * K + 1) L' H') ∧
      (∀ x, 2 * K ≤ x → L' x = 4 * K + 1 - x) ∧
      (∀ x, 2 * K ≤ x → x ≤ 4 * K - 1 → H' x = x + 2) ∧
      H' (4 * K) = 1 ∧
      (∀ x, x < K → L' x = 2 * x + 2) ∧
      (∀ x, x < K → H' x = 4 * K - 2 * x) ∧
      (∀ x, K - 1 < x → x < 2 * K - 1 → L' x + H' x = 4 * K + 2) ∧
      H' (2 * K - 1) = 4 * K + 1 ∧ 2 * L' (2 * K - 1) = 4 * K + 2 := by
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_two_pow
  obtain ⟨c, L', H', hc, hC, hframe, hsum, hH, hL⟩ :=
    tower (4 * K + 1) (4 * K + 2) j K (K - 1) (P2L K) (P2H K) hK (by omega)
      (P2_hl K) (P2_hh K) (P2_hlh K) (P2_h3 K) (P2_h4 K)
  have e2 : K - 1 + K = 2 * K - 1 := by omega
  have e3 : K - 1 + 1 = K := by omega
  rw [e2] at hframe hsum hH hL
  rw [e3] at hH
  refine ⟨c, L', H', hc, hC, ?_, ?_, ?_, ?_, ?_, hsum, ?_, hL⟩
  · intro x hx; rw [(hframe x (by omega)).1]; simp only [P2L]; split_ifs <;> omega
  · intro x hx hx'; rw [(hframe x (by omega)).2]; simp only [P2H]; split_ifs <;> omega
  · rw [(hframe (4 * K) (by omega)).2]; simp only [P2H]; split_ifs <;> omega
  · intro x hx; rw [(hframe x (by omega)).1]; simp only [P2L]; split_ifs <;> omega
  · intro x hx; rw [(hframe x (by omega)).2]; simp only [P2H]; split_ifs <;> omega
  · rw [hH]; simp only [P2H]; split_ifs <;> omega

/-- Stage (D) and the description of the middle position. -/
theorem stageD (K : ℕ) (hK1 : 1 ≤ K) (L' H' : ℕ → ℕ)
    (hLr : ∀ x, 2 * K ≤ x → L' x = 4 * K + 1 - x)
    (hHr : ∀ x, 2 * K ≤ x → x ≤ 4 * K - 1 → H' x = x + 2)
    (hH4 : H' (4 * K) = 1)
    (hLl : ∀ x, x < K → L' x = 2 * x + 2)
    (hHl : ∀ x, x < K → H' x = 4 * K - 2 * x)
    (hsum : ∀ x, K - 1 < x → x < 2 * K - 1 → L' x + H' x = 4 * K + 2)
    (hH' : H' (2 * K - 1) = 4 * K + 1) (hL : 2 * L' (2 * K - 1) = 4 * K + 2) :
    ∃ ML MH : ℕ → ℕ,
      Run (2 * K) (pos (4 * K + 1) L' H') (pos (4 * K + 1) ML MH) ∧
      (∀ x, x < 4 * K + 1 → x ≠ 2 * K - 1 → x ≠ 2 * K → ML x + MH x = 4 * K + 2) ∧
      ML (2 * K - 1) = 2 * K + 1 ∧ MH (2 * K - 1) = 4 * K + 1 ∧
      ML (2 * K) = 1 ∧ MH (2 * K) = 2 * K + 1 := by
  refine ⟨waveL (2 * K) (4 * K) L' H', waveH (2 * K) (4 * K) L' H', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := wave_run (4 * K + 1) (2 * K) (4 * K) L' H' (waveL (2 * K) (4 * K) L' H')
      (waveH (2 * K) (4 * K) L' H') (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_
      (fun _ _ => rfl) (fun _ _ => rfl)
    · exact h.cast (by omega)
    · intro x h1 h2; rw [hLr (4 * K) (by omega), hLr x h1]; omega
    · intro x h1 h2; rw [hLr x h1, hHr x h1 (by omega)]; omega
    · intro x h1 h2; rw [hLr (4 * K) (by omega), hHr x h1 (by omega)]; omega
    · intro x h1 h2; rw [hLr (x + 1) (by omega), hHr x h1 (by omega)]; omega
    · rw [hLr (4 * K) (by omega), hH4]; omega
    · rw [hH4, hHr (4 * K - 1) (by omega) (by omega)]; omega
  · intro x hx h1 h2
    unfold waveL waveH
    rw [if_neg h2, if_neg h2]
    by_cases hx1 : x < 2 * K
    · rw [if_neg (by omega), if_neg (by omega)]
      by_cases hx2 : x < K
      · rw [hLl x hx2, hHl x hx2]; omega
      · exact hsum x (by omega) (by omega)
    · by_cases hx3 : x = 4 * K
      · rw [if_pos hx3, if_pos (by omega), hH4, hx3, hHr (4 * K - 1) (by omega) (by omega)]
        omega
      · rw [if_neg hx3, if_pos (by omega), hLr x (by omega),
          hHr (x - 1) (by omega) (by omega)]
        omega
  · unfold waveL
    rw [if_neg (by omega), if_neg (by omega)]
    omega
  · unfold waveH
    rw [if_neg (by omega), if_neg (by omega)]
    exact hH'
  · unfold waveL
    rw [if_pos rfl, hLr (4 * K) (by omega)]
    omega
  · unfold waveH
    rw [if_pos rfl, hLr (2 * K) (by omega)]
    omega

/-- The middle move: it maps the middle position `M` to `σ M`. -/
theorem middle (K : ℕ) (hK1 : 1 ≤ K) (ML MH : ℕ → ℕ)
    (hM1 : ∀ x, x < 4 * K + 1 → x ≠ 2 * K - 1 → x ≠ 2 * K → ML x + MH x = 4 * K + 2)
    (hM2a : ML (2 * K - 1) = 2 * K + 1) (hM2b : MH (2 * K - 1) = 4 * K + 1)
    (hM3a : ML (2 * K) = 1) (hM3b : MH (2 * K) = 2 * K + 1) :
    IsMove (pos (4 * K + 1) ML MH)
      (pos (4 * K + 1) (fun x => 4 * K + 1 + 1 - MH x) (fun x => 4 * K + 1 + 1 - ML x)) := by
  have e : 2 * K - 1 + 1 = 2 * K := by omega
  have a1 : 4 * K + 1 + 1 - (4 * K + 1) = 1 := by omega
  have a2 : 4 * K + 1 + 1 - (2 * K + 1) = 2 * K + 1 := by omega
  have a3 : 4 * K + 1 + 1 - 1 = 4 * K + 1 := by omega
  apply move_at (4 * K + 1) (2 * K - 1) ML MH _ _ (by omega) (4 * K + 1) 1 (2 * K + 1) (2 * K + 1)
    (by omega)
  · rw [hM2a, hM2b, Multiset.pair_comm]
  · rw [e, hM3a, hM3b]
  · rw [hM2a, hM2b, a1, a2]
  · rw [e, hM3a, hM3b, a2, a3, Multiset.pair_comm]
  · intro i hi h1 h2
    have := hM1 i hi h1 (by omega)
    constructor <;> omega

theorem count_arith (K c : ℕ) (hK1 : 1 ≤ K) (hc : 3 * c + 1 = K * K) :
    3 * ((2 * K - 1) * (2 * K - 1) + (2 * K - 1) + (2 * (2 * K) - 1) + (K - 1) * (K - 1) + c +
      2 * K + ((2 * K - 1) * (2 * K - 1) + (2 * K - 1) + (2 * (2 * K) - 1) + (K - 1) * (K - 1) +
      c + 2 * K + 1)) = (4 * K + 1) * (8 * K + 1) := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have b1 : 2 * (K' + 1) - 1 = 2 * K' + 1 := by omega
  have b2 : 2 * (2 * (K' + 1)) - 1 = 4 * K' + 3 := by omega
  have b3 : K' + 1 - 1 = K' := by omega
  rw [b1, b2, b3]
  nlinarith [hc]

theorem start_bounded (n : ℕ) : ∀ A ∈ start n, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n := by
  intro A hA v hv
  unfold start at hA
  rw [List.mem_map] at hA
  obtain ⟨i, hi, rfl⟩ := hA
  rw [List.mem_range] at hi
  simp at hv
  omega

/-- The first half `H` of the solution: from the start to the middle position. -/
theorem first_half (j K : ℕ) (hK : K = 2 ^ j) :
    ∃ (c : ℕ) (ML MH : ℕ → ℕ), 3 * c + 1 = K * K ∧
      Run ((2 * K - 1) * (2 * K - 1) + (2 * K - 1) + (2 * (2 * K) - 1) + (K - 1) * (K - 1) + c +
        2 * K) (start (4 * K + 1)) (pos (4 * K + 1) ML MH) ∧
      (∀ x, x < 4 * K + 1 → x ≠ 2 * K - 1 → x ≠ 2 * K → ML x + MH x = 4 * K + 2) ∧
      ML (2 * K - 1) = 2 * K + 1 ∧ MH (2 * K - 1) = 4 * K + 1 ∧
      ML (2 * K) = 1 ∧ MH (2 * K) = 2 * K + 1 := by
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_two_pow
  have hn : 2 * (2 * K) + 1 = 4 * K + 1 := by omega
  have hA := stageA (2 * K) (2 * K - 2) (by omega)
  have hA' := stepEO (2 * K) (2 * K - 2) (by omega)
  have e1 : 2 * K - 2 + 1 = 2 * K - 1 := by omega
  rw [e1] at hA hA'
  have hA1 := stageA1 (2 * K) (by omega)
  have hB := stageB K hK1
  have hs := start_eq (2 * K)
  rw [hn] at hA hA' hA1 hs
  obtain ⟨c, L', H', hc, hC, hLr, hHr, hH4, hLl, hHl, hsum, hH', hL⟩ := stageC j K hK
  obtain ⟨ML, MH, hD, hM⟩ := stageD K hK1 L' H' hLr hHr hH4 hLl hHl hsum hH' hL
  refine ⟨c, ML, MH, hc, ?_, hM⟩
  rw [hs]
  exact Run.trans (Run.trans (Run.trans (Run.trans (Run.trans hA hA') hA1) hB) hC) hD

theorem reach_main (j K : ℕ) (hK : K = 2 ^ j) :
    ∃ k, 3 * k = (4 * K + 1) * (8 * K + 1) ∧
      ReachIn k (start (4 * K + 1)) (goal (4 * K + 1)) := by
  have hK1 : 1 ≤ K := by rw [hK]; exact Nat.one_le_two_pow
  obtain ⟨c, ML, MH, hc, ⟨js, hjs, hmono⟩, hM1, hM2a, hM2b, hM3a, hM3b⟩ := first_half j K hK
  have hmove := middle K hK1 ML MH hM1 hM2a hM2b hM3a hM3b
  have hrev := time_reversal (4 * K + 1) js (start (4 * K + 1)) (pos (4 * K + 1) ML MH)
    (start_bounded (4 * K + 1)) hmono
  rw [(sigma_start_goal (4 * K + 1)).1, sigma_pos] at hrev
  have hreach := reach_trans (reach_of_mono hmono) (ReachIn.step hmove (reach_of_std hrev))
  refine ⟨js.length + (js.reverse.length + 1), ?_, hreach⟩
  rw [List.length_reverse, hjs]
  exact count_arith K c hK1 hc

end T12
end Strehler2026

theorem solution (m : ℕ) (hm : 1 ≤ m) :
    3 * Strehler2026.a (2 ^ m + 1) = (2 ^ m + 1) * (2 * (2 ^ m + 1) - 1) := by
  rcases Nat.lt_or_ge m 2 with h | h
  · have h1 : m = 1 := by omega
    subst h1
    have h3 := Strehler2026.values_small.2.1
    norm_num
    rw [h3]
  · obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
    obtain ⟨k, hk, hreach⟩ := Strehler2026.T12.reach_main j (2 ^ j) rfl
    have e : 2 ^ (j + 2) + 1 = 4 * 2 ^ j + 1 := by rw [pow_add]; ring
    rw [e]
    have hle : Strehler2026.a (4 * 2 ^ j + 1) ≤ k := Nat.sInf_le hreach
    have hmem : Strehler2026.ReachIn (Strehler2026.a (4 * 2 ^ j + 1))
        (Strehler2026.start (4 * 2 ^ j + 1)) (Strehler2026.goal (4 * 2 ^ j + 1)) :=
      Nat.sInf_mem (s := {k | Strehler2026.ReachIn k (Strehler2026.start (4 * 2 ^ j + 1))
        (Strehler2026.goal (4 * 2 ^ j + 1))}) ⟨k, hreach⟩
    have hp : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hlb := Strehler2026.lower_bound (4 * 2 ^ j + 1) _ (by omega) hmem
    have e2 : 2 * (4 * 2 ^ j + 1) - 1 = 8 * 2 ^ j + 1 := by omega
    rw [e2] at hlb ⊢
    generalize (4 * 2 ^ j + 1) * (8 * 2 ^ j + 1) = P at hk hlb ⊢
    omega
