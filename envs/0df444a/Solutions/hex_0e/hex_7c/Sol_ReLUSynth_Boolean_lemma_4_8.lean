-- Prove2me | solution 1 for ReLUSynth.Boolean.lemma_4_8
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:55:46.862814+00:00
-- url     : https://prove2.me/submissions/12a2a1cb-b9ca-4d0c-9ed1-cb4f5bbb090e

import Mathlib
import Definitions.hex_cf.hex_61.Def_ReLUSynth_Boolean_Calibrated

open ReLUSynth.Boolean

namespace L48

structure Facts (c : CalibData) : Prop where
  w_pos : 0 < c.w
  w_le : c.w ≤ 1
  F_ge : (2 : ℚ) ≤ c.F
  Q_ge : (33 : ℚ) ≤ c.Q
  r_ge : 6 ≤ c.r
  two_r : (2 : ℚ) ^ c.r = c.Q + 1
  TQ : (c.T : ℚ) + 1 ≤ c.Q
  βT : ∀ j, (1 : ℚ) ≤ c.β j ∧ (c.β j : ℚ) + 1 ≤ c.T
  P_eq : (c.P : ℚ) = c.F * c.Q
  T_pos : (1 : ℚ) ≤ c.T

theorem facts (c : CalibData) (hc : c.Valid) : Facts c := by
  obtain ⟨hqp, hq5, hβ, hTq, hpn, hrp, hqr, hQ, hFe, hF1, hF2, hMe, hM1, hM2⟩ := hc
  have hM : 1 ≤ c.M := by nlinarith
  have hX : 2 ≤ c.T + ∑ j, c.β j + 2 := by omega
  have hX2 := Nat.mul_le_mul hX hX
  have hsq : (c.T + ∑ j, c.β j + 2) ^ 2 = (c.T + ∑ j, c.β j + 2) * (c.T + ∑ j, c.β j + 2) := sq _
  have hle := Nat.le_mul_self (c.T + ∑ j, c.β j + 2)
  rw [hsq] at hQ
  generalize (c.T + ∑ j, c.β j + 2) * (c.T + ∑ j, c.β j + 2) = Y at hQ hle hX2
  have hQ' : c.T + 2 ≤ c.Q := by omega
  have hQ33 : 33 ≤ c.Q := by omega
  have hr6 : 6 ≤ c.r := by omega
  have h2r : 2 ^ c.r = c.Q + 1 := by
    unfold CalibData.Q at *; have := Nat.one_le_two_pow (n := c.r); omega
  have hF : 2 ≤ c.F := by nlinarith
  have hT1 : 1 ≤ c.T := by
    have := (hβ ⟨0, by omega⟩).2.1; omega
  refine ⟨?_, ?_, ?_, ?_, hr6, ?_, ?_, ?_, ?_, by exact_mod_cast hT1⟩
  · unfold CalibData.w; positivity
  · unfold CalibData.w
    rw [div_le_one (by exact_mod_cast (by omega : 0 < c.M))]; exact_mod_cast hM
  · exact_mod_cast hF
  · exact_mod_cast hQ33
  · exact_mod_cast h2r
  · exact_mod_cast (by omega : c.T + 1 ≤ c.Q)
  · intro j; obtain ⟨a, b, -, -⟩ := hβ j
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  · unfold CalibData.P; push_cast; ring

theorem base_pos (c : CalibData) (h : Facts c) (t : Coord c) : 0 < c.baseline t := by
  have := h.w_pos; have := h.w_le; have := h.F_ge; have := h.Q_ge; have := h.TQ
  cases t with
  | source j => have := (h.βT j).1; simp only [CalibData.baseline]; positivity
  | anchor _ => simp only [CalibData.baseline]; nlinarith
  | query b i γ => simp only [CalibData.baseline]; positivity
  | control => simp only [CalibData.baseline]; rw [h.P_eq]; nlinarith

theorem pow_le_half (c : CalibData) (h : Facts c) (i : Fin c.r) : 2 * (2 : ℚ) ^ i.val ≤ c.Q + 1 := by
  rw [← h.two_r]
  have : i.val + 1 ≤ c.r := i.isLt
  calc 2 * (2:ℚ) ^ i.val = 2 ^ (i.val + 1) := by ring
    _ ≤ 2 ^ c.r := pow_le_pow_right₀ (by norm_num) this

theorem base_lt (c : CalibData) (h : Facts c) (t : Coord c) : c.baseline t < (c.P : ℚ) - c.w := by
  have := h.w_pos; have := h.w_le; have := h.F_ge; have := h.Q_ge; have := h.TQ; have := h.T_pos
  cases t with
  | source j => have := (h.βT j); simp only [CalibData.baseline]; rw [h.P_eq]; nlinarith
  | anchor _ => simp only [CalibData.baseline]; rw [h.P_eq]; nlinarith
  | query b i γ =>
    have := pow_le_half c h i
    simp only [CalibData.baseline]; rw [h.P_eq]; nlinarith
  | control => simp only [CalibData.baseline]; linarith

theorem base_ctrl (c : CalibData) (h : Facts c) (t : Coord c) (ht : t ≠ .control) :
    (c.P : ℚ) - c.w ≤ c.baseline .control + c.baseline t := by
  have := h.w_pos; have := h.w_le; have := h.F_ge; have := h.Q_ge; have := h.TQ
  cases t with
  | source j => have := (h.βT j); simp only [CalibData.baseline]; nlinarith
  | anchor _ => simp only [CalibData.baseline]; nlinarith
  | query b i γ => simp only [CalibData.baseline]; have : (0:ℚ) ≤ c.F * 2 ^ i.val := by positivity
                   linarith
  | control => exact absurd rfl ht

theorem base_top (c : CalibData) (h : Facts c) (b b' : Fin c.J) (γ γ' : Fin 3) :
    (c.P : ℚ) - c.w ≤ c.baseline (.query b ⟨c.r - 1, by have := h.r_ge; omega⟩ γ) +
      c.baseline (.query b' ⟨c.r - 1, by have := h.r_ge; omega⟩ γ') := by
  have := h.w_pos; have := h.F_ge
  have h2 : 2 * (2:ℚ) ^ (c.r - 1) = c.Q + 1 := by
    rw [← h.two_r]; have := h.r_ge
    calc 2 * (2:ℚ) ^ (c.r - 1) = 2 ^ (c.r - 1 + 1) := by ring
      _ = 2 ^ c.r := by congr 1; omega
  simp only [CalibData.baseline]; rw [h.P_eq]; nlinarith


variable (c : CalibData)

theorem score_ge (h : Facts c) (x : Coord c → Bool) (S : Finset (Coord c)) (hS : ∀ s ∈ S, x s = true) :
    ∑ s ∈ S, c.baseline s ≤ c.score x := by
  unfold CalibData.score
  calc ∑ s ∈ S, c.baseline s = ∑ s ∈ S, c.baseline s * (if x s then 1 else 0) := by
        apply Finset.sum_congr rfl; intro s hs; simp [hS s hs]
    _ ≤ ∑ s, c.baseline s * (if x s then 1 else 0) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        intro s _ _; have := base_pos c h s; split_ifs <;> linarith

theorem score_mono (h : Facts c) (x y : Coord c → Bool) (hxy : x ≤ y) : c.score x ≤ c.score y := by
  unfold CalibData.score
  apply Finset.sum_le_sum; intro s _
  have hb := base_pos c h s
  have := hxy s
  cases hx : x s <;> cases hy : y s
  · simp
  · simp; linarith
  · rw [hx, hy] at this; exact absurd (Bool.le_iff_imp.mp this rfl) (by simp)
  · simp

theorem score_single (t : Coord c) : c.score (fun s => decide (s = t)) = c.baseline t := by
  unfold CalibData.score; simp

theorem target_single (h : Facts c) (t : Coord c) : c.target (fun s => decide (s = t)) = false := by
  unfold CalibData.target; rw [score_single]; have := base_lt c h t; simp; linarith

theorem win_ctrl (h : Facts c) (x : Coord c → Bool) (t : Coord c) (ht : t ≠ .control)
    (hc1 : x .control = true) (ht1 : x t = true) : c.target x = true := by
  unfold CalibData.target
  have := score_ge c h x {Coord.control, t} (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> assumption)
  rw [Finset.sum_pair (Ne.symm ht)] at this
  have := base_ctrl c h t ht
  simp; linarith

def top (h : Facts c) : Fin c.r := ⟨c.r - 1, by have := h.r_ge; omega⟩
def b0 : Fin c.J := ⟨0, by unfold CalibData.J; omega⟩
def aa (h : Facts c) (k : Fin 3) : Coord c := .query (b0 c) (top c h) k

theorem win_top (h : Facts c) (x : Coord c → Bool) (i j : Fin 3) (hij : i ≠ j)
    (hi : x (aa c h i) = true) (hj : x (aa c h j) = true) : c.target x = true := by
  unfold CalibData.target
  have hne : aa c h i ≠ aa c h j := by simp [aa, hij]
  have := score_ge c h x {aa c h i, aa c h j}
    (by intro s hs; simp at hs; rcases hs with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hne] at this
  have h2 := base_top c h (b0 c) (b0 c) i j
  change _ ≤ c.baseline (aa c h i) + c.baseline (aa c h j) at h2
  simp; linarith

theorem lemma_4_8_core (hc : c.Valid) :
    Monotone c.target ∧
    (∀ t : Coord c, ∃ x : Coord c → Bool,
      c.target (Function.update x t false) ≠ c.target (Function.update x t true)) ∧
    c.target (fun _ => false) = false ∧
    (∀ t : Coord c, c.target (fun s => decide (s = t)) = false) ∧
    affineSpan ℝ {v : Coord c → ℝ | ∃ x : Coord c → Bool, v = boolVec x ∧ c.target x = true ∧
      ∃ t, x t = true ∧ c.target (Function.update x t false) = true} = ⊤ ∧
    ∃ (s t : Coord c) (x : Coord c → Bool), s ≠ t ∧
      mixedDiff (fun y => bitR (c.target y)) s t x = -1 := by
  have h := facts c hc
  have hne : ∀ k : Fin 3, aa c h k ≠ .control := by intro k; simp [aa]
  have ha01 : aa c h 0 ≠ aa c h 1 := by simp [aa]
  have ha02 : aa c h 0 ≠ aa c h 2 := by simp [aa]
  have ha12 : aa c h 1 ≠ aa c h 2 := by simp [aa]
  refine ⟨?_, ?_, ?_, target_single c h, ?_, ?_⟩
  · intro x y hxy
    unfold CalibData.target
    have := score_mono c h x y hxy
    by_cases hx : (c.P : ℚ) - c.w ≤ c.score x
    · have : (c.P : ℚ) - c.w ≤ c.score y := le_trans hx this
      simp [hx, this]
    · simp [hx]
  · intro t
    by_cases ht : t = .control
    · subst ht
      refine ⟨fun s => decide (s = aa c h 0), ?_⟩
      rw [Function.update_eq_self_iff.mpr (by simp [(hne 0).symm]), target_single c h,
        win_ctrl c h _ (aa c h 0) (hne 0) (by simp) (by simp [hne 0])]
      simp
    · refine ⟨fun s => decide (s = .control), ?_⟩
      rw [Function.update_eq_self_iff.mpr (by simp [ht]), target_single c h,
        win_ctrl c h _ t ht (by simp [Ne.symm ht]) (by simp)]
      simp
  · unfold CalibData.target CalibData.score
    have := base_lt c h .control; have := base_pos c h .control
    simp; linarith
  · set S := {v : Coord c → ℝ | ∃ x : Coord c → Bool, v = boolVec x ∧ c.target x = true ∧
      ∃ t, x t = true ∧ c.target (Function.update x t false) = true} with hSdef
    have mem : ∀ (x : Coord c → Bool) (i j : Fin 3) (u : Coord c), i ≠ j →
        x (aa c h i) = true → x (aa c h j) = true → u ≠ aa c h i → u ≠ aa c h j → x u = true →
        boolVec x ∈ S := by
      intro x i j u hij hi hj hui huj hu
      refine ⟨x, rfl, win_top c h x i j hij hi hj, u, hu, win_top c h _ i j hij ?_ ?_⟩
      · rw [Function.update_of_ne (Ne.symm hui)]; exact hi
      · rw [Function.update_of_ne (Ne.symm huj)]; exact hj
    let big : Coord c → Bool := fun s =>
      decide (s = aa c h 0 ∨ s = aa c h 1 ∨ s = aa c h 2 ∨ s = .control)
    have key : ∀ t : Coord c, (Pi.single t (1:ℝ) : Coord c → ℝ) ∈ vectorSpan ℝ S := by
      intro t
      let X : Coord c → Bool := fun s => big s && decide (s ≠ t)
      let Y : Coord c → Bool := fun s => X s || decide (s = t)
      have hd : boolVec Y -ᵥ boolVec X = Pi.single t (1:ℝ) := by
        funext s
        simp only [vsub_eq_sub, Pi.sub_apply, boolVec, Y, X, Pi.single_apply]
        by_cases hs : s = t
        · subst hs; simp
        · simp [hs]
      rw [← hd]
      apply vsub_mem_vectorSpan
      · apply mem Y 0 1 .control (by decide) (by simp [Y, X, big]) (by simp [Y, X, big])
          (hne 0).symm (hne 1).symm (by simp [Y, X, big])
      · by_cases h0 : t = aa c h 0
        · subst h0
          apply mem X 1 2 .control (by decide) (by simp [X, big, ha01.symm])
            (by simp [X, big, ha02.symm]) (hne 1).symm (hne 2).symm (by simp [X, big, (hne 0).symm])
        by_cases h1 : t = aa c h 1
        · subst h1
          apply mem X 0 2 .control (by decide) (by simp [X, big, ha01])
            (by simp [X, big, ha12.symm]) (hne 0).symm (hne 2).symm (by simp [X, big, (hne 1).symm])
        by_cases h2 : t = aa c h 2
        · subst h2
          apply mem X 0 1 .control (by decide) (by simp [X, big, ha02])
            (by simp [X, big, ha12]) (hne 0).symm (hne 1).symm (by simp [X, big, (hne 2).symm])
        apply mem X 0 1 (aa c h 2) (by decide) (by simp [X, big, Ne.symm h0])
            (by simp [X, big, Ne.symm h1]) ha02.symm ha12.symm (by simp [X, big, Ne.symm h2])
    have hspan : vectorSpan ℝ S = ⊤ := by
      rw [eq_top_iff]
      intro v _
      rw [pi_eq_sum_univ v]
      refine Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ ?_
      have := key t
      convert this using 1
      funext s; simp [Pi.single_apply, eq_comm]
    have hne' : S.Nonempty := ⟨_, mem big 0 1 .control (by decide) (by simp [big]) (by simp [big])
          (hne 0).symm (hne 1).symm (by simp [big])⟩
    exact (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ _ _ hne').2 hspan
  · refine ⟨aa c h 0, aa c h 1, fun s => decide (s = .control), ha01, ?_⟩
    have e4 : Function.update (Function.update (fun s : Coord c => decide (s = .control)) (aa c h 0) false)
        (aa c h 1) false = fun s => decide (s = .control) := by
      funext s; simp only [Function.update_apply]
      split_ifs with h1 h2 <;> simp_all
    unfold mixedDiff bitR
    beta_reduce
    rw [e4, target_single c h,
      win_ctrl c h _ (aa c h 0) (hne 0) (by simp [Function.update_apply, (hne 0).symm, (hne 1).symm])
        (by simp [Function.update_apply, ha01]),
      win_ctrl c h _ (aa c h 0) (hne 0) (by simp [Function.update_apply, (hne 0).symm, (hne 1).symm])
        (by simp [Function.update_apply, ha01]),
      win_ctrl c h _ (aa c h 1) (hne 1) (by simp [Function.update_apply, (hne 0).symm, (hne 1).symm])
        (by simp [Function.update_apply])]
    norm_num

end L48

theorem solution (c : CalibData) (hc : c.Valid) :
    Monotone c.target ∧
    (∀ t : Coord c, ∃ x : Coord c → Bool,
      c.target (Function.update x t false) ≠ c.target (Function.update x t true)) ∧
    c.target (fun _ => false) = false ∧
    (∀ t : Coord c, c.target (fun s => decide (s = t)) = false) ∧
    affineSpan ℝ {v : Coord c → ℝ | ∃ x : Coord c → Bool, v = boolVec x ∧ c.target x = true ∧
      ∃ t, x t = true ∧ c.target (Function.update x t false) = true} = ⊤ ∧
    ∃ (s t : Coord c) (x : Coord c → Bool), s ≠ t ∧
      mixedDiff (fun y => bitR (c.target y)) s t x = -1 :=
  L48.lemma_4_8_core c hc
