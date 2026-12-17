-- Prove2me | solution 1 for LocalDecodersFT.lemma_5_9
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:47:26.249939+00:00
-- url     : https://prove2.me/submissions/8f84820e-d0c5-46e6-b76c-e33625bebc20

import Mathlib
import Definitions.hex_a6.hex_63.Def_LocalDecodersFT_ToricCA

open LocalDecodersFT

private lemma tg_add' (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    toricGrowthOpp a c = toricGrowthOpp a b + toricGrowthOpp b c := by
  unfold toricGrowthOpp
  rw [← Finset.Ico_union_Ico_eq_Ico hab hbc, Finset.filter_union, Finset.card_union_of_disjoint]
  exact Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c)

private lemma tg_one' (a : ℕ) : toricGrowthOpp a (a + 1) = if a % 3 ≤ 1 then 1 else 0 := by
  unfold toricGrowthOpp
  rw [Nat.Ico_succ_singleton, Finset.filter_singleton]
  split_ifs <;> simp

private lemma tg_three' (a : ℕ) : toricGrowthOpp a (a + 3) = 2 := by
  rw [tg_add' a (a + 2) (a + 3) (by omega) (by omega), tg_add' a (a + 1) (a + 2) (by omega) (by omega),
    tg_one', show a + 2 = (a + 1) + 1 by ring, tg_one', show a + 1 + 1 + 1 = (a + 2) + 1 by ring,
    show a + 1 + 1 = a + 2 by ring, tg_one']
  split_ifs <;> omega

private lemma tg_upper (a : ℕ) : ∀ d : ℕ, 3 * toricGrowthOpp a (a + d) ≤ 2 * d + 4 := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    rcases d with _ | _ | _ | d
    · simp [toricGrowthOpp]
    · show 3 * toricGrowthOpp a (a + 1) ≤ 2 * 1 + 4
      rw [tg_one']; split_ifs <;> omega
    · show 3 * toricGrowthOpp a (a + 2) ≤ 2 * 2 + 4
      rw [tg_add' a (a + 1) (a + 2) (by omega) (by omega), tg_one',
        show a + 2 = (a + 1) + 1 by ring, tg_one']
      split_ifs <;> omega
    · have h := ih d (by omega)
      rw [tg_add' a (a + d) (a + (d + 3)) (by omega) (by omega),
        show a + (d + 3) = (a + d) + 3 by ring, tg_three']
      omega

/-- The update under a trivial syndrome. -/
private lemma zstep_m (R : ToricState) (clk : ℕ) (hS : ∀ y, R.s y = 0) (ch : Chan) (y : Z2) :
    (toricStepWith 3 clk R.s R).m ch y =
      (if R.m ch y = false then
        ((R.m ch (ch.srcX y) || R.m ch (ch.srcY y)) && decide (clk + 2 ≤ 3))
      else if ch = .c00 then R.toom .c00 y
      else R.toom ch y || (R.m .c00 y && R.toom .c00 y)) := by
  simp only [toricStepWith]
  rw [if_neg]
  intro h
  rcases h with h | h | h
  · rw [hS] at h; exact absurd h (by decide)
  · exact absurd h.1 (by rw [hS]; decide)
  · exact absurd h.1 (by rw [hS]; decide)

private lemma zstep_src (R : ToricState) (clk : ℕ) (hS : ∀ y, R.s y = 0) (ch : Chan) (y : Z2)
    (h : (toricStepWith 3 clk R.s R).m ch y = true) :
    (R.m ch (ch.srcX y) = true ∨ R.m ch (ch.srcY y) = true) ∨
      (ch ≠ .c00 ∧ R.m .c00 y = true) := by
  rw [zstep_m R clk hS] at h
  split_ifs at h with h1 h2
  · left
    simp only [Bool.and_eq_true, Bool.or_eq_true] at h
    exact h.1
  · left
    subst h2
    have hm : R.m .c00 y = true := by simpa using h1
    simp only [ToricState.toom, hm, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h.1
  · have hm : R.m ch y = true := by simpa using h1
    simp only [ToricState.toom, hm, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h.1)
    · exact Or.inr ⟨h2, h.1⟩

private lemma zstep_clk (R : ToricState) (clk : ℕ) (hS : ∀ y, R.s y = 0) (ch : Chan) (y : Z2)
    (h : (toricStepWith 3 clk R.s R).m ch y = true) : R.m ch y = true ∨ clk ≤ 1 := by
  rw [zstep_m R clk hS] at h
  split_ifs at h with h1
  · right
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    omega
  · left; simpa using h1
  · left; simpa using h1

/-- Moving window for a channel whose two growth sources lower a linear functional by one. -/
private lemma window (f : ℕ → Z2 → Bool) (φ : Z2 → ℤ) (sX sY : Z2 → Z2)
    (hφX : ∀ y, φ (sX y) = φ y - 1) (hφY : ∀ y, φ (sY y) = φ y - 1) (T : ℕ) (A B : ℤ)
    (hstep : ∀ d y, f (d + 1) y = true →
      (f d (sX y) = true ∨ f d (sY y) = true) ∧ (f d y = true ∨ (T + d) % 3 ≤ 1))
    (h0 : ∀ y, f 0 y = true → A ≤ φ y ∧ φ y ≤ B) :
    ∀ d y, f d y = true → A + d ≤ φ y ∧ φ y ≤ B + toricGrowthOpp T (T + d) := by
  intro d
  induction d with
  | zero =>
    intro y hy
    have h0' := h0 y hy
    have hz : toricGrowthOpp T (T + 0) = 0 := by simp [toricGrowthOpp]
    rw [hz]
    push_cast
    constructor <;> linarith [h0'.1, h0'.2]
  | succ d ih =>
    intro y hy
    obtain ⟨hsrc, hcl⟩ := hstep d y hy
    have hN : toricGrowthOpp T (T + (d + 1)) =
        toricGrowthOpp T (T + d) + (if (T + d) % 3 ≤ 1 then 1 else 0) := by
      rw [← tg_one', ← tg_add' T (T + d) (T + d + 1) (by omega) (by omega)]
      rfl
    have hlow : A + ((d + 1 : ℕ) : ℤ) ≤ φ y := by
      rcases hsrc with h | h
      · have := (ih _ h).1; rw [hφX] at this; push_cast; linarith
      · have := (ih _ h).1; rw [hφY] at this; push_cast; linarith
    refine ⟨hlow, ?_⟩
    rw [hN]
    rcases hcl with h | h
    · have := (ih y h).2
      split_ifs <;> push_cast <;> linarith
    · rw [if_pos h]
      push_cast
      rcases hsrc with h' | h'
      · have := (ih _ h').2; rw [hφX] at this; linarith
      · have := (ih _ h').2; rw [hφY] at this; linarith

private lemma dist_srcX (ch : Chan) (y x : Z2) : z2dist y x ≤ z2dist (ch.srcX y) x + 1 := by
  obtain ⟨y1, y2⟩ := y
  cases ch <;> simp [Chan.srcX, Chan.i, xhat, z2dist] <;> omega

private lemma dist_srcY (ch : Chan) (y x : Z2) : z2dist y x ≤ z2dist (ch.srcY y) x + 1 := by
  obtain ⟨y1, y2⟩ := y
  cases ch <;> simp [Chan.srcY, Chan.j, yhat, z2dist] <;> omega

private def phi (ch : Chan) (y : Z2) : ℤ :=
  match ch with
  | .c00 => y.1 + y.2
  | .c10 => -y.1 + y.2
  | .c01 => y.1 - y.2

private lemma phi_srcX (ch : Chan) (y : Z2) : phi ch (ch.srcX y) = phi ch y - 1 := by
  obtain ⟨y1, y2⟩ := y
  cases ch <;> simp [phi, Chan.srcX, Chan.i, xhat] <;> ring

private lemma phi_srcY (ch : Chan) (y : Z2) : phi ch (ch.srcY y) = phi ch y - 1 := by
  obtain ⟨y1, y2⟩ := y
  cases ch <;> simp [phi, Chan.srcY, Chan.j, yhat] <;> ring

private lemma phi_close (ch : Chan) (y x : Z2) (R : ℕ) (h : z2dist y x ≤ R) :
    phi ch x - R ≤ phi ch y ∧ phi ch y ≤ phi ch x + R := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨x1, x2⟩ := x
  simp only [z2dist] at h
  cases ch <;> simp only [phi] <;> omega

theorem solution :
    ∃ b : ℝ, 1 ≤ b ∧ ∀ (t0 : ℕ) (r : ℝ), 1 ≤ r → ∀ (x : Z2) (st : ToricState),
      (∀ t, t0 ≤ t → ∀ y, (toricRunFrom 3 st t0 t).s y = 0) →
      (∀ y, st.anyMsg y → (z2dist y x : ℝ) ≤ r) →
      (∀ t : ℕ, (t0 : ℝ) + b * r ≤ t → ∀ y, ¬ (toricRunFrom 3 st t0 t).anyMsg y) ∧
      ∀ t, t0 ≤ t → ∀ y, (toricRunFrom 3 st t0 t).anyMsg y → (z2dist y x : ℝ) ≤ b * r := by
  refine ⟨150, by norm_num, ?_⟩
  intro t0 r hr x st hs hm
  have hrun0 : ∀ τ, τ ≤ t0 → toricRunFrom 3 st t0 τ = st := by
    intro τ
    induction τ with
    | zero => intro _; rfl
    | succ τ ih => intro h; rw [toricRunFrom, if_pos (by omega)]
  have hstep : ∀ d, toricRunFrom 3 st t0 (t0 + (d + 1)) =
      toricStepWith 3 ((t0 + d) % 3) (toricRunFrom 3 st t0 (t0 + d)).s
        (toricRunFrom 3 st t0 (t0 + d)) := by
    intro d
    show toricRunFrom 3 st t0 ((t0 + d) + 1) = _
    rw [toricRunFrom, if_neg (by omega)]
    rfl
  have hS : ∀ d y, (toricRunFrom 3 st t0 (t0 + d)).s y = 0 := fun d y => hs _ (by omega) y
  have stSrc : ∀ d ch y, (toricRunFrom 3 st t0 (t0 + (d + 1))).m ch y = true →
      ((toricRunFrom 3 st t0 (t0 + d)).m ch (ch.srcX y) = true ∨
        (toricRunFrom 3 st t0 (t0 + d)).m ch (ch.srcY y) = true) ∨
      (ch ≠ .c00 ∧ (toricRunFrom 3 st t0 (t0 + d)).m .c00 y = true) := by
    intro d ch y h
    rw [hstep] at h
    exact zstep_src _ _ (hS d) ch y h
  have stClk : ∀ d ch y, (toricRunFrom 3 st t0 (t0 + (d + 1))).m ch y = true →
      (toricRunFrom 3 st t0 (t0 + d)).m ch y = true ∨ (t0 + d) % 3 ≤ 1 := by
    intro d ch y h
    rw [hstep] at h
    exact zstep_clk _ _ (hS d) ch y h
  set R0 : ℕ := ⌈r⌉₊ with hR0
  have hR0r : (R0 : ℝ) < r + 1 := Nat.ceil_lt_add_one (by linarith)
  have hrR0 : r ≤ R0 := Nat.le_ceil r
  have hm0 : ∀ ch y, (toricRunFrom 3 st t0 (t0 + 0)).m ch y = true → z2dist y x ≤ R0 := by
    intro ch y h
    rw [Nat.add_zero, hrun0 t0 le_rfl] at h
    have h1 := hm y ⟨ch, h⟩
    have h2 : (z2dist y x : ℝ) ≤ R0 := h1.trans hrR0
    exact_mod_cast h2
  -- all messages spread by at most one site per step
  have hdist : ∀ d ch y, (toricRunFrom 3 st t0 (t0 + d)).m ch y = true → z2dist y x ≤ R0 + d := by
    intro d
    induction d with
    | zero => intro ch y h; have := hm0 ch y h; omega
    | succ d ih =>
      intro ch y h
      rcases stSrc d ch y h with (hX | hY) | ⟨_, h00⟩
      · have h1 := ih ch _ hX; have h2 := dist_srcX ch y x; omega
      · have h1 := ih ch _ hY; have h2 := dist_srcY ch y x; omega
      · have h1 := ih .c00 y h00; omega
  -- the moving-window argument for one channel, started at time t0 + D
  have chDead : ∀ (ch : Chan) (D RD : ℕ),
      (ch ≠ .c00 → ∀ d y, (toricRunFrom 3 st t0 (t0 + (D + d))).m .c00 y = false) →
      (∀ y, (toricRunFrom 3 st t0 (t0 + (D + 0))).m ch y = true → z2dist y x ≤ RD) →
      ∀ d, 6 * RD + 5 ≤ d → ∀ y, (toricRunFrom 3 st t0 (t0 + (D + d))).m ch y = false := by
    intro ch D RD h00 h0 d hd y
    have win := window (fun d => (toricRunFrom 3 st t0 (t0 + (D + d))).m ch) (phi ch)
      ch.srcX ch.srcY (phi_srcX ch) (phi_srcY ch) (t0 + D) (phi ch x - RD) (phi ch x + RD)
      (by
        intro d y hy
        have hy' : (toricRunFrom 3 st t0 (t0 + ((D + d) + 1))).m ch y = true := by
          simpa [show D + (d + 1) = (D + d) + 1 by ring] using hy
        refine ⟨?_, ?_⟩
        · rcases stSrc (D + d) ch y hy' with h | ⟨hne, h⟩
          · exact h
          · rw [h00 hne d y] at h; exact absurd h (by decide)
        · rcases stClk (D + d) ch y hy' with h | h
          · exact Or.inl h
          · right; rw [show t0 + D + d = t0 + (D + d) by ring]; exact h)
      (fun y hy => phi_close ch y x RD (h0 y hy))
    by_contra hc
    have hc' : (toricRunFrom 3 st t0 (t0 + (D + d))).m ch y = true := by simpa using hc
    obtain ⟨l, u⟩ := win d y hc'
    have hN := tg_upper (t0 + D) d
    have hN' : (3 : ℤ) * (toricGrowthOpp (t0 + D) (t0 + D + d) : ℤ) ≤ 2 * d + 4 := by
      exact_mod_cast hN
    omega
  set D00 := 6 * R0 + 5 with hD00
  have dead00 : ∀ d, D00 ≤ d → ∀ y, (toricRunFrom 3 st t0 (t0 + d)).m .c00 y = false := by
    intro d hd y
    have := chDead .c00 0 R0 (fun h => absurd rfl h) (fun y hy => hm0 .c00 y (by simpa using hy))
      d hd y
    simpa using this
  set R1 := R0 + D00 with hR1
  have deadCh : ∀ ch, ∀ d, D00 + (6 * R1 + 5) ≤ d → ∀ y,
      (toricRunFrom 3 st t0 (t0 + d)).m ch y = false := by
    intro ch d hd y
    by_cases hch : ch = .c00
    · subst hch; exact dead00 d (by omega) y
    · obtain ⟨d', rfl⟩ : ∃ d', d = D00 + d' := ⟨d - D00, by omega⟩
      exact chDead ch D00 R1 (fun _ d'' y' => dead00 _ (by omega) y')
        (fun y' hy' => hdist (D00 + 0) ch y' hy') d' (by omega) y
  have hDr : ((D00 + (6 * R1 + 5) : ℕ) : ℝ) ≤ 136 * r := by
    push_cast [hR1, hD00]
    nlinarith
  constructor
  · intro t ht y ⟨ch, hch⟩
    have ht0 : t0 ≤ t := by
      have : (t0 : ℝ) ≤ t := by nlinarith
      exact_mod_cast this
    obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
    have hd : D00 + (6 * R1 + 5) ≤ d := by
      have h1 : (d : ℝ) ≥ 150 * r := by push_cast at ht; linarith
      have h2 : ((D00 + (6 * R1 + 5) : ℕ) : ℝ) ≤ d := by linarith
      exact_mod_cast h2
    rw [deadCh ch d hd y] at hch
    exact absurd hch (by decide)
  · intro t ht y ⟨ch, hch⟩
    obtain ⟨d, rfl⟩ : ∃ d, t = t0 + d := ⟨t - t0, by omega⟩
    have hd : d < D00 + (6 * R1 + 5) := by
      by_contra hd
      rw [deadCh ch d (by omega) y] at hch
      exact absurd hch (by decide)
    have h1 := hdist d ch y hch
    have h2 : (z2dist y x : ℝ) ≤ R0 + d := by exact_mod_cast h1
    have h3 : (d : ℝ) < ((D00 + (6 * R1 + 5) : ℕ) : ℝ) := by exact_mod_cast hd
    nlinarith
