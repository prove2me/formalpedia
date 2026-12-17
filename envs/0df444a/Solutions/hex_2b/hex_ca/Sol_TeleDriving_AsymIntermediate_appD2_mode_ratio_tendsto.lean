-- Prove2me | solution 1 for TeleDriving.AsymIntermediate.appD2_mode_ratio_tendsto
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-17T18:08:05.10012+00:00
-- url     : https://prove2.me/submissions/d07e680c-2fce-460c-a3e7-14506ae4e424

import Mathlib
import Definitions.hex_0a.hex_9a.Def_TeleDriving_ScarceFleet_Model
set_option autoImplicit false
namespace TeleDriving.AsymIntermediate

lemma sign_pattern {D : Set ℝ} {G : ℝ → ℝ} (hG : StrictConcaveOn ℝ D G) {x y z : ℝ}
    (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) (hxy : x < y) (gx : G x = 0) (gy : G y = 0) :
    0 < G z ↔ x < z ∧ z < y := by
  have key := hG.2
  rcases lt_trichotomy z x with h | h | h
  · have n1 : y - z ≠ 0 := by intro h'; linarith
    have := key hz hy (ne_of_lt (h.trans hxy)) (a := (y-x)/(y-z)) (b := (x-z)/(y-z))
      (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
    have e : ((y-x)/(y-z)) • z + ((x-z)/(y-z)) • y = x := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, gy, gx] at this
    simp only [smul_eq_mul, mul_zero, add_zero] at this
    have hp : 0 < (y-x)/(y-z) := by apply div_pos <;> linarith
    constructor
    · intro hh; nlinarith [mul_pos hp hh]
    · intro hh; exact absurd hh.1 (not_lt.2 h.le)
  · subst h; simp [gx]
  · rcases lt_trichotomy z y with h2 | h2 | h2
    · have n1 : y - x ≠ 0 := by intro h'; linarith
      have := key hx hy (ne_of_lt hxy) (a := (y-z)/(y-x)) (b := (z-x)/(y-x))
        (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
      have e : ((y-z)/(y-x)) • x + ((z-x)/(y-x)) • y = z := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, gx, gy] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      exact ⟨fun _ => ⟨h, h2⟩, fun _ => by simpa using this⟩
    · subst h2; simp [gy]
    · have n1 : z - x ≠ 0 := by intro h'; linarith
      have := key hx hz (ne_of_lt (hxy.trans h2)) (a := (z-y)/(z-x)) (b := (y-x)/(z-x))
        (by apply div_pos <;> linarith) (by apply div_pos <;> linarith) (by field_simp; ring)
      have e : ((z-y)/(z-x)) • x + ((y-x)/(z-x)) • z = y := by
        simp only [smul_eq_mul]; field_simp; ring
      rw [e, gx, gy] at this
      simp only [smul_eq_mul, mul_zero, zero_add] at this
      have hp : 0 < (y-x)/(z-x) := by apply div_pos <;> linarith
      constructor
      · intro hh; nlinarith [mul_pos hp hh]
      · intro hh; exact absurd hh.2 (not_lt.2 h2.le)

noncomputable def Gf (c a : ℝ) (w : ℝ) : ℝ := c - a - w ^ 2 - a / w

lemma Gf_sc (c a : ℝ) (ha : 0 ≤ a) : StrictConcaveOn ℝ (Set.Ioi 0) (Gf c a) := by
  have h1 : StrictConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => w ^ (2:ℤ)) :=
    strictConvexOn_zpow (by norm_num) (by norm_num)
  have h2 : ConvexOn ℝ (Set.Ioi 0) (fun w : ℝ => a • w ^ (-1:ℤ)) :=
    (convexOn_zpow (-1)).smul ha
  have h3 := (h1.add_convexOn h2).neg
  have h4 := h3.add_const (c - a)
  have e : Gf c a = (-((fun w : ℝ => w ^ (2:ℤ)) + fun w : ℝ => a • w ^ (-1:ℤ)) + fun _ => c - a) := by
    funext w
    simp only [Gf, Pi.add_apply, Pi.neg_apply, smul_eq_mul, zpow_neg, zpow_one]
    rw [div_eq_mul_inv]; norm_num; ring
  rw [e]; exact h4


lemma rho_cmp (s lam : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (q : ℝ) (hq : 0 < q) (w : ℝ) (hw : 0 < w)
    (hw2 : w ^ 2 = (m : ℝ) + 1 - q) :
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔
        0 < Gf ((m : ℝ) + 1) (lam * s) w) ∧
    (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q = 1 ↔
        Gf ((m : ℝ) + 1) (lam * s) w = 0) := by
  have hsq : Real.sqrt ((m : ℝ) - q + 1) = w := by
    rw [show (m : ℝ) - q + 1 = w ^ 2 by linarith]
    exact Real.sqrt_sq hw.le
  have hr : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = (lam * s + lam * s / w) / q := by
    unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
    rw [hsq]
    have : s / w + s ≠ 0 := by positivity
    field_simp
    ring
  have hG : Gf ((m : ℝ) + 1) (lam * s) w = q - (lam * s + lam * s / w) := by
    unfold Gf; linarith
  rw [hr, hG]
  constructor
  · rw [div_lt_one hq]; constructor <;> intro h <;> linarith
  · rw [div_eq_one_iff_eq hq.ne']; constructor <;> intro h <;> linarith

lemma rho_eq (s lam : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (q : ℝ) (hq : 0 < q) (w : ℝ) (hw : 0 < w)
    (hw2 : w ^ 2 = (m : ℝ) + 1 - q) :
    TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q
      = (lam * s + lam * s / w) / q := by
  have hsq : Real.sqrt ((m : ℝ) - q + 1) = w := by
    rw [show (m : ℝ) - q + 1 = w ^ 2 by linarith]
    exact Real.sqrt_sq hw.le
  unfold TeleDriving.ScarceFleet.rho TeleDriving.ScarceFleet.muBesbes
  rw [hsq]
  have : s / w + s ≠ 0 := by positivity
  field_simp
  ring

set_option maxHeartbeats 2000000 in
lemma key (s lam alpha : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (hA : 64 / (alpha - 1) ^ 3 ≤ lam * s) (hA2 : 8 / (alpha - 1) ≤ lam * s)
    (hm1 : (m : ℝ) ≤ alpha * (lam * s)) (hm2 : alpha * (lam * s) < (m : ℝ) + 1)
    (q1 q2 : ℝ) (h1 : lam * s ≤ q1) (h12 : q1 < q2) (h2 : q2 ≤ (m : ℝ))
    (r1 : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q1 = 1)
    (r2 : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q2 = 1) :
    0 ≤ ∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊,
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
    ∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊,
        TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      ≤ (1 - (alpha - 1) / 8) ^ ⌊(alpha - 1) * (lam * s) / 8⌋₊ := by
  set a := lam * s with ha
  set d := alpha - 1 with hd
  have hd0 : 0 < d := by linarith
  have hd1 : d < 1 := by linarith
  have ha0 : 0 < a := mul_pos hl hs
  have hA' : 64 ≤ a * d ^ 3 := by
    have := (div_le_iff₀ (by positivity : 0 < d ^ 3)).1 hA; linarith
  have hA2' : 8 ≤ a * d := by
    have := (div_le_iff₀ hd0).1 hA2; linarith
  have hq1 : 0 < q1 := by linarith
  have hq2 : 0 < q2 := by linarith
  have hw1p : 0 < Real.sqrt ((m : ℝ) + 1 - q1) := Real.sqrt_pos.2 (by linarith)
  have hw2p : 0 < Real.sqrt ((m : ℝ) + 1 - q2) := Real.sqrt_pos.2 (by linarith)
  have hw1s : Real.sqrt ((m : ℝ) + 1 - q1) ^ 2 = (m : ℝ) + 1 - q1 := Real.sq_sqrt (by linarith)
  have hw2s : Real.sqrt ((m : ℝ) + 1 - q2) ^ 2 = (m : ℝ) + 1 - q2 := Real.sq_sqrt (by linarith)
  have g1 := ((rho_cmp s lam m hs hl q1 hq1 _ hw1p hw1s).2).1 r1
  have g2 := ((rho_cmp s lam m hs hl q2 hq2 _ hw2p hw2s).2).1 r2
  have hxy : Real.sqrt ((m : ℝ) + 1 - q2) < Real.sqrt ((m : ℝ) + 1 - q1) :=
    Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have sgn : ∀ z : ℝ, 0 < z → (0 < Gf ((m : ℝ) + 1) a z ↔
      Real.sqrt ((m : ℝ) + 1 - q2) < z ∧ z < Real.sqrt ((m : ℝ) + 1 - q1)) := fun z hz =>
    sign_pattern (Gf_sc ((m : ℝ) + 1) a ha0.le) (x := Real.sqrt ((m : ℝ) + 1 - q2))
      (y := Real.sqrt ((m : ℝ) + 1 - q1)) hw2p hw1p (show z ∈ Set.Ioi (0:ℝ) from hz) hxy g2 g1
  have rho_lt : ∀ q : ℝ, 0 < q → q < (m : ℝ) + 1 →
      (TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q < 1 ↔
        Real.sqrt ((m : ℝ) + 1 - q2) < Real.sqrt ((m : ℝ) + 1 - q) ∧
        Real.sqrt ((m : ℝ) + 1 - q) < Real.sqrt ((m : ℝ) + 1 - q1)) := by
    intro q hq hqm
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - q) := Real.sqrt_pos.2 (by linarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - q) ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith)
    rw [((rho_cmp s lam m hs hl q hq _ hp hs').1), sgn _ hp]
  have rho_pos : ∀ q : ℝ, 0 < q → q < (m : ℝ) + 1 →
      0 < TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q := by
    intro q hq hqm
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - q) := Real.sqrt_pos.2 (by linarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - q) ^ 2 = (m : ℝ) + 1 - q := Real.sq_sqrt (by linarith)
    rw [rho_eq s lam m hs hl q hq _ hp hs']
    positivity
  -- elements of S
  have hS : ∀ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊,
      0 < TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ≤ 1 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hk1 : q1 < (k : ℝ) := (Nat.floor_lt (by linarith)).1 hk.1
    have hk2 : (k : ℝ) ≤ q2 := (Nat.le_floor_iff (by linarith)).1 hk.2
    have hkp : 0 < (k : ℝ) := by linarith
    refine ⟨rho_pos _ hkp (by linarith), ?_⟩
    rcases hk2.lt_or_eq with h | h
    · have := (rho_lt (k : ℝ) hkp (by linarith)).2
        ⟨Real.sqrt_lt_sqrt (by linarith) (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩
      exact this.le
    · rw [h, r2]
  -- good set
  have hT : ∀ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊ ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ≤ 1 - d / 8 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk1 : a * (1 + d / 2) ≤ (k : ℝ) := (Nat.ceil_le).1 hk.1
    have hk2 : (k : ℝ) ≤ a * (1 + 3 * d / 4) := (Nat.le_floor_iff (by positivity)).1 hk.2
    have hkp : 0 < (k : ℝ) := by nlinarith
    have hmk : a * d / 4 < (m : ℝ) + 1 - k := by
      have : alpha * a = a + a * d := by rw [hd]; ring
      nlinarith
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - k) := Real.sqrt_pos.2 (by nlinarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - k) ^ 2 = (m : ℝ) + 1 - k := Real.sq_sqrt (by nlinarith)
    set w := Real.sqrt ((m : ℝ) + 1 - k) with hw
    have hw4 : 4 ≤ w * d := by
      have h16 : 16 ≤ (w * d) ^ 2 := by
        have e : (w * d) ^ 2 = ((m : ℝ) + 1 - k) * d ^ 2 := by rw [mul_pow, hs']
        rw [e]
        have : a * d / 4 * d ^ 2 ≤ ((m : ℝ) + 1 - k) * d ^ 2 :=
          mul_le_mul_of_nonneg_right hmk.le (by positivity)
        nlinarith
      by_contra h
      have h' : w * d < 4 := not_le.1 h
      have : (w * d) ^ 2 < 4 ^ 2 := pow_lt_pow_left₀ h' (mul_pos hp hd0).le (by norm_num)
      linarith
    have hwa : a / w ≤ a * d / 4 := by
      rw [div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left hw4 ha0.le]
    have hrho : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
        ≤ 1 - d / 8 := by
      rw [rho_eq s lam m hs hl k hkp w hp hs', div_le_iff₀ hkp]
      nlinarith [mul_le_mul_of_nonneg_left hk2 hd0.le, mul_pos ha0 hd0, mul_pos ha0 hd0]
    refine ⟨?_, hrho⟩
    have hlt : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) < 1 := by
      linarith
    have := (rho_lt (k : ℝ) hkp (by linarith)).1 hlt
    rw [Real.sqrt_lt_sqrt_iff (by linarith)] at this
    rw [Real.sqrt_lt_sqrt_iff (by linarith)] at this
    rw [Finset.mem_Ioc]
    exact ⟨(Nat.floor_lt (by linarith)).2 (by linarith), (Nat.le_floor_iff (by linarith)).2 (by linarith)⟩
  have hsub : Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊ ⊆ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊ :=
    fun k hk => (hT k hk).1
  have hcard : ⌊d * a / 8⌋₊ ≤ (Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊).card := by
    rw [Nat.card_Icc]
    have e1 : ((⌊d * a / 8⌋₊ : ℕ) : ℝ) ≤ d * a / 8 := Nat.floor_le (by positivity)
    have e2 : ((⌈a * (1 + d / 2)⌉₊ : ℕ) : ℝ) < a * (1 + d / 2) + 1 := Nat.ceil_lt_add_one (by positivity)
    have e3 : a * (1 + 3 * d / 4) < ((⌊a * (1 + 3 * d / 4)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    have : ((⌊d * a / 8⌋₊ + ⌈a * (1 + d / 2)⌉₊ : ℕ) : ℝ) < ((⌊a * (1 + 3 * d / 4)⌋₊ + 1 + 1 : ℕ) : ℝ) := by
      push_cast; nlinarith
    have := Nat.cast_lt.1 this
    omega
  refine ⟨Finset.prod_nonneg fun k hk => (hS k hk).1.le, ?_⟩
  rw [← Finset.prod_sdiff hsub]
  have h1 : ∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊ \ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ≤ 1 :=
    Finset.prod_le_one (fun k hk => (hS k (Finset.mem_sdiff.1 hk).1).1.le)
      (fun k hk => (hS k (Finset.mem_sdiff.1 hk).1).2)
  have h2 : ∏ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      ≤ (1 - d / 8) ^ ⌊d * a / 8⌋₊ := by
    calc _ ≤ ∏ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊, (1 - d / 8) :=
          Finset.prod_le_prod (fun k hk => (hS k (hsub hk)).1.le) (fun k hk => (hT k hk).2)
      _ = (1 - d / 8) ^ (Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊).card := Finset.prod_const _
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hcard
  have h3 : 0 ≤ ∏ k ∈ Finset.Icc ⌈a * (1 + d / 2)⌉₊ ⌊a * (1 + 3 * d / 4)⌋₊,
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) :=
    Finset.prod_nonneg fun k hk => (hS k (hsub hk)).1.le
  calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h1 h3
    _ = _ := one_mul _
    _ ≤ _ := h2


lemma rho_pos_of_le (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ m) :
    0 < TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) := by
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk2
  have hp : 0 < Real.sqrt ((m : ℝ) + 1 - k) := Real.sqrt_pos.2 (by linarith)
  have hs' : Real.sqrt ((m : ℝ) + 1 - k) ^ 2 = (m : ℝ) + 1 - k := Real.sq_sqrt (by linarith)
  rw [rho_eq s lam m hs hl k (by linarith) _ hp hs']
  positivity

lemma ratio_eq (mu : ℕ → ℝ → ℝ) (lam : ℝ) (m a : ℕ)
    (hpos : ∀ k ∈ Finset.Icc 1 m, 0 < TeleDriving.ScarceFleet.rho mu lam m (k : ℝ)) (ha : a ≤ m) :
    TeleDriving.ScarceFleet.piMN mu lam m m a / TeleDriving.ScarceFleet.piMN mu lam m m m
      = 1 / ∏ k ∈ Finset.Ioc a m, TeleDriving.ScarceFleet.rho mu lam m (k : ℝ) := by
  have hIcc : ∀ i : ℕ, Finset.Icc 1 i = Finset.Ioc 0 i := by
    intro i; ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hw : ∀ i, i ≤ m → 0 < TeleDriving.ScarceFleet.weight mu lam m i := by
    intro i hi
    unfold TeleDriving.ScarceFleet.weight
    exact Finset.prod_pos fun k hk => hpos k (by
      rw [Finset.mem_Icc] at hk ⊢; omega)
  have hZ : 0 < 1 + ∑ i ∈ Finset.Icc 1 m, TeleDriving.ScarceFleet.weight mu lam m i := by
    have : 0 ≤ ∑ i ∈ Finset.Icc 1 m, TeleDriving.ScarceFleet.weight mu lam m i :=
      Finset.sum_nonneg fun i hi => (hw i (by rw [Finset.mem_Icc] at hi; omega)).le
    linarith
  have hsplit : TeleDriving.ScarceFleet.weight mu lam m a *
      ∏ k ∈ Finset.Ioc a m, TeleDriving.ScarceFleet.rho mu lam m (k : ℝ)
      = TeleDriving.ScarceFleet.weight mu lam m m := by
    unfold TeleDriving.ScarceFleet.weight
    rw [hIcc, hIcc]
    exact Finset.prod_Ioc_consecutive _ (Nat.zero_le a) ha
  have hP : 0 < ∏ k ∈ Finset.Ioc a m, TeleDriving.ScarceFleet.rho mu lam m (k : ℝ) :=
    Finset.prod_pos fun k hk => hpos k (by
      rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega)
  have hwa := hw a ha
  unfold TeleDriving.ScarceFleet.piMN
  rw [← hsplit]
  field_simp

lemma exp_prod (m : ℕ) : ∀ d b : ℕ, b + d = m →
    ∏ k ∈ Finset.Ioc b m, (1 + 1 / Real.sqrt ((m : ℝ) + 1 - k)) ≤ Real.exp (2 * Real.sqrt d) := by
  intro d
  induction d with
  | zero =>
    intro b hb
    have : m = b := by omega
    subst this
    simp
  | succ d ih =>
    intro b hb
    have h1 : b ≤ b + 1 := by omega
    have h2 : b + 1 ≤ m := by omega
    rw [← Finset.prod_Ioc_consecutive _ h1 h2]
    have e : Finset.Ioc b (b + 1) = {b + 1} := Nat.Ioc_succ_singleton b
    rw [e, Finset.prod_singleton]
    have ih' := ih (b + 1) (by omega)
    have hm : ((m : ℕ) : ℝ) + 1 - ((b + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by
      have : (m : ℝ) = b + d + 1 := by exact_mod_cast (by omega : m = b + d + 1)
      push_cast; linarith
    rw [hm]
    have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
    have hsq : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.2 hd1
    have hstep : 1 / Real.sqrt ((d : ℝ) + 1) + 2 * Real.sqrt d ≤ 2 * Real.sqrt ((d : ℝ) + 1) := by
      have hsd : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
      have e1 : Real.sqrt ((d : ℝ) + 1) ^ 2 = (d : ℝ) + 1 := Real.sq_sqrt hd1.le
      have e2 : Real.sqrt d ^ 2 = d := Real.sq_sqrt (Nat.cast_nonneg d)
      have : Real.sqrt d ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
      rw [div_add' _ _ _ hsq.ne', div_le_iff₀ hsq]
      nlinarith [sq_nonneg (Real.sqrt ((d : ℝ) + 1) - Real.sqrt d)]
    have hx : 1 + 1 / Real.sqrt ((d : ℝ) + 1) ≤ Real.exp (1 / Real.sqrt ((d : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (1 / Real.sqrt ((d : ℝ) + 1))]
    have hpos : 0 ≤ ∏ k ∈ Finset.Ioc (b + 1) m, (1 + 1 / Real.sqrt ((m : ℝ) + 1 - k)) :=
      Finset.prod_nonneg fun k _ => by positivity
    calc (1 + 1 / Real.sqrt ((d : ℝ) + 1)) * ∏ k ∈ Finset.Ioc (b + 1) m, (1 + 1 / Real.sqrt ((m : ℝ) + 1 - k))
        ≤ Real.exp (1 / Real.sqrt ((d : ℝ) + 1)) * Real.exp (2 * Real.sqrt d) :=
          mul_le_mul hx ih' hpos (Real.exp_pos _).le
      _ = Real.exp (1 / Real.sqrt ((d : ℝ) + 1) + 2 * Real.sqrt d) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (2 * Real.sqrt (((d + 1 : ℕ) : ℝ))) := by
          apply Real.exp_le_exp.2; push_cast; exact hstep

lemma Qbound (s lam : ℝ) (hs : 0 < s) (hl : 0 < lam) (m : ℕ) (b : ℕ) (hbm : b ≤ m)
    (hb : ∀ k : ℕ, b < k → lam * s < (k : ℝ)) :
    0 ≤ ∏ k ∈ Finset.Ioc b m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
    ∏ k ∈ Finset.Ioc b m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      ≤ Real.exp (2 * Real.sqrt (m : ℝ)) := by
  have hmem : ∀ k ∈ Finset.Ioc b m, 0 < TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
        ≤ 1 + 1 / Real.sqrt ((m : ℝ) + 1 - k) := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    have hka := hb k hk.1
    have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
    have ha0 : 0 < lam * s := mul_pos hl hs
    have hkp : 0 < (k : ℝ) := by linarith
    have hp : 0 < Real.sqrt ((m : ℝ) + 1 - k) := Real.sqrt_pos.2 (by linarith)
    have hs' : Real.sqrt ((m : ℝ) + 1 - k) ^ 2 = (m : ℝ) + 1 - k := Real.sq_sqrt (by linarith)
    refine ⟨rho_pos_of_le s lam hs hl m k (by omega) hk.2, ?_⟩
    rw [rho_eq s lam m hs hl k hkp _ hp hs', div_le_iff₀ hkp]
    have hc : 0 < 1 / Real.sqrt ((m : ℝ) + 1 - k) := by positivity
    have e : lam * s + lam * s / Real.sqrt ((m : ℝ) + 1 - k) = lam * s * (1 + 1 / Real.sqrt ((m : ℝ) + 1 - k)) := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right hka.le (by linarith : (0:ℝ) ≤ 1 + 1 / Real.sqrt ((m : ℝ) + 1 - k))]
  refine ⟨Finset.prod_nonneg fun k hk => (hmem k hk).1.le, ?_⟩
  calc _ ≤ ∏ k ∈ Finset.Ioc b m, (1 + 1 / Real.sqrt ((m : ℝ) + 1 - k)) :=
        Finset.prod_le_prod (fun k hk => (hmem k hk).1.le) (fun k hk => (hmem k hk).2)
    _ ≤ Real.exp (2 * Real.sqrt ((m - b : ℕ) : ℝ)) := exp_prod m (m - b) b (by omega)
    _ ≤ _ := by
        apply Real.exp_le_exp.2
        have : ((m - b : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m b
        linarith [Real.sqrt_le_sqrt this]

lemma amgm (al a c : ℝ) (hal : 0 < al) (hc : 0 < c) (ha : 0 ≤ a) :
    2 * Real.sqrt (al * a) ≤ c * a + al / c := by
  set u := Real.sqrt (al * a) with hu
  have hu2 : u ^ 2 = al * a := Real.sq_sqrt (by positivity)
  have h1 : 2 * c * u ≤ c ^ 2 * a + al := by
    have : al * (2 * c * u) ≤ al * (c ^ 2 * a + al) := by nlinarith [sq_nonneg (c * u - al)]
    exact le_of_mul_le_mul_left this hal
  rw [show c * a + al / c = (c ^ 2 * a + al) / c by field_simp]
  rw [le_div_iff₀ hc]; nlinarith

lemma total (s lam alpha : ℝ) (m : ℕ) (hs : 0 < s) (hl : 0 < lam) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (hA : 64 / (alpha - 1) ^ 3 ≤ lam * s) (hA2 : 8 / (alpha - 1) ≤ lam * s)
    (hm1 : (m : ℝ) ≤ alpha * (lam * s)) (hm2 : alpha * (lam * s) < (m : ℝ) + 1)
    (q1 q2 : ℝ) (h1 : lam * s ≤ q1) (h12 : q1 < q2) (h2 : q2 ≤ (m : ℝ))
    (r1 : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q1 = 1)
    (r2 : TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m q2 = 1) :
    (∏ k ∈ Finset.Ioc ⌊q1⌋₊ m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      = (∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)) *
        (∏ k ∈ Finset.Ioc ⌊q2⌋₊ m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ))) ∧
    0 < ∏ k ∈ Finset.Ioc ⌊q1⌋₊ m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ) ∧
    ∏ k ∈ Finset.Ioc ⌊q1⌋₊ m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)
      ≤ Real.exp (-((alpha - 1) ^ 2 / 128 * (lam * s)) + ((alpha - 1) / 8 + 128 * alpha / (alpha - 1) ^ 2)) := by
  obtain ⟨hP0, hP⟩ := key s lam alpha m hs hl ha1 ha2 hA hA2 hm1 hm2 q1 q2 h1 h12 h2 r1 r2
  have ha0 : 0 < lam * s := mul_pos hl hs
  have hq1 : 0 < q1 := by linarith
  have hf12 : ⌊q1⌋₊ ≤ ⌊q2⌋₊ := Nat.floor_le_floor h12.le
  have hf2m : ⌊q2⌋₊ ≤ m := Nat.floor_le_of_le h2
  have hsplit := Finset.prod_Ioc_consecutive
    (fun k : ℕ => TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)) hf12 hf2m
  obtain ⟨hQ0, hQ⟩ := Qbound s lam hs hl m ⌊q2⌋₊ hf2m (fun k hk => by
    have := Nat.lt_of_floor_lt hk
    linarith)
  refine ⟨hsplit.symm, ?_, ?_⟩
  · exact Finset.prod_pos fun k hk => by
      rw [Finset.mem_Ioc] at hk
      exact rho_pos_of_le s lam hs hl m k (by omega) hk.2
  · rw [← hsplit]
    set d := alpha - 1 with hd
    have hd0 : 0 < d := by linarith
    have hn : (d * (lam * s) / 8 : ℝ) < ⌊d * (lam * s) / 8⌋₊ + 1 := Nat.lt_floor_add_one _
    have hpow : (1 - d / 8) ^ ⌊d * (lam * s) / 8⌋₊ ≤ Real.exp (-(d / 8) * (⌊d * (lam * s) / 8⌋₊ : ℕ)) := by
      have e1 : 1 - d / 8 ≤ Real.exp (-(d / 8)) := by
        linarith [Real.add_one_le_exp (-(d / 8))]
      calc (1 - d / 8) ^ ⌊d * (lam * s) / 8⌋₊ ≤ Real.exp (-(d / 8)) ^ ⌊d * (lam * s) / 8⌋₊ :=
            pow_le_pow_left₀ (by linarith) e1 _
        _ = _ := by rw [← Real.exp_nat_mul]; ring_nf
    have hsq : 2 * Real.sqrt (m : ℝ) ≤ d ^ 2 / 128 * (lam * s) + 128 * alpha / d ^ 2 := by
      have := Real.sqrt_le_sqrt hm1
      have h3 := amgm alpha (lam * s) (d ^ 2 / 128) (by linarith) (by positivity) ha0.le
      have e : alpha / (d ^ 2 / 128) = 128 * alpha / d ^ 2 := by field_simp
      rw [e] at h3
      linarith
    calc (∏ k ∈ Finset.Ioc ⌊q1⌋₊ ⌊q2⌋₊, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ)) *
          (∏ k ∈ Finset.Ioc ⌊q2⌋₊ m, TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam m (k : ℝ))
        ≤ Real.exp (-(d / 8) * (⌊d * (lam * s) / 8⌋₊ : ℕ)) * Real.exp (2 * Real.sqrt (m : ℝ)) :=
          mul_le_mul (hP.trans hpow) hQ hQ0 (Real.exp_pos _).le
      _ = Real.exp (-(d / 8) * (⌊d * (lam * s) / 8⌋₊ : ℕ) + 2 * Real.sqrt (m : ℝ)) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have : d / 8 * (d * (lam * s) / 8) ≤ d / 8 * ((⌊d * (lam * s) / 8⌋₊ : ℕ) + 1) :=
            mul_le_mul_of_nonneg_left hn.le (by linarith)
          nlinarith

theorem main (s alpha : ℝ) (hs : 0 < s) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (q1 q2 : ℝ → ℝ)
    (hq : ∀ᶠ lam in Filter.atTop,
      lam * s ≤ q1 lam ∧ q1 lam < q2 lam ∧ q2 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q1 lam) = 1 ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q2 lam) = 1) :
    (∀ᶠ lam in Filter.atTop,
      TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊q1 lam⌋₊ /
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) =
        1 / ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ∧
      1 / ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) =
        1 / ((∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ ⌊q2 lam⌋₊,
            TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)) *
          (∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
            TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)))) ∧
    Filter.Tendsto
      (fun lam : ℝ =>
        TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊q1 lam⌋₊ /
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam))
      Filter.atTop Filter.atTop := by
  have hd : 0 < alpha - 1 := by linarith
  have hbig : ∀ᶠ lam : ℝ in Filter.atTop,
      max (64 / (alpha - 1) ^ 3) (8 / (alpha - 1)) ≤ lam * s ∧ 0 < lam := by
    have : Filter.Tendsto (fun lam : ℝ => lam * s) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hs
    exact (this.eventually_ge_atTop _).and (Filter.eventually_gt_atTop 0)
  have hall : ∀ᶠ lam : ℝ in Filter.atTop,
      (TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊q1 lam⌋₊ /
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) =
        1 / ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ∧
      1 / ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) =
        1 / ((∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ ⌊q2 lam⌋₊,
            TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)) *
          (∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
            TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)))) ∧
      (0 < ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ∧
        ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)
          ≤ Real.exp (-((alpha - 1) ^ 2 / 128 * (lam * s)) + ((alpha - 1) / 8 + 128 * alpha / (alpha - 1) ^ 2))) := by
    filter_upwards [hq, hbig] with lam h hb
    obtain ⟨h1, h12, h2, r1, r2⟩ := h
    have hm1 : ((TeleDriving.ScarceFleet.mLam alpha s lam : ℕ) : ℝ) ≤ alpha * (lam * s) := by
      unfold TeleDriving.ScarceFleet.mLam
      have := Nat.floor_le (show 0 ≤ alpha * lam * s by have := hb.2; positivity)
      linarith
    have hm2 : alpha * (lam * s) < ((TeleDriving.ScarceFleet.mLam alpha s lam : ℕ) : ℝ) + 1 := by
      unfold TeleDriving.ScarceFleet.mLam
      have := Nat.lt_floor_add_one (alpha * lam * s)
      linarith
    obtain ⟨t1, t2, t3⟩ := total s lam alpha _ hs hb.2 ha1 ha2 (le_trans (le_max_left _ _) hb.1)
      (le_trans (le_max_right _ _) hb.1) hm1 hm2 _ _ h1 h12 h2 r1 r2
    have hf1 : ⌊q1 lam⌋₊ ≤ TeleDriving.ScarceFleet.mLam alpha s lam :=
      Nat.floor_le_of_le (by linarith)
    refine ⟨⟨?_, by rw [t1]⟩, t2, t3⟩
    apply ratio_eq _ _ _ _ _ hf1
    intro k hk
    rw [Finset.mem_Icc] at hk
    exact rho_pos_of_le s lam hs hb.2 _ k hk.1 hk.2
  refine ⟨hall.mono fun lam h => h.1, ?_⟩
  set R : ℝ → ℝ := fun lam => ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) with hR
  have hc : 0 < (alpha - 1) ^ 2 / 128 := by positivity
  have hU : Filter.Tendsto (fun lam : ℝ => Real.exp (-((alpha - 1) ^ 2 / 128 * (lam * s)) + ((alpha - 1) / 8 + 128 * alpha / (alpha - 1) ^ 2)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun lam : ℝ => lam * s) Filter.atTop Filter.atTop :=
      Filter.tendsto_id.atTop_mul_const hs
    have h1 := (h0.const_mul_atTop hc)
    have h2 := (Filter.tendsto_neg_atTop_atBot.comp h1).atBot_add
      (tendsto_const_nhds (x := (alpha - 1) / 8 + 128 * alpha / (alpha - 1) ^ 2))
    exact Real.tendsto_exp_atBot.comp h2
  have hRt : Filter.Tendsto R Filter.atTop (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, hall.mono fun lam h => h.2.1⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
      (hall.mono fun lam h => h.2.1.le) (hall.mono fun lam h => h.2.2)
  have hinv := tendsto_inv_nhdsGT_zero.comp hRt
  refine hinv.congr' (hall.mono fun lam h => ?_)
  simp only [Function.comp, hR]
  rw [h.1.1, one_div]

end TeleDriving.AsymIntermediate

theorem solution (s alpha : ℝ) (hs : 0 < s) (ha1 : 1 < alpha) (ha2 : alpha < 2)
    (q1 q2 : ℝ → ℝ)
    (hq : ∀ᶠ lam in Filter.atTop,
      lam * s ≤ q1 lam ∧ q1 lam < q2 lam ∧ q2 lam ≤ (TeleDriving.ScarceFleet.mLam alpha s lam : ℝ) ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q1 lam) = 1 ∧
      TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (q2 lam) = 1) :
    (∀ᶠ lam in Filter.atTop,
      TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊q1 lam⌋₊ /
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) =
        1 / ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) ∧
      1 / ∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
          TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ) =
        1 / ((∏ k ∈ Finset.Ioc ⌊q1 lam⌋₊ ⌊q2 lam⌋₊,
            TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)) *
          (∏ k ∈ Finset.Ioc ⌊q2 lam⌋₊ (TeleDriving.ScarceFleet.mLam alpha s lam),
            TeleDriving.ScarceFleet.rho (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (k : ℝ)))) ∧
    Filter.Tendsto
      (fun lam : ℝ =>
        TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) ⌊q1 lam⌋₊ /
          TeleDriving.ScarceFleet.piMN (TeleDriving.ScarceFleet.muBesbes s) lam (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam) (TeleDriving.ScarceFleet.mLam alpha s lam))
      Filter.atTop Filter.atTop :=
  TeleDriving.AsymIntermediate.main s alpha hs ha1 ha2 q1 q2 hq
