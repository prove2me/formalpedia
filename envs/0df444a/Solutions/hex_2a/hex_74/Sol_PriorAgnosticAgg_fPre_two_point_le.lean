-- Prove2me | solution 1 for PriorAgnosticAgg.fPre_two_point_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:26:53.855802+00:00
-- url     : https://prove2.me/submissions/8c90d5ff-d276-4e33-892e-b0f95ed176c4

import Mathlib
import Definitions.hex_21.hex_e8.Def_PriorAgnosticAgg_fPre


namespace PriorAgnosticAgg.FPChk

/-! Exact integer box checker (scale `S = 2^20`, all box corners are integers `k`, meaning `k / S`). -/

def H : Int := 2 ^ 19
def S : Int := 2 * H

def Pm (t0 t1 : Int) : Int := min (t0 * (S - t0)) (t1 * (S - t1))
def Px (t0 t1 : Int) : Int :=
  if 2 * t1 ≤ S then t1 * (S - t1) else if S ≤ 2 * t0 then t0 * (S - t0) else H * H
def dm (y0 y1 t0 t1 : Int) : Int := max (max (y1 - t0) (t1 - y0)) 0

def okA (y0 y1 t0 t1 : Int) : Bool :=
  decide (0 < y0) && decide (y0 ≤ y1) && decide (2 * y1 ≤ S) && decide (0 ≤ t0) && decide (t0 ≤ t1) &&
  decide (t1 ≤ S) &&
  (decide (2 * S < 5 * (t0 - y1)) ||
    decide (y1 * dm y0 y1 t0 t1 ^ 2 * t1 * (S - t0) ^ 2 * 100000 ≤
      2254 * (Pm t0 t1 + y0 * (S - y0)) ^ 2 * S ^ 2))

def LmN (y0 y1 t0 : Int) : Int :=
  2254 * S ^ 3 + 500 * min ((H - y1) * (62 * S + 100 * (H - y1)) * (t0 - y1))
    ((H - y0) * (62 * S + 100 * (H - y0)) * (t0 - y1))

def rt (x : Int) : Int := ((Int.toNat x).sqrt : Int)

def okB (y0 y1 t0 t1 : Int) : Bool :=
  decide (0 < y0) && decide (y0 ≤ y1) && decide (y1 ≤ H) && decide (0 ≤ t0) && decide (t0 ≤ t1) &&
  decide (t1 ≤ S) && decide (0 ≤ LmN y0 y1 t0) &&
  (decide (2 * S < 5 * (t0 - y1)) || decide (2 * S < 5 * (y0 - t1)) ||
    decide (100000 * dm y0 y1 t0 t1 ^ 2 * Px t0 t1 ^ 2 * S ≤
      LmN y0 y1 t0 * (Pm t0 t1 + y0 * (S - y0)) ^ 2)) &&
  ((decide (5 * (t1 - y0) ≤ 2 * S) && decide (5 * (y1 - t0) ≤ 2 * S)) ||
    decide (100000 * dm y0 y1 t0 t1 ^ 2 * Px t0 t1 * S ≤
      LmN y0 y1 t0 * (rt (Pm t0 t1) + rt (y0 * (S - y0))) ^ 2))

def chk (ok : Int → Int → Int → Int → Bool) : Nat → Int → Int → Int → Int → Bool
  | 0, y0, y1, t0, t1 => ok y0 y1 t0 t1
  | n + 1, y0, y1, t0, t1 => ok y0 y1 t0 t1 ||
      (if t1 - t0 ≤ y1 - y0 then
        chk ok n y0 ((y0 + y1) / 2) t0 t1 && chk ok n ((y0 + y1) / 2) y1 t0 t1
      else chk ok n y0 y1 t0 ((t0 + t1) / 2) && chk ok n y0 y1 ((t0 + t1) / 2) t1)

theorem chkA_ok : chk okA 40 (2 ^ 15) (23 * 2 ^ 14) 0 S = true := by decide +kernel

theorem chkB_ok : chk okB 40 (23 * 2 ^ 14) H 0 S = true := by decide +kernel

end PriorAgnosticAgg.FPChk


namespace PriorAgnosticAgg.FPChk

theorem chk_sound (ok : Int → Int → Int → Int → Bool) (R : ℝ → ℝ → Prop)
    (hok : ∀ y0 y1 t0 t1 : Int, ok y0 y1 t0 t1 = true →
      ∀ y t : ℝ, (y0:ℝ) ≤ y → y ≤ y1 → (t0:ℝ) ≤ t → t ≤ t1 → R y t) :
    ∀ n y0 y1 t0 t1, chk ok n y0 y1 t0 t1 = true →
      ∀ y t : ℝ, (y0:ℝ) ≤ y → y ≤ y1 → (t0:ℝ) ≤ t → t ≤ t1 → R y t := by
  intro n
  induction n with
  | zero => intro y0 y1 t0 t1 h; exact hok _ _ _ _ h
  | succ n ih =>
    intro y0 y1 t0 t1 h y t h1 h2 h3 h4
    simp only [chk, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hok _ _ _ _ h y t h1 h2 h3 h4
    · split_ifs at h with hc
      · rw [Bool.and_eq_true] at h
        rcases le_total y (((y0 + y1) / 2 : Int) : ℝ) with hy | hy
        · exact ih _ _ _ _ h.1 y t h1 hy h3 h4
        · exact ih _ _ _ _ h.2 y t hy h2 h3 h4
      · rw [Bool.and_eq_true] at h
        rcases le_total t (((t0 + t1) / 2 : Int) : ℝ) with ht | ht
        · exact ih _ _ _ _ h.1 y t h1 h2 h3 ht
        · exact ih _ _ _ _ h.2 y t h1 h2 ht h4

/-! ## Real lemmas in scaled coordinates -/

lemma Pmin_le (S t t0 t1 : ℝ) (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    min (t0 * (S - t0)) (t1 * (S - t1)) ≤ t * (S - t) := by
  rcases le_total (t + t0) S with h | h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

lemma le_Pmax (Hh t t0 t1 : ℝ) (h0 : t0 ≤ t) (h1 : t ≤ t1) :
    t * (2 * Hh - t) ≤ (if 2 * t1 ≤ 2 * Hh then t1 * (2 * Hh - t1)
      else if 2 * Hh ≤ 2 * t0 then t0 * (2 * Hh - t0) else Hh * Hh) := by
  split_ifs with ha hb
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (t - Hh)]

lemma abs_le_dm (y t y0 y1 t0 t1 : ℝ) (hy0 : y0 ≤ y) (hy1 : y ≤ y1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1) :
    (t - y) ^ 2 ≤ (max (max (y1 - t0) (t1 - y0)) 0) ^ 2 := by
  have h1 : t - y ≤ max (max (y1 - t0) (t1 - y0)) 0 :=
    (by linarith : t - y ≤ t1 - y0).trans ((le_max_right _ _).trans (le_max_left _ _))
  have h2 : y - t ≤ max (max (y1 - t0) (t1 - y0)) 0 :=
    (by linarith : y - t ≤ y1 - t0).trans ((le_max_left _ _).trans (le_max_left _ _))
  have h3 : 0 ≤ max (max (y1 - t0) (t1 - y0)) (0:ℝ) := le_max_right _ _
  nlinarith

lemma Q_mono (S y y0 : ℝ) (h0 : y0 ≤ y) (h1 : y + y0 ≤ S) : y0 * (S - y0) ≤ y * (S - y) := by
  nlinarith


lemma nearA_sc (S y t y1 t0 t1 d pm q0 : ℝ) (hy : 0 ≤ y) (hy1 : y ≤ y1) (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (ht : 0 ≤ t) (htS : t ≤ S) (hd : (t - y) ^ 2 ≤ d ^ 2) (hpm : pm ≤ t * (S - t)) (hpm0 : 0 ≤ pm)
    (hq : q0 ≤ y * (S - y)) (hq0 : 0 ≤ q0)
    (H : y1 * d ^ 2 * t1 * (S - t0) ^ 2 * 100000 ≤ 2254 * (pm + q0) ^ 2 * S ^ 2) :
    y * (t - y) ^ 2 * t * (S - t) ^ 2 * 100000 ≤ 2254 * (t * (S - t) + y * (S - y)) ^ 2 * S ^ 2 := by
  have e1 : (S - t) ^ 2 ≤ (S - t0) ^ 2 := by nlinarith
  have hy1' : 0 ≤ y1 := by linarith
  have ht1' : 0 ≤ t1 := by linarith
  calc y * (t - y) ^ 2 * t * (S - t) ^ 2 * 100000 ≤ y1 * d ^ 2 * t1 * (S - t0) ^ 2 * 100000 := by
        gcongr
        all_goals first | positivity | exact mul_nonneg (mul_nonneg hy1' (sq_nonneg _)) ht1' | exact mul_nonneg hy1' (sq_nonneg _) | linarith
    _ ≤ 2254 * (pm + q0) ^ 2 * S ^ 2 := H
    _ ≤ _ := by gcongr

lemma cS : ((S : Int) : ℝ) = 2 ^ 20 := by norm_num [S, H]
lemma cH : ((H : Int) : ℝ) = 2 ^ 19 := by norm_num [H]

/-- target of region A in scaled coordinates -/
def RA (y t : ℝ) : Prop :=
  5 * |t - y| ≤ 2 * ((S : Int) : ℝ) → 0 ≤ t → t ≤ ((S : Int) : ℝ) →
    y * (t - y) ^ 2 * t * (((S : Int) : ℝ) - t) ^ 2 * 100000 ≤
      2254 * (t * (((S : Int) : ℝ) - t) + y * (((S : Int) : ℝ) - y)) ^ 2 * ((S : Int) : ℝ) ^ 2

theorem okA_sound : ∀ y0 y1 t0 t1 : Int, okA y0 y1 t0 t1 = true →
    ∀ y t : ℝ, (y0:ℝ) ≤ y → y ≤ y1 → (t0:ℝ) ≤ t → t ≤ t1 → RA y t := by
  intro y0 y1 t0 t1 h y t hy0 hy1 ht0 ht1 hnear ht htS
  simp only [okA, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := h
  have c1 : (0:ℝ) < y0 := by exact_mod_cast a1
  have c3 : 2 * (y1:ℝ) ≤ (S:Int) := by exact_mod_cast a3
  have c4 : (0:ℝ) ≤ t0 := by exact_mod_cast a4
  have c5 : (t0:ℝ) ≤ t1 := by exact_mod_cast a5
  have c6 : (t1:ℝ) ≤ (S:Int) := by exact_mod_cast a6
  have c2 : (y0:ℝ) ≤ y1 := by exact_mod_cast a2
  rcases a7 with far | big
  · have : 2 * ((S:Int):ℝ) < 5 * ((t0:ℝ) - y1) := by exact_mod_cast far
    have := le_abs_self (t - y)
    linarith
  · simp only [dm, Pm] at big
    have hb : (((y1 * (max (max (y1 - t0) (t1 - y0)) 0) ^ 2 * t1 * (S - t0) ^ 2 * 100000 : Int)) : ℝ) ≤
        ((2254 * (min (t0 * (S - t0)) (t1 * (S - t1)) + y0 * (S - y0)) ^ 2 * S ^ 2 : Int) : ℝ) := by
      exact_mod_cast big
    push_cast at hb
    have hS0 : (0:ℝ) ≤ ((S:Int):ℝ) := by rw [cS]; norm_num
    refine nearA_sc _ y t y1 t0 t1 _ _ _ (by linarith) hy1 ht0 ht1 ht htS
      (abs_le_dm y t y0 y1 t0 t1 hy0 hy1 ht0 ht1) (Pmin_le _ t t0 t1 ht0 ht1)
      (le_min (mul_nonneg c4 (by linarith)) (mul_nonneg (by linarith) (by linarith)))
      (Q_mono _ y y0 hy0 (by linarith)) (mul_nonneg c1.le (by linarith)) hb

lemma Px_ge (t0 t1 : Int) (t : ℝ) (h0 : (t0:ℝ) ≤ t) (h1 : t ≤ t1) :
    t * (((S:Int):ℝ) - t) ≤ ((Px t0 t1 : Int) : ℝ) := by
  have hS : ((S:Int):ℝ) = 2 * ((H:Int):ℝ) := by rw [cS, cH]; norm_num
  unfold Px
  split_ifs with ha hb
  · have : 2 * (t1:ℝ) ≤ (S:Int) := by exact_mod_cast ha
    push_cast; nlinarith
  · have : ((S:Int):ℝ) ≤ 2 * (t0:ℝ) := by exact_mod_cast hb
    push_cast; nlinarith
  · push_cast; rw [hS]; nlinarith [sq_nonneg (t - (H:Int))]

lemma rt_spec (x : Int) (hx : 0 ≤ x) : 0 ≤ ((rt x : Int) : ℝ) ∧ ((rt x : Int) : ℝ) ^ 2 ≤ (x : ℝ) := by
  unfold rt
  refine ⟨by positivity, ?_⟩
  have h1 : (x.toNat.sqrt) ^ 2 ≤ x.toNat := Nat.sqrt_le' _
  have h2 : ((x.toNat : ℤ) : ℝ) = (x : ℝ) := by rw [Int.toNat_of_nonneg hx]
  have h3 : (((x.toNat.sqrt) ^ 2 : ℕ) : ℝ) ≤ ((x.toNat : ℕ) : ℝ) := by exact_mod_cast h1
  push_cast at h3 ⊢
  rw [← h2]; exact_mod_cast h3

/-- slope term lower bound (scaled) -/
lemma LmN_le (y0 y1 t0 : Int) (y t : ℝ) (hy0 : (y0:ℝ) ≤ y) (hy1 : y ≤ y1) (hyH : (y1:ℝ) ≤ (H:Int))
    (ht0 : (t0:ℝ) ≤ t) :
    ((LmN y0 y1 t0 : Int) : ℝ) ≤ 2254 * ((S:Int):ℝ) ^ 3 +
      500 * ((((H:Int):ℝ) - y) * (62 * ((S:Int):ℝ) + 100 * (((H:Int):ℝ) - y)) * (t - y)) := by
  unfold LmN
  push_cast
  have hS : (0:ℝ) ≤ ((S:Int):ℝ) := by rw [cS]; norm_num
  set Hh := ((H:Int):ℝ)
  set SS := ((S:Int):ℝ)
  have e1 : (Hh - y1) * (62 * SS + 100 * (Hh - y1)) ≤ (Hh - y) * (62 * SS + 100 * (Hh - y)) := by
    nlinarith
  have e0 : (Hh - y) * (62 * SS + 100 * (Hh - y)) ≤ (Hh - y0) * (62 * SS + 100 * (Hh - y0)) := by
    nlinarith
  have pos : 0 ≤ (Hh - y) * (62 * SS + 100 * (Hh - y)) := by
    apply mul_nonneg <;> nlinarith
  have k : (Hh - y) * (62 * SS + 100 * (Hh - y)) * (t0 - y1) ≤
      (Hh - y) * (62 * SS + 100 * (Hh - y)) * (t - y) := by
    apply mul_le_mul_of_nonneg_left _ pos; linarith
  have m : min ((Hh - y1) * (62 * SS + 100 * (Hh - y1)) * (t0 - y1))
      ((Hh - y0) * (62 * SS + 100 * (Hh - y0)) * (t0 - y1)) ≤
      (Hh - y) * (62 * SS + 100 * (Hh - y)) * (t0 - y1) := by
    rcases le_total 0 ((t0:ℝ) - y1) with hd | hd
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right e1 hd)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right e0 hd)
  linarith

lemma nearB_sc (S y t d pm px q0 L0 L : ℝ) (hS : 0 ≤ S) (hP : 0 ≤ t * (S - t)) (hQ : 0 ≤ y * (S - y))
    (hd : (t - y) ^ 2 ≤ d ^ 2) (hpm : pm ≤ t * (S - t)) (hpm0 : 0 ≤ pm) (hpx : t * (S - t) ≤ px)
    (hq : q0 ≤ y * (S - y)) (hq0 : 0 ≤ q0) (hL : L0 ≤ L) (hL0 : 0 ≤ L0)
    (H : 100000 * d ^ 2 * px ^ 2 * S ≤ L0 * (pm + q0) ^ 2) :
    (t - y) ^ 2 * (t * (S - t)) ^ 2 * 100000 * S ≤ L * (t * (S - t) + y * (S - y)) ^ 2 := by
  have e1 : (t * (S - t)) ^ 2 ≤ px ^ 2 := by nlinarith
  calc (t - y) ^ 2 * (t * (S - t)) ^ 2 * 100000 * S ≤ 100000 * d ^ 2 * px ^ 2 * S := by
        have := mul_le_mul hd e1 (by positivity) (sq_nonneg d)
        nlinarith
    _ ≤ L0 * (pm + q0) ^ 2 := H
    _ ≤ L0 * (t * (S - t) + y * (S - y)) ^ 2 := by gcongr
    _ ≤ L * (t * (S - t) + y * (S - y)) ^ 2 := by gcongr

lemma farB_sc (S y t d px rp rq L0 L : ℝ) (hS : 0 ≤ S) (hP : 0 ≤ t * (S - t)) (hQ : 0 ≤ y * (S - y))
    (hd : (t - y) ^ 2 ≤ d ^ 2) (hpx : t * (S - t) ≤ px) (hrp : 0 ≤ rp) (hrp2 : rp ^ 2 ≤ t * (S - t))
    (hrq : 0 ≤ rq) (hrq2 : rq ^ 2 ≤ y * (S - y)) (hL : L0 ≤ L) (hL0 : 0 ≤ L0)
    (H : 100000 * d ^ 2 * px * S ≤ L0 * (rp + rq) ^ 2) :
    (t - y) ^ 2 * (t * (S - t)) * 100000 * S ≤
      L * (Real.sqrt (t * (S - t)) + Real.sqrt (y * (S - y))) ^ 2 := by
  have a1 : rp ≤ Real.sqrt (t * (S - t)) := Real.le_sqrt_of_sq_le hrp2
  have a2 : rq ≤ Real.sqrt (y * (S - y)) := Real.le_sqrt_of_sq_le hrq2
  calc (t - y) ^ 2 * (t * (S - t)) * 100000 * S ≤ 100000 * d ^ 2 * px * S := by
        have := mul_le_mul hd hpx hP (sq_nonneg d)
        nlinarith
    _ ≤ L0 * (rp + rq) ^ 2 := H
    _ ≤ L0 * (Real.sqrt (t * (S - t)) + Real.sqrt (y * (S - y))) ^ 2 := by gcongr
    _ ≤ L * (Real.sqrt (t * (S - t)) + Real.sqrt (y * (S - y))) ^ 2 := by gcongr

/-- scaled slope coefficient `100000 S^3 (B_lo + s(y)(t - y))` -/
noncomputable def coefB (y t : ℝ) : ℝ :=
  2254 * ((S:Int):ℝ) ^ 3 +
      500 * ((((H:Int):ℝ) - y) * (62 * ((S:Int):ℝ) + 100 * (((H:Int):ℝ) - y)) * (t - y))

def RB (y t : ℝ) : Prop :=
  0 ≤ t → t ≤ ((S:Int):ℝ) →
    (5 * |t - y| ≤ 2 * ((S:Int):ℝ) →
      (t - y) ^ 2 * (t * (((S:Int):ℝ) - t)) ^ 2 * 100000 * ((S:Int):ℝ) ≤
        coefB y t * (t * (((S:Int):ℝ) - t) + y * (((S:Int):ℝ) - y)) ^ 2) ∧
    (2 * ((S:Int):ℝ) < 5 * |t - y| →
      (t - y) ^ 2 * (t * (((S:Int):ℝ) - t)) * 100000 * ((S:Int):ℝ) ≤
        coefB y t * (Real.sqrt (t * (((S:Int):ℝ) - t)) + Real.sqrt (y * (((S:Int):ℝ) - y))) ^ 2)

theorem okB_sound : ∀ y0 y1 t0 t1 : Int, okB y0 y1 t0 t1 = true →
    ∀ y t : ℝ, (y0:ℝ) ≤ y → y ≤ y1 → (t0:ℝ) ≤ t → t ≤ t1 → RB y t := by
  intro y0 y1 t0 t1 h y t hy0 hy1 ht0 ht1 ht htS
  simp only [okB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩, a8⟩, a9⟩ := h
  have c1 : (0:ℝ) < y0 := by exact_mod_cast a1
  have c2 : (y0:ℝ) ≤ y1 := by exact_mod_cast a2
  have c3 : (y1:ℝ) ≤ (H:Int) := by exact_mod_cast a3
  have c4 : (0:ℝ) ≤ t0 := by exact_mod_cast a4
  have c5 : (t0:ℝ) ≤ t1 := by exact_mod_cast a5
  have c6 : (t1:ℝ) ≤ (S:Int) := by exact_mod_cast a6
  have c7 : (0:ℝ) ≤ ((LmN y0 y1 t0 : Int) : ℝ) := by exact_mod_cast a7
  have hSH : ((S:Int):ℝ) = 2 * ((H:Int):ℝ) := by rw [cS, cH]; norm_num
  have hS0 : (0:ℝ) ≤ ((S:Int):ℝ) := by rw [cS]; norm_num
  have hL := LmN_le y0 y1 t0 y t hy0 hy1 c3 ht0
  have hP : 0 ≤ t * (((S:Int):ℝ) - t) := mul_nonneg ht (by linarith)
  have hQ : 0 ≤ y * (((S:Int):ℝ) - y) := mul_nonneg (by linarith) (by linarith)
  have hd := abs_le_dm y t y0 y1 t0 t1 hy0 hy1 ht0 ht1
  have hpm := Pmin_le (((S:Int):ℝ)) t t0 t1 ht0 ht1
  have hpm0 : 0 ≤ min ((t0:ℝ) * (((S:Int):ℝ) - t0)) ((t1:ℝ) * (((S:Int):ℝ) - t1)) :=
    le_min (mul_nonneg c4 (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hq := Q_mono (((S:Int):ℝ)) y y0 hy0 (by linarith)
  have hq0 : 0 ≤ (y0:ℝ) * (((S:Int):ℝ) - y0) := mul_nonneg c1.le (by linarith)
  have hpx := Px_ge t0 t1 t ht0 ht1
  refine ⟨fun hnear => ?_, fun hfar => ?_⟩
  · rcases a8 with (f1 | f2) | big
    · have : 2 * ((S:Int):ℝ) < 5 * ((t0:ℝ) - y1) := by exact_mod_cast f1
      have := le_abs_self (t - y); linarith
    · have : 2 * ((S:Int):ℝ) < 5 * ((y0:ℝ) - t1) := by exact_mod_cast f2
      have := neg_abs_le (t - y); linarith
    · simp only [dm, Pm] at big
      have hb : ((100000 * (max (max (y1 - t0) (t1 - y0)) 0) ^ 2 * Px t0 t1 ^ 2 * S : Int) : ℝ) ≤
          ((LmN y0 y1 t0 * (min (t0 * (S - t0)) (t1 * (S - t1)) + y0 * (S - y0)) ^ 2 : Int) : ℝ) := by
        exact_mod_cast big
      push_cast at hb
      exact nearB_sc _ y t _ _ _ _ _ _ hS0 hP hQ hd hpm hpm0 hpx hq hq0 hL c7 hb
  · rcases a9 with ⟨v1, v2⟩ | big
    · have e1 : 5 * ((t1:ℝ) - y0) ≤ 2 * ((S:Int):ℝ) := by exact_mod_cast v1
      have e2 : 5 * ((y1:ℝ) - t0) ≤ 2 * ((S:Int):ℝ) := by exact_mod_cast v2
      have : |t - y| ≤ max (t1 - y0 : ℝ) (y1 - t0) := by
        rw [abs_le]; constructor
        · have := le_max_right ((t1:ℝ) - y0) (y1 - t0); linarith
        · have := le_max_left ((t1:ℝ) - y0) (y1 - t0); linarith
      rcases le_total ((t1:ℝ) - y0) (y1 - t0) with hm | hm
      · rw [max_eq_right hm] at this; linarith
      · rw [max_eq_left hm] at this; linarith
    · simp only [dm] at big
      have hb : ((100000 * (max (max (y1 - t0) (t1 - y0)) 0) ^ 2 * Px t0 t1 * S : Int) : ℝ) ≤
          ((LmN y0 y1 t0 * (rt (Pm t0 t1) + rt (y0 * (S - y0))) ^ 2 : Int) : ℝ) := by
        exact_mod_cast big
      push_cast at hb
      have hPm0 : 0 ≤ Pm t0 t1 := by
        unfold Pm; exact le_min (mul_nonneg a4 (by linarith)) (mul_nonneg (by linarith) (by linarith))
      have hQ0 : 0 ≤ y0 * (S - y0) := mul_nonneg a1.le (by
        have : (2:Int) * H = S := rfl
        linarith)
      obtain ⟨r1, r2⟩ := rt_spec _ hPm0
      obtain ⟨r3, r4⟩ := rt_spec _ hQ0
      have r2' : ((rt (Pm t0 t1) : Int) : ℝ) ^ 2 ≤ t * (((S:Int):ℝ) - t) := by
        refine r2.trans ?_
        unfold Pm; push_cast; exact hpm
      have r4' : ((rt (y0 * (S - y0)) : Int) : ℝ) ^ 2 ≤ y * (((S:Int):ℝ) - y) := by
        refine r4.trans ?_
        push_cast; exact hq
      exact farB_sc _ y t _ _ _ _ _ _ hS0 hP hQ hd hpx r1 r2' r3 r4' hL c7 hb

end PriorAgnosticAgg.FPChk


namespace PriorAgnosticAgg.FPChk
open PriorAgnosticAgg

lemma fPre_near (y t : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : |y - t| ≤ 0.4) :
    fPre y t - t = (y - t) * (t * (1 - t)) / (t * (1 - t) + y * (1 - y)) := by
  have hP : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hQ : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
  have n1 : (1 - y) ≠ 0 := by linarith
  have n2 : (1 - t) ≠ 0 := by linarith
  have n3 : y ≠ 0 := hy0.ne'
  have n4 : t ≠ 0 := ht0.ne'
  have n5 : t * (1 - t) + y * (1 - y) ≠ 0 := by positivity
  unfold fPre precision
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith), if_neg (by intro h; rcases h with h | h <;> linarith),
    if_pos h]
  field_simp
  ring

lemma fPre_far (y t : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (ht0 : 0 < t) (ht1 : t < 1)
    (h : ¬ |y - t| ≤ 0.4) :
    fPre y t - t = (y - t) * Real.sqrt (t * (1 - t)) /
      (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) := by
  have hP : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.2 (mul_pos ht0 (by linarith))
  have hQ : 0 < Real.sqrt (y * (1 - y)) := Real.sqrt_pos.2 (mul_pos hy0 (by linarith))
  unfold fPre precision
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith), if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg h]
  rw [one_div, one_div, Real.sqrt_inv, Real.sqrt_inv]
  field_simp
  ring

lemma fPre_0l (t : ℝ) (ht : t < 1) : fPre 0 t = 0 := by
  unfold fPre; rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith), if_pos (Or.inl le_rfl)]
lemma fPre_01 : fPre 0 1 = 1 / 2 := by
  unfold fPre; rw [if_pos (Or.inl ⟨le_rfl, le_rfl⟩)]
lemma fPre_10 : fPre 1 0 = 1 / 2 := by
  unfold fPre; rw [if_pos (Or.inr ⟨le_rfl, le_rfl⟩)]
lemma fPre_1l (t : ℝ) (ht : 0 < t) : fPre 1 t = 1 := by
  unfold fPre
  rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), if_pos (Or.inl le_rfl)]
lemma fPre_r0 (y : ℝ) (hy : y < 1) : fPre y 0 = 0 := by
  unfold fPre; rw [if_neg (by rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith), if_pos (Or.inr le_rfl)]
lemma fPre_r1 (y : ℝ) (hy : 0 < y) : fPre y 1 = 1 := by
  unfold fPre
  rw [if_neg (by rintro (⟨h, _⟩ | ⟨_, h⟩) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith), if_pos (Or.inr le_rfl)]

lemma T_compl (y t : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fPre (1 - y) (1 - t) - (1 - t)) ^ 2 = (fPre y t - t) ^ 2 := by
  rcases hy0.eq_or_lt with rfl | hy0
  · rcases ht1.eq_or_lt with rfl | ht1
    · norm_num [fPre_01, fPre_10]
    · rw [sub_zero, fPre_1l _ (by linarith), fPre_0l _ ht1]; ring
  rcases hy1.eq_or_lt with rfl | hy1
  · rcases ht0.eq_or_lt with rfl | ht0
    · norm_num [fPre_01, fPre_10]
    · rw [sub_self, fPre_0l _ (by linarith), fPre_1l _ ht0]; ring
  rcases ht0.eq_or_lt with rfl | ht0
  · rw [sub_zero, fPre_r1 _ (by linarith), fPre_r0 _ hy1]; ring
  rcases ht1.eq_or_lt with rfl | ht1
  · rw [sub_self, fPre_r0 _ (by linarith), fPre_r1 _ hy0]; ring
  have ha : |1 - y - (1 - t)| = |y - t| := by
    rw [show 1 - y - (1 - t) = t - y by ring, abs_sub_comm]
  by_cases hn : |y - t| ≤ 0.4
  · rw [fPre_near _ _ (by linarith) (by linarith) (by linarith) (by linarith) (ha ▸ hn),
      fPre_near _ _ hy0 hy1 ht0 ht1 hn]
    ring
  · rw [fPre_far _ _ (by linarith) (by linarith) (by linarith) (by linarith) (ha ▸ hn),
      fPre_far _ _ hy0 hy1 ht0 ht1 hn]
    have e1 : (1 - t) * (1 - (1 - t)) = t * (1 - t) := by ring
    have e2 : (1 - y) * (1 - (1 - y)) = y * (1 - y) := by ring
    rw [e1, e2]; ring

lemma Blo_le : (2254 / 100000 : ℝ) ≤ (5 * Real.sqrt 5 - 11) / 8 := by
  have : (2236064 / 1000000 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith

lemma regionA (y t : ℝ) (hy : 1 / 32 ≤ y) (hy' : y ≤ 23 / 64) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hn : |t - y| ≤ 2 / 5) :
    y * (t - y) ^ 2 * (t * (1 - t) ^ 2) ≤
      (5 * Real.sqrt 5 - 11) / 8 * (t * (1 - t) + y * (1 - y)) ^ 2 := by
  have h := chk_sound okA RA okA_sound 40 _ _ _ _ chkA_ok (2 ^ 20 * y) (2 ^ 20 * t)
    (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
    (by rw [cS]; linarith)
  unfold RA at h
  rw [cS] at h
  have habs : |2 ^ 20 * t - 2 ^ 20 * y| = 2 ^ 20 * |t - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 20)]
  rw [habs] at h
  have h2 := h (by linarith) (by positivity) (by linarith)
  have e1 : 2 ^ 20 * y * (2 ^ 20 * t - 2 ^ 20 * y) ^ 2 * (2 ^ 20 * t) * (2 ^ 20 - 2 ^ 20 * t) ^ 2 * 100000
      = ((2:ℝ) ^ 20) ^ 6 * (y * (t - y) ^ 2 * (t * (1 - t) ^ 2) * 100000) := by ring
  have e2 : 2254 * (2 ^ 20 * t * (2 ^ 20 - 2 ^ 20 * t) + 2 ^ 20 * y * (2 ^ 20 - 2 ^ 20 * y)) ^ 2 * (2 ^ 20) ^ 2
      = ((2:ℝ) ^ 20) ^ 6 * (2254 * (t * (1 - t) + y * (1 - y)) ^ 2) := by ring
  rw [e1, e2] at h2
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  have := Blo_le
  have hY : 0 ≤ (t * (1 - t) + y * (1 - y)) ^ 2 := sq_nonneg _
  nlinarith

/-- the slope used on `[23/64, 1/2]` -/
noncomputable def slB (y : ℝ) : ℝ := (1 / 2 - y) * (31 / 100 + 1 / 2 * (1 / 2 - y))

lemma coefB_eq (y t : ℝ) : coefB (2 ^ 20 * y) (2 ^ 20 * t) =
    ((2:ℝ) ^ 20) ^ 3 * 100000 * (2254 / 100000 + slB y * (t - y)) := by
  unfold coefB slB; rw [cS, cH]; ring

lemma regionB (y t : ℝ) (hy : 23 / 64 ≤ y) (hy' : y ≤ 1 / 2) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (|t - y| ≤ 2 / 5 → (t - y) ^ 2 * (t * (1 - t)) ^ 2 ≤
      ((5 * Real.sqrt 5 - 11) / 8 + slB y * (t - y)) * (t * (1 - t) + y * (1 - y)) ^ 2) ∧
    (2 / 5 < |t - y| → (t - y) ^ 2 * (t * (1 - t)) ≤
      ((5 * Real.sqrt 5 - 11) / 8 + slB y * (t - y)) *
        (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) ^ 2) := by
  have h := chk_sound okB RB okB_sound 40 _ _ _ _ chkB_ok (2 ^ 20 * y) (2 ^ 20 * t)
    (by push_cast; linarith) (by rw [cH]; linarith) (by push_cast; linarith)
    (by rw [cS]; linarith)
  unfold RB at h
  rw [coefB_eq, cS] at h
  have habs : |2 ^ 20 * t - 2 ^ 20 * y| = 2 ^ 20 * |t - y| := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2 ^ 20)]
  rw [habs] at h
  obtain ⟨hn, hf⟩ := h (by positivity) (by linarith)
  have hB := Blo_le
  constructor
  · intro hc
    have h2 := hn (by linarith)
    have e1 : (2 ^ 20 * t - 2 ^ 20 * y) ^ 2 * (2 ^ 20 * t * (2 ^ 20 - 2 ^ 20 * t)) ^ 2 * 100000 * 2 ^ 20
        = ((2:ℝ) ^ 20) ^ 7 * (100000 * ((t - y) ^ 2 * (t * (1 - t)) ^ 2)) := by ring
    have e2 : ((2:ℝ) ^ 20) ^ 3 * 100000 * (2254 / 100000 + slB y * (t - y)) *
        (2 ^ 20 * t * (2 ^ 20 - 2 ^ 20 * t) + 2 ^ 20 * y * (2 ^ 20 - 2 ^ 20 * y)) ^ 2
        = ((2:ℝ) ^ 20) ^ 7 * (100000 * ((2254 / 100000 + slB y * (t - y)) *
          (t * (1 - t) + y * (1 - y)) ^ 2)) := by ring
    rw [e1, e2] at h2
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have hY : 0 ≤ (t * (1 - t) + y * (1 - y)) ^ 2 := sq_nonneg _
    nlinarith
  · intro hc
    have h2 := hf (by linarith)
    have r1 : Real.sqrt (2 ^ 20 * t * (2 ^ 20 - 2 ^ 20 * t)) = 2 ^ 20 * Real.sqrt (t * (1 - t)) := by
      rw [show (2:ℝ) ^ 20 * t * (2 ^ 20 - 2 ^ 20 * t) = (2 ^ 20) ^ 2 * (t * (1 - t)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have r2 : Real.sqrt (2 ^ 20 * y * (2 ^ 20 - 2 ^ 20 * y)) = 2 ^ 20 * Real.sqrt (y * (1 - y)) := by
      rw [show (2:ℝ) ^ 20 * y * (2 ^ 20 - 2 ^ 20 * y) = (2 ^ 20) ^ 2 * (y * (1 - y)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [r1, r2] at h2
    have e1 : (2 ^ 20 * t - 2 ^ 20 * y) ^ 2 * (2 ^ 20 * t * (2 ^ 20 - 2 ^ 20 * t)) * 100000 * 2 ^ 20
        = ((2:ℝ) ^ 20) ^ 5 * (100000 * ((t - y) ^ 2 * (t * (1 - t)))) := by ring
    have e2 : ((2:ℝ) ^ 20) ^ 3 * 100000 * (2254 / 100000 + slB y * (t - y)) *
        (2 ^ 20 * Real.sqrt (t * (1 - t)) + 2 ^ 20 * Real.sqrt (y * (1 - y))) ^ 2
        = ((2:ℝ) ^ 20) ^ 5 * (100000 * ((2254 / 100000 + slB y * (t - y)) *
          (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) ^ 2)) := by ring
    rw [e1, e2] at h2
    have h3 := le_of_mul_le_mul_left h2 (by positivity)
    have hY : 0 ≤ (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) ^ 2 := sq_nonneg _
    nlinarith
/-- the cubic behind the constant `(5√5-11)/8` -/
lemma cubic_nonneg (σ : ℝ) (hσ : 0 ≤ σ) :
    (1 - σ) * σ ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 2 * (1 + σ) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2 : 2 < Real.sqrt 5 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have key : (5 * Real.sqrt 5 - 11) / 2 * (1 + σ) - (1 - σ) * σ ^ 2
      = (σ - (Real.sqrt 5 - 1) / 2) ^ 2 * (σ + (Real.sqrt 5 - 2)) := by
    linear_combination (-(Real.sqrt 5)/4 + 3/4 * σ + 1) * h5
  nlinarith [key, sq_nonneg (σ - (Real.sqrt 5 - 1) / 2), mul_nonneg (sq_nonneg (σ - (Real.sqrt 5 - 1) / 2)) (show 0 ≤ σ + (Real.sqrt 5 - 2) by linarith)]

/-- the exact "far" inequality (tight at `y = (3-√5)/4`, `t = (1+√5)/4`) -/
lemma far_bound (y t : ℝ) (hy : 0 ≤ y) (hyt : y ≤ t) (ht : t ≤ 1) :
    y * (t - y) ^ 2 * (t * (1 - t)) ≤
      (5 * Real.sqrt 5 - 11) / 8 * t * (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) ^ 2 := by
  have hy1 : 0 ≤ 1 - y := by linarith
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 0 ≤ 1 - t := by linarith
  set D := Real.sqrt y with hDd
  set C := Real.sqrt (1 - y) with hCd
  set Bb := Real.sqrt t with hBd
  set A := Real.sqrt (1 - t) with hAd
  have hD : D ^ 2 = y := Real.sq_sqrt hy
  have hC : C ^ 2 = 1 - y := Real.sq_sqrt hy1
  have hB : Bb ^ 2 = t := Real.sq_sqrt ht0
  have hA : A ^ 2 = 1 - t := Real.sq_sqrt ht1
  have hD0 : 0 ≤ D := Real.sqrt_nonneg _
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hB0 : 0 ≤ Bb := Real.sqrt_nonneg _
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have e1 : Real.sqrt (t * (1 - t)) = Bb * A := Real.sqrt_mul ht0 _
  have e2 : Real.sqrt (y * (1 - y)) = D * C := Real.sqrt_mul hy _
  rw [e1, e2, ← hD, ← hB]
  set σ := Bb * C - A * D with hσ
  set κ := A * C + Bb * D with hκ
  set M := Bb * C + A * D with hM
  have hM0 : 0 ≤ M := by positivity
  have hκ0 : 0 ≤ κ := by positivity
  have hσ0 : 0 ≤ σ := by
    have h1 : (A * D) ^ 2 ≤ (Bb * C) ^ 2 := by
      have : (Bb * C) ^ 2 - (A * D) ^ 2 = t - y := by
        rw [mul_pow, mul_pow, hB, hC, hA, hD]; ring
      linarith
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1 h1
    linarith
  have k1 : Bb ^ 2 - D ^ 2 = σ * M := by
    rw [hσ, hM]; ring_nf; rw [hB, hD]; nlinarith [hA, hC]
  have k2 : Bb * A + D * C = κ * M := by
    have : κ * M = A * Bb * (C ^ 2 + D ^ 2) + C * D * (A ^ 2 + Bb ^ 2) := by rw [hκ, hM]; ring
    rw [this, hC, hD, hA, hB]; ring
  have k3 : σ ^ 2 + κ ^ 2 = 1 := by
    have : σ ^ 2 + κ ^ 2 = (A ^ 2 + Bb ^ 2) * (C ^ 2 + D ^ 2) := by rw [hσ, hκ]; ring
    rw [this, hA, hB, hC, hD]; ring
  have hρ : D * A + Bb * C ≤ 1 := by
    have h1 : (D * A + Bb * C) ^ 2 + (D * Bb - A * C) ^ 2 = 1 := by
      have : (D * A + Bb * C) ^ 2 + (D * Bb - A * C) ^ 2 = (A ^ 2 + Bb ^ 2) * (C ^ 2 + D ^ 2) := by ring
      rw [this, hA, hB, hC, hD]; ring
    have hρ2 : (D * A + Bb * C) ^ 2 ≤ 1 := by linarith [sq_nonneg (D * Bb - A * C)]
    exact (pow_le_one_iff_of_nonneg (by positivity) two_ne_zero).1 hρ2
  have hDA : D * A ≤ (1 - σ) / 2 := by rw [hσ]; linarith
  have hσ1 : σ ≤ 1 := by
    have : σ ^ 2 ≤ 1 := by linarith [sq_nonneg κ]
    exact (pow_le_one_iff_of_nonneg hσ0 two_ne_zero).1 this
  have hDA2 : (D * A) ^ 2 ≤ ((1 - σ) / 2) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hD0 hA0) hDA 2
  have hcub := cubic_nonneg σ hσ0
  have core : (D * A) ^ 2 * σ ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 * κ ^ 2 := by
    have : κ ^ 2 = (1 - σ) * (1 + σ) := by linear_combination k3
    rw [this]
    have h1 : (D * A) ^ 2 * σ ^ 2 ≤ ((1 - σ) / 2) ^ 2 * σ ^ 2 :=
      mul_le_mul_of_nonneg_right hDA2 (sq_nonneg σ)
    have h2 : ((1 - σ) / 2) ^ 2 * σ ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 * ((1 - σ) * (1 + σ)) := by
      have := mul_le_mul_of_nonneg_left hcub (show 0 ≤ (1 - σ) / 4 by linarith)
      nlinarith [this]
    linarith
  -- assemble
  have lhs : D ^ 2 * (Bb ^ 2 - D ^ 2) ^ 2 * (Bb ^ 2 * (1 - Bb ^ 2))
      = ((D * A) ^ 2 * σ ^ 2) * (Bb ^ 2 * M ^ 2) := by
    rw [k1, show (1 - Bb ^ 2) = A ^ 2 by rw [hB, hA]]
    ring
  have rhs : (5 * Real.sqrt 5 - 11) / 8 * Bb ^ 2 * (Bb * A + D * C) ^ 2
      = ((5 * Real.sqrt 5 - 11) / 8 * κ ^ 2) * (Bb ^ 2 * M ^ 2) := by
    rw [k2]; ring
  rw [lhs, rhs]
  exact mul_le_mul_of_nonneg_right core (by positivity)

lemma small_near (y t : ℝ) (hy0 : 0 < y) (hy : y ≤ 1 / 32) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hn : |t - y| ≤ 2 / 5) :
    y * (t - y) ^ 2 * (t * (1 - t) ^ 2) ≤
      (5 * Real.sqrt 5 - 11) / 8 * (t * (1 - t) + y * (1 - y)) ^ 2 := by
  have hB := Blo_le
  have hP : 0 ≤ t * (1 - t) := mul_nonneg ht0 (by linarith)
  have hQ : 0 ≤ y * (1 - y) := mul_nonneg hy0.le (by linarith)
  have htn := (abs_le.1 hn).2
  rcases le_total y t with hyt | hyt
  · have e1 : (t - y) ^ 2 ≤ t ^ 2 := by nlinarith
    have e2 : y * t ≤ (5 * Real.sqrt 5 - 11) / 8 := by nlinarith
    calc y * (t - y) ^ 2 * (t * (1 - t) ^ 2) ≤ y * t ^ 2 * (t * (1 - t) ^ 2) := by
          have : 0 ≤ t * (1 - t) ^ 2 := by positivity
          have := mul_le_mul_of_nonneg_left e1 hy0.le
          nlinarith
      _ = (y * t) * (t * (1 - t)) ^ 2 := by ring
      _ ≤ (5 * Real.sqrt 5 - 11) / 8 * (t * (1 - t)) ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · have e1 : (t - y) ^ 2 ≤ y ^ 2 := by nlinarith
    have e3 : t * (1 - t) ^ 2 ≤ y := by nlinarith
    have e4 : y ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 * (1 - y) ^ 2 := by nlinarith
    calc y * (t - y) ^ 2 * (t * (1 - t) ^ 2) ≤ y * y ^ 2 * y := by
          have : 0 ≤ t * (1 - t) ^ 2 := by positivity
          have := mul_le_mul e1 e3 this (sq_nonneg y)
          nlinarith
      _ = y ^ 2 * y ^ 2 := by ring
      _ ≤ (5 * Real.sqrt 5 - 11) / 8 * (1 - y) ^ 2 * y ^ 2 := by gcongr
      _ = (5 * Real.sqrt 5 - 11) / 8 * (y * (1 - y)) ^ 2 := by ring
      _ ≤ _ := by
          have hB0 : 0 ≤ (5 * Real.sqrt 5 - 11) / 8 := by linarith
          gcongr; linarith

noncomputable def sl (y : ℝ) : ℝ :=
  if y ≤ 0 then 1 else if y ≤ 23 / 64 then (5 * Real.sqrt 5 - 11) / 8 / y else slB y

lemma slB_nonneg (y : ℝ) (hy : y ≤ 1 / 2) : 0 ≤ slB y := by
  unfold slB; apply mul_nonneg <;> linarith

lemma slB_mul_le (y : ℝ) (hy : 23 / 64 ≤ y) (hy' : y ≤ 1 / 2) : slB y * y ≤ 2254 / 100000 := by
  unfold slB
  nlinarith [mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy'), mul_nonneg (mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 hy')) (sub_nonneg.2 hy')]

lemma maj_half (y t : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 2) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (fPre y t - t) ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 + sl y * (t - y) := by
  have hB := Blo_le
  set B := (5 * Real.sqrt 5 - 11) / 8 with hBdef
  rcases hy0.eq_or_lt with rfl | hy0
  · simp only [sl, le_refl, if_true]
    rcases ht1.eq_or_lt with rfl | ht1
    · rw [fPre_01]; norm_num; linarith
    · rw [fPre_0l _ ht1]; nlinarith
  have hsl0 : 0 ≤ sl y := by
    unfold sl; rw [if_neg (by linarith)]; split_ifs
    · positivity
    · exact slB_nonneg y hy1
  rcases ht0.eq_or_lt with rfl | ht0
  · rw [fPre_r0 _ (by linarith)]
    have : sl y * y ≤ B := by
      unfold sl; rw [if_neg (by linarith)]; split_ifs
      · rw [div_mul_cancel₀ _ hy0.ne']
      · linarith [slB_mul_le y (by linarith) hy1]
    nlinarith
  rcases ht1.eq_or_lt with rfl | ht1
  · rw [fPre_r1 _ hy0]; nlinarith
  have hP : 0 < t * (1 - t) := mul_pos ht0 (by linarith)
  have hQ : 0 < y * (1 - y) := mul_pos hy0 (by linarith)
  have hsP : 0 < Real.sqrt (t * (1 - t)) := Real.sqrt_pos.2 hP
  have hsQ : 0 < Real.sqrt (y * (1 - y)) := Real.sqrt_pos.2 hQ
  have hsP2 : Real.sqrt (t * (1 - t)) ^ 2 = t * (1 - t) := Real.sq_sqrt hP.le
  have h04 : (0.4 : ℝ) = 2 / 5 := by norm_num
  by_cases hn : |y - t| ≤ 0.4
  · rw [fPre_near y t hy0 (by linarith) ht0 ht1 hn, div_pow, div_le_iff₀ (by positivity)]
    rw [h04, abs_sub_comm] at hn
    unfold sl; rw [if_neg (by linarith)]
    split_ifs with hA
    · have K : y * (t - y) ^ 2 * (t * (1 - t) ^ 2) ≤ B * (t * (1 - t) + y * (1 - y)) ^ 2 := by
        rcases le_total y (1 / 32) with hs | hs
        · exact small_near y t hy0 hs ht0.le ht1.le hn
        · exact regionA y t hs hA ht0.le ht1.le hn
      have e : B + B / y * (t - y) = B * t / y := by field_simp; ring
      rw [e]
      refine le_of_mul_le_mul_left ?_ hy0
      have e2 : y * (B * t / y * (t * (1 - t) + y * (1 - y)) ^ 2) =
          t * (B * (t * (1 - t) + y * (1 - y)) ^ 2) := by field_simp
      rw [e2]
      have e3 : y * (((y - t) * (t * (1 - t))) ^ 2) = t * (y * (t - y) ^ 2 * (t * (1 - t) ^ 2)) := by ring
      rw [e3]
      exact mul_le_mul_of_nonneg_left K ht0.le
    · have := (regionB y t (by linarith) hy1 ht0.le ht1.le).1 hn
      have e3 : ((y - t) * (t * (1 - t))) ^ 2 = (t - y) ^ 2 * (t * (1 - t)) ^ 2 := by ring
      rw [e3]; exact this
  · rw [fPre_far y t hy0 (by linarith) ht0 ht1 hn, div_pow, div_le_iff₀ (by positivity)]
    rw [h04, not_le, abs_sub_comm] at hn
    unfold sl; rw [if_neg (by linarith)]
    split_ifs with hA
    · have hty : y ≤ t := by
        by_contra hc; push_neg at hc
        rw [abs_of_neg (by linarith)] at hn; linarith
      have K := far_bound y t hy0.le hty ht1.le
      have e : B + B / y * (t - y) = B * t / y := by field_simp; ring
      rw [e]
      refine le_of_mul_le_mul_left ?_ hy0
      have e2 : y * (B * t / y * (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) ^ 2) =
          B * t * (Real.sqrt (t * (1 - t)) + Real.sqrt (y * (1 - y))) ^ 2 := by field_simp
      rw [e2]
      have e3 : y * (((y - t) * Real.sqrt (t * (1 - t))) ^ 2) = y * (t - y) ^ 2 * (t * (1 - t)) := by
        rw [mul_pow, hsP2]; ring
      rw [e3]; exact K
    · have := (regionB y t (by linarith) hy1 ht0.le ht1.le).2 hn
      have e3 : ((y - t) * Real.sqrt (t * (1 - t))) ^ 2 = (t - y) ^ 2 * (t * (1 - t)) := by
        rw [mul_pow, hsP2]; ring
      rw [e3]; exact this

lemma maj (y : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ∃ m : ℝ, ∀ t, 0 ≤ t → t ≤ 1 →
    (fPre y t - t) ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 + m * (t - y) := by
  rcases le_total y (1 / 2) with h | h
  · exact ⟨sl y, fun t ht0 ht1 => maj_half y t hy0 h ht0 ht1⟩
  · refine ⟨-sl (1 - y), fun t ht0 ht1 => ?_⟩
    rw [← T_compl y t hy0 hy1 ht0 ht1]
    have := maj_half (1 - y) (1 - t) (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

theorem fPre_two_point_le_main :
    ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y →
        α * (fPre y a - a) ^ 2 + (1 - α) * (fPre y b - b) ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 := by
  rintro y ⟨hy0, hy1⟩ α ⟨hα0, hα1⟩ a ⟨ha0, ha1⟩ b ⟨hb0, hb1⟩ hm
  obtain ⟨m, hmaj⟩ := maj y hy0 hy1
  have h1 := mul_le_mul_of_nonneg_left (hmaj a ha0 ha1) hα0
  have h2 := mul_le_mul_of_nonneg_left (hmaj b hb0 hb1) (by linarith : 0 ≤ 1 - α)
  have : α * ((5 * Real.sqrt 5 - 11) / 8 + m * (a - y)) + (1 - α) * ((5 * Real.sqrt 5 - 11) / 8 + m * (b - y))
      = (5 * Real.sqrt 5 - 11) / 8 + m * (α * a + (1 - α) * b - y) := by ring
  rw [hm, sub_self, mul_zero, add_zero] at this
  linarith

end PriorAgnosticAgg.FPChk


open PriorAgnosticAgg in
theorem solution :
    ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ α ∈ Set.Icc (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
      α * a + (1 - α) * b = y →
        α * (fPre y a - a) ^ 2 + (1 - α) * (fPre y b - b) ^ 2 ≤ (5 * Real.sqrt 5 - 11) / 8 :=
  PriorAgnosticAgg.FPChk.fPre_two_point_le_main
