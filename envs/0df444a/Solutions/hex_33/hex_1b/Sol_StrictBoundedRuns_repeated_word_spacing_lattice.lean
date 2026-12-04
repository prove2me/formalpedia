-- Prove2me | solution 1 for StrictBoundedRuns.repeated_word_spacing_lattice
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-03T21:55:08.960168+00:00
-- url     : https://prove2.me/submissions/16afb0c6-64b7-4eaa-9345-bae022c54de4

import Mathlib
import Definitions.hex_92.hex_38.Def_collatzStrictBoundedRunsBinary

noncomputable section

namespace StrictBoundedRuns





def quotientFactor : Letter → ℕ
  | .A => 27
  | .B => 729







def repeatWord : ℕ → Letter → List Letter
  | 0, _ => []
  | n + 1, a => a :: repeatWord n a

theorem guard_iff_padic (a : Letter) (x : ℕ) :
    Guard a x ↔ padicValNat 2 (81 * x + 7) = bitClock a := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨q, hq, hodd⟩
    have hq0 : q ≠ 0 := by omega
    have hqval : padicValNat 2 q = 0 := by
      apply padicValNat.eq_zero_of_not_dvd
      rintro ⟨j, hj⟩
      omega
    rw [hq, padicValNat.mul (pow_ne_zero _ (by norm_num)) hq0,
      padicValNat.prime_pow, hqval, add_zero]
  · intro hv
    have hd : 2 ^ bitClock a ∣ 81 * x + 7 := by
      rw [← hv]
      exact pow_padicValNat_dvd (p := 2) (n := 81 * x + 7)
    rcases hd with ⟨q, hq⟩
    refine ⟨q, hq, ?_⟩
    have hnot : ¬2 ^ (bitClock a + 1) ∣ 81 * x + 7 := by
      rw [← hv]
      exact pow_succ_padicValNat_not_dvd
        (p := 2) (n := 81 * x + 7) (by omega)
    have hrem : q % 2 < 2 := Nat.mod_lt q (by omega)
    by_contra hodd
    have heven : q = 2 * (q / 2) := by omega
    apply hnot
    refine ⟨q / 2, ?_⟩
    calc
      81 * x + 7 = 2 ^ bitClock a * q := hq
      _ = 2 ^ bitClock a * (2 * (q / 2)) :=
        congrArg (fun z : ℕ => 2 ^ bitClock a * z) heven
      _ = 2 ^ (bitClock a + 1) * (q / 2) := by
        rw [pow_succ]
        ring

theorem step_eq_of_quotient (a : Letter) (x q : ℕ)
    (hq : 81 * x + 7 = 2 ^ bitClock a * q) :
    step a x = quotientFactor a * q := by
  cases a <;>
    norm_num [step, bitClock, quotientFactor] at hq ⊢ <;>
    omega

theorem native_ge_nine {x : ℕ} (hx : Native x) : 9 ≤ x := by
  unfold Native at hx
  omega

theorem native_step {a : Letter} {x : ℕ}
    (hx : Native x) (hg : Guard a x) : Native (step a x) := by
  rcases hg with ⟨q, hq, hodd⟩
  rw [step_eq_of_quotient a x q hq]
  change x % 10 = 9 at hx
  cases a with
  | A =>
      have hm := congrArg (fun z : ℕ => z % 10) hq
      norm_num [bitClock, Nat.add_mod, Nat.mul_mod, hx] at hm
      change (27 * q) % 10 = 9
      omega
  | B =>
      have hm := congrArg (fun z : ℕ => z % 10) hq
      norm_num [bitClock, Nat.add_mod, Nat.mul_mod, hx] at hm
      change (729 * q) % 10 = 9
      omega

theorem step_equation (a : Letter) (x : ℕ) (hg : Guard a x) :
    2 ^ bitClock a * step a x =
      3 ^ ternaryClock a * x + offset a := by
  rcases hg with ⟨q, hq, _⟩
  rw [step_eq_of_quotient a x q hq]
  cases a <;>
    norm_num [bitClock, ternaryClock, quotientFactor, offset] at hq ⊢ <;>
    omega

theorem guarded_input_lower_bound (a : Letter) (x : ℕ)
    (hg : Guard a x) : 809 ≤ x := by
  rcases hg with ⟨q, hq, _⟩
  cases a <;> norm_num [bitClock] at hq <;> omega

theorem guarded_step_lower_bound (a : Letter) (x : ℕ)
    (hg : Guard a x) : 27 ≤ step a x := by
  rcases hg with ⟨q, hq, hodd⟩
  rw [step_eq_of_quotient a x q hq]
  cases a <;> norm_num [quotientFactor] <;> omega

theorem successful_tail {a : Letter} {w : List Letter} {x : ℕ}
    (h : Successful (a :: w) x) : Successful w (step a x) := by
  exact ⟨native_step h.1 h.2.1, h.2.2⟩

theorem successful_endpoint (w : List Letter) (x : ℕ)
    (h : Successful w x) : Native (walk w x) := by
  induction w generalizing x with
  | nil => exact h.1
  | cons a w ih =>
      exact ih (step a x) (successful_tail h)

theorem successful_input_lower_bound {a : Letter}
    {w : List Letter} {x : ℕ}
    (h : Successful (a :: w) x) : 809 ≤ x :=
  guarded_input_lower_bound a x h.2.1

theorem successful_terminal_lower_bound :
    ∀ (w : List Letter) (x : ℕ),
      Successful w x → w ≠ [] → 27 ≤ walk w x := by
  intro w
  induction w with
  | nil =>
      intro _ _ hne
      exact False.elim (hne rfl)
  | cons a w ih =>
      intro x h _
      cases w with
      | nil =>
          simpa [walk] using guarded_step_lower_bound a x h.2.1
      | cons b w =>
          exact ih (step a x) (successful_tail h) (by simp)

def centerA (z : ℤ) : ℤ := 139 * z + 189
def centerB (z : ℤ) : ℤ := 6487 * z - 5103

def center : Letter → ℤ → ℤ
  | .A, z => centerA z
  | .B, z => centerB z

def scaleL : ℤ := 139 * 6487

def fixedNumerator : Letter → ℤ
  | .A => -189 * 6487
  | .B => 5103 * 139

def scaledCenter (a : Letter) (z : ℤ) : ℤ :=
  scaleL * z - fixedNumerator a

def centerMultiplier : Letter → ℤ
  | .A => 6487
  | .B => 139

theorem scaledCenter_factor (a : Letter) (z : ℤ) :
    scaledCenter a z = centerMultiplier a * center a z := by
  cases a <;>
    norm_num [scaledCenter, scaleL, fixedNumerator,
      centerMultiplier, center, centerA, centerB] <;>
    ring

theorem fixedNumerator_gap :
    fixedNumerator .B - fixedNumerator .A =
      (2 : ℤ) ^ 11 * 3 ^ 3 * 5 * 7 := by
  norm_num [fixedNumerator]

theorem fixedNumerator_gap_value :
    fixedNumerator .B - fixedNumerator .A = 1935360 := by
  norm_num [fixedNumerator]

theorem center_pos (a : Letter) (x : ℕ) (hx : Native x) :
    0 < center a (x : ℤ) := by
  have hx9 : (9 : ℤ) ≤ (x : ℤ) := by
    exact_mod_cast native_ge_nine hx
  cases a <;> dsimp [center, centerA, centerB] <;> omega

theorem centerMultiplier_pos (a : Letter) :
    0 < centerMultiplier a := by
  cases a <;> norm_num [centerMultiplier]

theorem scaledCenter_pos (a : Letter) (x : ℕ) (hx : Native x) :
    0 < scaledCenter a (x : ℤ) := by
  rw [scaledCenter_factor]
  exact mul_pos (centerMultiplier_pos a) (center_pos a x hx)

theorem center_even (a : Letter) (x : ℕ) (hx : Native x) :
    (2 : ℤ) ∣ center a (x : ℤ) := by
  have hxn : x = 10 * (x / 10) + 9 := by
    unfold Native at hx
    omega
  have hxz : (x : ℤ) = 10 * ((x / 10 : ℕ) : ℤ) + 9 := by
    exact_mod_cast hxn
  cases a with
  | A =>
      refine ⟨695 * ((x / 10 : ℕ) : ℤ) + 720, ?_⟩
      dsimp [center, centerA]
      omega
  | B =>
      refine ⟨32435 * ((x / 10 : ℕ) : ℤ) + 26640, ?_⟩
      dsimp [center, centerB]
      omega

theorem scaledCenter_even (a : Letter) (x : ℕ) (hx : Native x) :
    (2 : ℤ) ∣ scaledCenter a (x : ℤ) := by
  rcases center_even a x hx with ⟨j, hj⟩
  rw [scaledCenter_factor, hj]
  refine ⟨centerMultiplier a * j, ?_⟩
  ring

theorem center_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    (2 : ℤ) ^ bitClock a * center a (step a x : ℤ) =
      (3 : ℤ) ^ ternaryClock a * center a (x : ℤ) := by
  have hn := step_equation a x hg
  have hi :
      (2 : ℤ) ^ bitClock a * (step a x : ℤ) =
        (3 : ℤ) ^ ternaryClock a * (x : ℤ) + (offset a : ℤ) := by
    exact_mod_cast hn
  cases a <;>
    norm_num [bitClock, ternaryClock, offset, center,
      centerA, centerB] at hi ⊢ <;>
    nlinarith

theorem scaledCenter_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    (2 : ℤ) ^ bitClock a * scaledCenter a (step a x : ℤ) =
      (3 : ℤ) ^ ternaryClock a * scaledCenter a (x : ℤ) := by
  simp only [scaledCenter_factor]
  calc
    (2 : ℤ) ^ bitClock a *
        (centerMultiplier a * center a (step a x : ℤ)) =
      centerMultiplier a *
        ((2 : ℤ) ^ bitClock a * center a (step a x : ℤ)) := by ring
    _ = centerMultiplier a *
        ((3 : ℤ) ^ ternaryClock a * center a (x : ℤ)) := by
          rw [center_step a x hg]
    _ = (3 : ℤ) ^ ternaryClock a *
        (centerMultiplier a * center a (x : ℤ)) := by ring

theorem run_transport (a : Letter) (C : ℕ → ℤ)
    (hstep : ∀ x, Guard a x →
      (2 : ℤ) ^ bitClock a * C (step a x) =
        (3 : ℤ) ^ ternaryClock a * C x)
    (n x : ℕ) (h : Follows (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n) * C (walk (repeatWord n a) x) =
      (3 : ℤ) ^ (ternaryClock a * n) * C x := by
  induction n generalizing x with
  | zero => simp [repeatWord, walk]
  | succ n ih =>
      change Guard a x ∧ Follows (repeatWord n a) (step a x) at h
      have hi := ih (step a x) h.2
      have hs := hstep x h.1
      change
        (2 : ℤ) ^ (bitClock a * (n + 1)) *
            C (walk (repeatWord n a) (step a x)) =
          (3 : ℤ) ^ (ternaryClock a * (n + 1)) * C x
      simp only [Nat.mul_succ, pow_add]
      calc
        (2 : ℤ) ^ (bitClock a * n) * (2 : ℤ) ^ bitClock a *
            C (walk (repeatWord n a) (step a x)) =
          (2 : ℤ) ^ bitClock a *
            ((2 : ℤ) ^ (bitClock a * n) *
              C (walk (repeatWord n a) (step a x))) := by ring
        _ = (2 : ℤ) ^ bitClock a *
            ((3 : ℤ) ^ (ternaryClock a * n) * C (step a x)) := by
              rw [hi]
        _ = (3 : ℤ) ^ (ternaryClock a * n) *
            ((2 : ℤ) ^ bitClock a * C (step a x)) := by ring
        _ = (3 : ℤ) ^ (ternaryClock a * n) *
            ((3 : ℤ) ^ ternaryClock a * C x) := by rw [hs]
        _ = (3 : ℤ) ^ (ternaryClock a * n) *
            (3 : ℤ) ^ ternaryClock a * C x := by ring

theorem center_run (a : Letter) (n x : ℕ)
    (h : Follows (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n) *
        center a (walk (repeatWord n a) x : ℤ) =
      (3 : ℤ) ^ (ternaryClock a * n) * center a (x : ℤ) := by
  exact run_transport a (fun y => center a (y : ℤ))
    (fun y hy => center_step a y hy) n x h

theorem scaledCenter_run (a : Letter) (n x : ℕ)
    (h : Follows (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n) *
        scaledCenter a (walk (repeatWord n a) x : ℤ) =
      (3 : ℤ) ^ (ternaryClock a * n) * scaledCenter a (x : ℤ) := by
  exact run_transport a (fun y => scaledCenter a (y : ℤ))
    (fun y hy => scaledCenter_step a y hy) n x h

def ExactTwo (z : ℤ) (k : ℕ) : Prop :=
  (2 : ℤ) ^ k ∣ z ∧ ¬(2 : ℤ) ^ (k + 1) ∣ z

theorem exactTwo_iff (z : ℤ) (k : ℕ) :
    ExactTwo z k ↔ z ≠ 0 ∧ padicValInt 2 z = k := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hd, hnd⟩
    have hz : z ≠ 0 := by
      intro hz
      subst z
      exact hnd (dvd_zero _)
    have hlo : k ≤ padicValInt 2 z :=
      ((padicValInt_dvd_iff (p := 2) k z).mp hd).resolve_left hz
    have hhi : padicValInt 2 z < k + 1 := by
      by_contra hbad
      apply hnd
      exact (padicValInt_dvd_iff (p := 2) (k + 1) z).mpr
        (Or.inr (by omega))
    exact ⟨hz, by omega⟩
  · rintro ⟨hz, hv⟩
    constructor
    · exact (padicValInt_dvd_iff (p := 2) k z).mpr
        (Or.inr (by omega))
    · intro hd
      have hbad :=
        ((padicValInt_dvd_iff (p := 2) (k + 1) z).mp hd).resolve_left hz
      omega

theorem two_pow_value (n : ℕ) :
    padicValInt 2 ((2 : ℤ) ^ n) = n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  simp [padicValInt]

theorem three_pow_value (n : ℕ) :
    padicValInt 2 ((3 : ℤ) ^ n) = 0 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [padicValInt, Int.natAbs_pow]
  exact padicValNat.eq_zero_of_not_dvd fun h =>
    absurd (Nat.prime_two.dvd_of_dvd_pow h) (by decide)

theorem centerMultiplier_value (a : Letter) :
    padicValInt 2 (centerMultiplier a) = 0 := by
  apply padicValInt.eq_zero_of_not_dvd
  cases a <;> norm_num [centerMultiplier]

theorem scaledCenter_value (a : Letter) (x : ℕ) (hx : Native x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      padicValInt 2 (center a (x : ℤ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [scaledCenter_factor,
    padicValInt.mul (ne_of_gt (centerMultiplier_pos a))
      (ne_of_gt (center_pos a x hx)),
    centerMultiplier_value, zero_add]

theorem valuation_of_transport {u v : ℤ} {t p : ℕ}
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h : (2 : ℤ) ^ t * v = (3 : ℤ) ^ p * u) :
    padicValInt 2 u = t + padicValInt 2 v := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hh := congrArg (padicValInt 2) h
  rw [padicValInt.mul
      (pow_ne_zero t (by norm_num : (2 : ℤ) ≠ 0)) hv,
    padicValInt.mul
      (pow_ne_zero p (by norm_num : (3 : ℤ) ≠ 0)) hu,
    two_pow_value, three_pow_value, zero_add] at hh
  exact hh.symm

theorem scaledCenter_value_pos (a : Letter) (x : ℕ)
    (hx : Native x) :
    1 ≤ padicValInt 2 (scaledCenter a (x : ℤ)) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : (2 : ℤ) ^ 1 ∣ scaledCenter a (x : ℤ) := by
    simpa using scaledCenter_even a x hx
  exact
    ((padicValInt_dvd_iff (p := 2) 1
      (scaledCenter a (x : ℤ))).mp hd).resolve_left
        (ne_of_gt (scaledCenter_pos a x hx))

theorem scaledCenter_step_value (a : Letter) (x : ℕ)
    (hx : Native x) (hg : Guard a x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      bitClock a + padicValInt 2 (scaledCenter a (step a x : ℤ)) := by
  exact valuation_of_transport
    (ne_of_gt (scaledCenter_pos a x hx))
    (ne_of_gt (scaledCenter_pos a (step a x) (native_step hx hg)))
    (scaledCenter_step a x hg)

theorem scaledCenter_run_value (a : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      bitClock a * n +
        padicValInt 2 (scaledCenter a (walk (repeatWord n a) x : ℤ)) := by
  exact valuation_of_transport
    (ne_of_gt (scaledCenter_pos a x h.1))
    (ne_of_gt (scaledCenter_pos a (walk (repeatWord n a) x)
      (successful_endpoint (repeatWord n a) x h)))
    (scaledCenter_run a n x h.2)

theorem scaledCenter_run_value_lower (a : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x) :
    bitClock a * n + 1 ≤
      padicValInt 2 (scaledCenter a (x : ℤ)) := by
  have he :=
    scaledCenter_value_pos a (walk (repeatWord n a) x)
      (successful_endpoint (repeatWord n a) x h)
  rw [scaledCenter_run_value a n x h]
  omega

theorem scaledCenter_guarded_twelve (a : Letter) (x : ℕ)
    (hx : Native x) (hg : Guard a x) :
    (2 : ℤ) ^ 12 ∣ scaledCenter a (x : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := scaledCenter_step_value a x hx hg
  have he := scaledCenter_value_pos a (step a x) (native_step hx hg)
  have hk : 11 ≤ bitClock a := by
    cases a <;> norm_num [bitClock]
  exact
    (padicValInt_dvd_iff (p := 2) 12
      (scaledCenter a (x : ℤ))).mpr (Or.inr (by omega))

theorem exactTwo_of_gap {u v : ℤ}
    (hd : (2 : ℤ) ^ 12 ∣ v)
    (hgap : u - v = 1935360 ∨ u - v = -1935360) :
    ExactTwo u 11 := by
  rcases hd with ⟨j, hj⟩
  constructor
  · rcases hgap with hgap | hgap
    · refine ⟨2 * j + 945, ?_⟩
      norm_num at hj ⊢
      omega
    · refine ⟨2 * j - 945, ?_⟩
      norm_num at hj ⊢
      omega
  · rintro ⟨k, hk⟩
    norm_num at hj hk
    rcases hgap with hgap | hgap <;> omega

theorem scaledCenter_switch_value (a b : Letter) (x : ℕ)
    (hab : a ≠ b) (hx : Native x) (hg : Guard b x) :
    padicValInt 2 (scaledCenter a (x : ℤ)) = 11 := by
  have hd := scaledCenter_guarded_twelve b x hx hg
  have hgap :
      scaledCenter a (x : ℤ) - scaledCenter b (x : ℤ) = 1935360 ∨
      scaledCenter a (x : ℤ) - scaledCenter b (x : ℤ) = -1935360 := by
    cases a <;> cases b
    · exact False.elim (hab rfl)
    · left
      dsimp [scaledCenter, scaleL, fixedNumerator]
      ring
    · right
      dsimp [scaledCenter, scaleL, fixedNumerator]
      ring
    · exact False.elim (hab rfl)
  exact ((exactTwo_iff _ _).mp (exactTwo_of_gap hd hgap)).2

theorem scaledCenter_run_switch_value (a b : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x)
    (hab : a ≠ b)
    (hg : Guard b (walk (repeatWord n a) x)) :
    padicValInt 2 (scaledCenter a (x : ℤ)) =
      bitClock a * n + 11 := by
  rw [scaledCenter_run_value a n x h,
    scaledCenter_switch_value a b (walk (repeatWord n a) x)
      hab (successful_endpoint (repeatWord n a) x h) hg]

theorem pow_two_le_of_dvd_pos {z : ℤ} {t : ℕ}
    (hz : 0 < z) (hd : (2 : ℤ) ^ t ∣ z) :
    (2 : ℤ) ^ t ≤ z := by
  rcases hd with ⟨j, hj⟩
  have hp : 0 < (2 : ℤ) ^ t := pow_pos (by norm_num) t
  have hj1 : 1 ≤ j := by
    by_contra hbad
    have hj0 : j ≤ 0 := by omega
    have hz0 : z ≤ 0 := by
      rw [hj]
      exact mul_nonpos_of_nonneg_of_nonpos hp.le hj0
    omega
  calc
    (2 : ℤ) ^ t = (2 : ℤ) ^ t * 1 := by ring
    _ ≤ (2 : ℤ) ^ t * j := mul_le_mul_of_nonneg_left hj1 hp.le
    _ = z := hj.symm

theorem nonterminal_run_power_bound (a b : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x)
    (hab : a ≠ b)
    (hg : Guard b (walk (repeatWord n a) x)) :
    (2 : ℤ) ^ (bitClock a * n + 11) ≤ center a (x : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv :
      padicValInt 2 (center a (x : ℤ)) = bitClock a * n + 11 := by
    rw [← scaledCenter_value a x h.1]
    exact scaledCenter_run_switch_value a b n x h hab hg
  have hd : (2 : ℤ) ^ (bitClock a * n + 11) ∣ center a (x : ℤ) := by
    simpa [hv] using (padicValInt_dvd (p := 2) (center a (x : ℤ)))
  exact pow_two_le_of_dvd_pos (center_pos a x h.1) hd

theorem terminal_run_power_bound (a : Letter) (n x : ℕ)
    (h : Successful (repeatWord n a) x) :
    (2 : ℤ) ^ (bitClock a * n + 1) ≤ center a (x : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv :
      bitClock a * n + 1 ≤ padicValInt 2 (center a (x : ℤ)) := by
    rw [← scaledCenter_value a x h.1]
    exact scaledCenter_run_value_lower a n x h
  have hd : (2 : ℤ) ^ (bitClock a * n + 1) ∣ center a (x : ℤ) :=
    (padicValInt_dvd_iff (p := 2) (bitClock a * n + 1)
      (center a (x : ℤ))).mpr (Or.inr hv)
  exact pow_two_le_of_dvd_pos (center_pos a x h.1) hd

end StrictBoundedRuns


namespace StrictBoundedRuns

def shift : ℝ := 189 / 139
def alpha : ℝ := 862 / 100000
def beta : ℝ := 937 / 100000
def height (x : ℝ) : ℝ := logTwo (x + shift)

theorem log_two_pos : 0 < Real.log (2 : ℝ) :=
  Real.log_pos (by norm_num)

theorem logTwo_two : logTwo 2 = 1 := by
  unfold logTwo
  exact div_self (ne_of_gt log_two_pos)

theorem logTwo_mul {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo (x * y) = logTwo x + logTwo y := by
  unfold logTwo
  rw [Real.log_mul (ne_of_gt hx) (ne_of_gt hy)]
  ring

theorem logTwo_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    logTwo (x / y) = logTwo x - logTwo y := by
  unfold logTwo
  rw [Real.log_div (ne_of_gt hx) (ne_of_gt hy)]
  ring

theorem logTwo_pow (x : ℝ) (n : ℕ) :
    logTwo (x ^ n) = (n : ℝ) * logTwo x := by
  unfold logTwo
  rw [Real.log_pow]
  ring

theorem logTwo_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    logTwo x ≤ logTwo y := by
  unfold logTwo
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) log_two_pos.le

theorem logTwo_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    logTwo x < logTwo y := by
  unfold logTwo
  exact div_lt_div_of_pos_right (Real.log_lt_log hx hxy) log_two_pos

theorem logTwo_pow_lt {x : ℝ} {m n : ℕ} (hx : 0 < x)
    (hp : x ^ m < (2 : ℝ) ^ n) :
    (m : ℝ) * logTwo x < (n : ℝ) := by
  have hh := logTwo_lt (pow_pos hx m) hp
  rw [logTwo_pow, logTwo_pow, logTwo_two] at hh
  simpa only [mul_one] using hh

theorem A_integer_capacity {u t : ℕ}
    (hp : 2 ^ (t + 11) ≤ 139 * u + 189) :
    2 ^ (8 * t + 31) * 139 ^ 8 < (139 * u + 189) ^ 8 := by
  have hc : (139 : ℕ) ^ 8 < 2 ^ 57 := by norm_num
  have hpow : (2 ^ (t + 11)) ^ 8 ≤ (139 * u + 189) ^ 8 :=
    pow_le_pow_left₀ (Nat.zero_le _) hp 8
  calc
    2 ^ (8 * t + 31) * 139 ^ 8 < 2 ^ (8 * t + 31) * 2 ^ 57 :=
      mul_lt_mul_of_pos_left hc (by positivity)
    _ = (2 ^ (t + 11)) ^ 8 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    _ ≤ (139 * u + 189) ^ 8 := hpow

theorem B_integer_capacity {u t : ℕ}
    (hp : 2 ^ (t + 11) ≤ 6487 * u - 5103) :
    2 ^ (4 * t) * 6487 ^ 4 < 2 ^ 7 * (6487 * u - 5103) ^ 4 := by
  have hc : (6487 : ℕ) ^ 4 < 2 ^ 51 := by norm_num
  have hpow : (2 ^ (t + 11)) ^ 4 ≤ (6487 * u - 5103) ^ 4 :=
    pow_le_pow_left₀ (Nat.zero_le _) hp 4
  calc
    2 ^ (4 * t) * 6487 ^ 4 < 2 ^ (4 * t) * 2 ^ 51 :=
      mul_lt_mul_of_pos_left hc (by positivity)
    _ = 2 ^ 7 * (2 ^ (t + 11)) ^ 4 := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ 2 ^ 7 * (6487 * u - 5103) ^ 4 :=
      mul_le_mul_of_nonneg_left hpow (by positivity)

theorem capacityA {u : ℝ} {t k : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + k) ≤ 139 * u + 189) :
    (t : ℝ) ≤ height u + 57 / 8 - (k : ℝ) := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hf : 139 * u + 189 = 139 * (u + shift) := by
    dsimp [shift]
    ring
  have hh := logTwo_mono (by positivity : 0 < (2 : ℝ) ^ (t + k)) hp
  rw [hf, logTwo_pow, logTwo_two,
    logTwo_mul (by norm_num : 0 < (139 : ℝ)) hu'] at hh
  norm_num only [Nat.cast_add, mul_one] at hh
  change (t : ℝ) + (k : ℝ) ≤ logTwo 139 + height u at hh
  have hc := logTwo_pow_lt (by norm_num : 0 < (139 : ℝ))
    (by norm_num : (139 : ℝ) ^ 8 < (2 : ℝ) ^ 57)
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hh, hc]

theorem capacityB {u : ℝ} {t k : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + k) ≤ 6487 * u - 5103) :
    (t : ℝ) ≤ height u + 51 / 4 - (k : ℝ) := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hp' : (2 : ℝ) ^ (t + k) ≤ 6487 * (u + shift) := by
    calc
      (2 : ℝ) ^ (t + k) ≤ 6487 * u - 5103 := hp
      _ ≤ 6487 * (u + shift) := by
        dsimp [shift]
        linarith
  have hh := logTwo_mono (by positivity : 0 < (2 : ℝ) ^ (t + k)) hp'
  rw [logTwo_pow, logTwo_two,
    logTwo_mul (by norm_num : 0 < (6487 : ℝ)) hu'] at hh
  norm_num only [Nat.cast_add, mul_one] at hh
  change (t : ℝ) + (k : ℝ) ≤ logTwo 6487 + height u at hh
  have hc := logTwo_pow_lt (by norm_num : 0 < (6487 : ℝ))
    (by norm_num : (6487 : ℝ) ^ 4 < (2 : ℝ) ^ 51)
  norm_num only [Nat.cast_ofNat] at hc
  linarith only [hh, hc]

theorem capacityA_nonterminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 11) ≤ 139 * u + 189) :
    (t : ℝ) ≤ height u - 31 / 8 := by
  have hh := capacityA hu hp
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem capacityB_nonterminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 11) ≤ 6487 * u - 5103) :
    (t : ℝ) ≤ height u + 7 / 4 := by
  have hh := capacityB hu hp
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem capacityA_terminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 1) ≤ 139 * u + 189) :
    (t : ℝ) ≤ height u - 31 / 8 + 10 := by
  have hh := capacityA hu hp
  norm_num only [Nat.cast_one] at hh
  linarith only [hh]

theorem capacityB_terminal {u : ℝ} {t : ℕ} (hu : 809 ≤ u)
    (hp : (2 : ℝ) ^ (t + 1) ≤ 6487 * u - 5103) :
    (t : ℝ) ≤ height u + 7 / 4 + 10 := by
  have hh := capacityB hu hp
  norm_num only [Nat.cast_one] at hh
  linarith only [hh]

theorem three_pow_306_lt : (3 : ℕ) ^ 306 < 2 ^ 485 := by
  rw [show (306 : ℕ) = 153 + 153 from rfl, show (485 : ℕ) = 243 + 242 from rfl, pow_add, pow_add]
  norm_num

theorem three_pow_971_lt : (3 : ℕ) ^ 971 < 2 ^ 1539 := by
  rw [show (971 : ℕ) = 243 + 243 + 243 + 242 from rfl,
    show (1539 : ℕ) = 255 + 255 + 255 + 255 + 255 + 255 + 9 from rfl]
  simp only [pow_add]
  norm_num

theorem logTwo_three_lt_485_306 : logTwo 3 < 485 / 306 := by
  have hh := logTwo_pow_lt (by norm_num : 0 < (3 : ℝ))
    (by exact_mod_cast three_pow_306_lt)
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh]

theorem log_two_gt_two_thirds : (2 : ℝ) / 3 < Real.log 2 := by
  have hp : ((24 : ℝ) / 23) ^ 16 < 2 := by norm_num
  have hh := Real.log_lt_log (by positivity : 0 < ((24 : ℝ) / 23) ^ 16) hp
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hb := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (24 : ℝ) / 23)
  norm_num at hb
  linarith only [hh, hb]

theorem logTwo_A_multiplier_lt : logTwo ((2187 : ℝ) / 2048) < 11 * alpha := by
  have he : logTwo ((2187 : ℝ) / 2048) = 7 * logTwo 3 - 11 := by
    rw [show (2187 : ℝ) / 2048 = (3 : ℝ) ^ 7 / (2 : ℝ) ^ 11 by norm_num,
      logTwo_div (by norm_num) (by norm_num), logTwo_pow, logTwo_pow, logTwo_two]
    push_cast
    ring
  rw [he]
  dsimp [alpha]
  linarith only [logTwo_three_lt_485_306]

theorem logTwo_B_multiplier_lt : logTwo ((1269 : ℝ) / 1408) < -16 * beta := by
  have hp : (3 : ℝ) ^ 971 < (2 : ℝ) ^ 1539 := by
    exact_mod_cast three_pow_971_lt
  have h3 := Real.log_lt_log (by positivity : 0 < (3 : ℝ) ^ 971) hp
  rw [Real.log_pow, Real.log_pow] at h3
  norm_num only [Nat.cast_ofNat] at h3
  have hc := Real.log_lt_sub_one_of_pos
    (by norm_num : 0 < (24064 : ℝ) / 24057)
    (by norm_num : (24064 : ℝ) / 24057 ≠ 1)
  norm_num at hc
  have he : (1269 : ℝ) / 1408 =
      ((3 : ℝ) ^ 10 / (2 : ℝ) ^ 16) * ((24064 : ℝ) / 24057) := by norm_num
  have hl : Real.log ((1269 : ℝ) / 1408) =
      10 * Real.log 3 - 16 * Real.log 2 + Real.log ((24064 : ℝ) / 24057) := by
    rw [he, Real.log_mul (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast
    ring
  have hb : Real.log ((1269 : ℝ) / 1408) < (-16 * beta) * Real.log 2 := by
    rw [hl]
    dsimp [beta]
    linarith only [h3, hc, log_two_gt_two_thirds]
  unfold logTwo
  exact (div_lt_iff₀ log_two_pos).2 hb

theorem A_shift_eq {u v : ℝ} (he : 2048 * v = 2187 * u + 189) :
    v + shift = ((2187 : ℝ) / 2048) * (u + shift) := by
  dsimp [shift]
  linarith

theorem B_shift_le {u v : ℝ} (hu : 809 ≤ u)
    (he : 65536 * v = 59049 * u + 5103) :
    v + shift ≤ ((1269 : ℝ) / 1408) * (u + shift) := by
  dsimp [shift]
  linarith

theorem A_height_step {u v : ℝ} (hu : 809 ≤ u)
    (he : 2048 * v = 2187 * u + 189) :
    height v - height u ≤ 11 * alpha := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hh : height v - height u = logTwo ((2187 : ℝ) / 2048) := by
    unfold height
    rw [A_shift_eq he, logTwo_mul (by norm_num) hu']
    ring
  rw [hh]
  exact logTwo_A_multiplier_lt.le

theorem B_height_step {u v : ℝ} (hu : 809 ≤ u)
    (he : 65536 * v = 59049 * u + 5103) :
    height v - height u ≤ -16 * beta := by
  have hu' : 0 < u + shift := by
    dsimp [shift]
    linarith
  have hv' : 0 < v + shift := by
    dsimp [shift]
    linarith
  have hh := logTwo_mono hv' (B_shift_le hu he)
  rw [logTwo_mul (by norm_num) hu'] at hh
  change height v ≤ logTwo ((1269 : ℝ) / 1408) + height u at hh
  linarith only [hh, logTwo_B_multiplier_lt]

theorem height_lt_one_add_logTwo {x : ℝ} (hx : 809 ≤ x) :
    height x < 1 + logTwo x := by
  have hx' : 0 < x := by linarith
  have hs : 0 < x + shift := by
    dsimp [shift]
    linarith
  have hlt : x + shift < 2 * x := by
    dsimp [shift]
    linarith
  have hh := logTwo_lt hs hlt
  rw [logTwo_mul (by norm_num) hx', logTwo_two] at hh
  exact hh

theorem terminal_height_gt {x : ℝ} (hx : 27 ≤ x) : 31 / 8 < height x := by
  have hp : (2 : ℝ) ^ 31 < (27 : ℝ) ^ 8 := by norm_num
  have hh := logTwo_lt (by positivity : 0 < (2 : ℝ) ^ 31) hp
  rw [logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  have hs : (27 : ℝ) ≤ x + shift := by
    dsimp [shift]
    linarith
  have hm := logTwo_mono (by norm_num : 0 < (27 : ℝ)) hs
  change logTwo 27 ≤ height x at hm
  linarith only [hh, hm]

theorem final227 {x K C D : ℝ} (hx : 809 ≤ x)
    (hC0 : 0 ≤ C) (hC : C < 227) (hCD : C + D + 10 < 0)
    (hK : K ≤ C * height x + D + 10) :
    K < 227 * logTwo x := by
  have hlog : 0 < logTwo x := by
    unfold logTwo
    exact div_pos (Real.log_pos (by linarith)) log_two_pos
  have hh := mul_le_mul_of_nonneg_left (height_lt_one_add_logTwo hx).le hC0
  calc
    K ≤ C * height x + D + 10 := hK
    _ ≤ C * (1 + logTwo x) + D + 10 := by linarith
    _ = C * logTwo x + (C + D + 10) := by ring
    _ < C * logTwo x := by linarith
    _ < 227 * logTwo x := mul_lt_mul_of_pos_right hC hlog

def heightRate : Letter → ℝ
  | .A => alpha
  | .B => -beta

theorem guarded_height_step (a : Letter) (x : ℕ) (hg : Guard a x) :
    height (step a x : ℝ) - height (x : ℝ) ≤
      heightRate a * (bitClock a : ℝ) := by
  have hx : (809 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast guarded_input_lower_bound a x hg
  have hs := step_equation a x hg
  cases a with
  | A =>
      norm_num [bitClock, ternaryClock, offset] at hs
      have he : (2048 : ℝ) * (step Letter.A x : ℝ) =
          2187 * (x : ℝ) + 189 := by
        exact_mod_cast hs
      have hh := A_height_step hx he
      change height (step Letter.A x : ℝ) - height (x : ℝ) ≤ alpha * 11
      linarith only [hh]
  | B =>
      norm_num [bitClock, ternaryClock, offset] at hs
      have he : (65536 : ℝ) * (step Letter.B x : ℝ) =
          59049 * (x : ℝ) + 5103 := by
        exact_mod_cast hs
      have hh := B_height_step hx he
      change height (step Letter.B x : ℝ) - height (x : ℝ) ≤ -beta * 16
      linarith only [hh]

theorem actual_run_height (n : ℕ) (a : Letter) (x : ℕ)
    (h : Follows (repeatWord n a) x) :
    height (walk (repeatWord n a) x : ℝ) - height (x : ℝ) ≤
      heightRate a * ((bitClock a * n : ℕ) : ℝ) := by
  induction n generalizing x with
  | zero => simp [repeatWord, walk]
  | succ n ih =>
      have hh : Guard a x ∧ Follows (repeatWord n a) (step a x) := h
      have hstep := guarded_height_step a x hh.1
      have hrest := ih (step a x) hh.2
      change
        height (walk (repeatWord n a) (step a x) : ℝ) - height (x : ℝ) ≤
          heightRate a * ((bitClock a * (n + 1) : ℕ) : ℝ)
      calc
        height (walk (repeatWord n a) (step a x) : ℝ) - height (x : ℝ) =
            (height (walk (repeatWord n a) (step a x) : ℝ) -
              height (step a x : ℝ)) +
            (height (step a x : ℝ) - height (x : ℝ)) := by ring
        _ ≤ heightRate a * ((bitClock a * n : ℕ) : ℝ) +
            heightRate a * (bitClock a : ℝ) := add_le_add hrest hstep
        _ = heightRate a * ((bitClock a * (n + 1) : ℕ) : ℝ) := by
          push_cast
          ring

end StrictBoundedRuns


namespace StrictBoundedRuns.SlotKernel

def alpha : ℝ := 862 / 100000
def beta : ℝ := 937 / 100000

theorem alpha_nonneg : 0 ≤ alpha := by norm_num [alpha]
theorem beta_nonneg : 0 ≤ beta := by norm_num [beta]

structure AffineBound where
  slope : ℝ
  intercept : ℝ

def value (b : AffineBound) (h : ℝ) : ℝ :=
  b.slope * h + b.intercept

def pushA (b : AffineBound) : AffineBound :=
  { slope := b.slope + (1 + alpha * b.slope)
    intercept := b.intercept - (31 / 8 : ℝ) * (1 + alpha * b.slope) }

def pushB (b : AffineBound) : AffineBound :=
  { slope := b.slope + max (0 : ℝ) (1 - beta * b.slope)
    intercept :=
      b.intercept + (7 / 4 : ℝ) * max (0 : ℝ) (1 - beta * b.slope) }

theorem pushA_slope_nonneg (b : AffineBound)
    (hb : 0 ≤ b.slope) : 0 ≤ (pushA b).slope := by
  have hp : 0 ≤ alpha * b.slope := mul_nonneg alpha_nonneg hb
  change 0 ≤ b.slope + (1 + alpha * b.slope)
  linarith

theorem pushB_slope_nonneg (b : AffineBound)
    (hb : 0 ≤ b.slope) : 0 ≤ (pushB b).slope := by
  exact add_nonneg hb (le_max_left _ _)

theorem pushA_slope_ge (b : AffineBound)
    (hb : 0 ≤ b.slope) : b.slope + 1 ≤ (pushA b).slope := by
  have hp : 0 ≤ alpha * b.slope := mul_nonneg alpha_nonneg hb
  change b.slope + 1 ≤ b.slope + (1 + alpha * b.slope)
  linarith

theorem pushB_slope_ge (b : AffineBound) :
    b.slope ≤ (pushB b).slope := by
  have hz : 0 ≤ max (0 : ℝ) (1 - beta * b.slope) := le_max_left _ _
  change b.slope ≤ b.slope + max (0 : ℝ) (1 - beta * b.slope)
  linarith

theorem pushA_sound (b : AffineBound) (hb : 0 ≤ b.slope)
    (h t h' K : ℝ)
    (hcap : t ≤ h - 31 / 8)
    (hmove : h' ≤ h + alpha * t)
    (hsuffix : K ≤ value b h') :
    t + K ≤ value (pushA b) h := by
  have hmul : b.slope * h' ≤ b.slope * (h + alpha * t) :=
    mul_le_mul_of_nonneg_left hmove hb
  have hz : 0 ≤ 1 + alpha * b.slope := by
    have hp : 0 ≤ alpha * b.slope := mul_nonneg alpha_nonneg hb
    linarith
  have hcapmul :
      (1 + alpha * b.slope) * t ≤
        (1 + alpha * b.slope) * (h - 31 / 8) :=
    mul_le_mul_of_nonneg_left hcap hz
  dsimp [value] at hsuffix
  dsimp [value, pushA]
  nlinarith [hmul, hcapmul]

theorem pushB_sound (b : AffineBound) (hb : 0 ≤ b.slope)
    (h t h' K : ℝ)
    (ht : 0 ≤ t)
    (hcap : t ≤ h + 7 / 4)
    (hmove : h' ≤ h - beta * t)
    (hsuffix : K ≤ value b h') :
    t + K ≤ value (pushB b) h := by
  have hmul : b.slope * h' ≤ b.slope * (h - beta * t) :=
    mul_le_mul_of_nonneg_left hmove hb
  have hz0 : 0 ≤ max (0 : ℝ) (1 - beta * b.slope) := le_max_left _ _
  have hz1 :
      1 - beta * b.slope ≤ max (0 : ℝ) (1 - beta * b.slope) :=
    le_max_right _ _
  have hcoef :
      (1 - beta * b.slope) * t ≤
        max (0 : ℝ) (1 - beta * b.slope) * t :=
    mul_le_mul_of_nonneg_right hz1 ht
  have hcapmul :
      max (0 : ℝ) (1 - beta * b.slope) * t ≤
        max (0 : ℝ) (1 - beta * b.slope) * (h + 7 / 4) :=
    mul_le_mul_of_nonneg_left hcap hz0
  dsimp [value] at hsuffix
  dsimp [value, pushB]
  nlinarith [hmul, hcoef, hcapmul]

def Allows (a : Letter) (h t h' : ℝ) : Prop :=
  match a with
  | .A => 0 ≤ t ∧ t ≤ h - 31 / 8 ∧ h' ≤ h + alpha * t
  | .B => 0 ≤ t ∧ t ≤ h + 7 / 4 ∧ h' ≤ h - beta * t

inductive Trace : List Letter → ℝ → ℝ → ℝ → Prop where
  | nil (h : ℝ) : Trace [] h 0 h
  | cons {a : Letter} {w : List Letter} {h t h' K z : ℝ}
      (head : Allows a h t h')
      (tail : Trace w h' K z) :
      Trace (a :: w) h (t + K) z

def wordBound : List Letter → AffineBound
  | [] => ⟨0, 0⟩
  | .A :: w => pushA (wordBound w)
  | .B :: w => pushB (wordBound w)

theorem wordBound_nonneg (w : List Letter) :
    0 ≤ (wordBound w).slope := by
  induction w with
  | nil => norm_num [wordBound]
  | cons a w ih =>
      cases a with
      | A => exact pushA_slope_nonneg (wordBound w) ih
      | B => exact pushB_slope_nonneg (wordBound w) ih

theorem Trace.bound {w : List Letter} {h K z : ℝ}
    (hw : Trace w h K z) : K ≤ value (wordBound w) h := by
  induction hw with
  | nil h => simp [wordBound, value]
  | @cons a w h t h' K _z hs _htail ih =>
      cases a with
      | A =>
          rcases hs with ⟨_, hcap, hmove⟩
          exact pushA_sound (wordBound w) (wordBound_nonneg w)
            h t h' K hcap hmove ih
      | B =>
          rcases hs with ⟨ht, hcap, hmove⟩
          exact pushB_sound (wordBound w) (wordBound_nonneg w)
            h t h' K ht hcap hmove ih

theorem allows_zero (a : Letter) (h : ℝ)
    (hh : 31 / 8 ≤ h) : Allows a h 0 h := by
  cases a with
  | A =>
      dsimp [Allows]
      refine ⟨le_rfl, ?_, ?_⟩
      · linarith
      · simp
  | B =>
      dsimp [Allows]
      refine ⟨le_rfl, ?_, ?_⟩
      · linarith
      · simp

theorem zero_trace (w : List Letter) (h : ℝ)
    (hh : 31 / 8 ≤ h) : Trace w h 0 h := by
  induction w with
  | nil => exact Trace.nil h
  | cons a w ih =>
      simpa only [zero_add] using
        (Trace.cons (h := h) (t := 0) (h' := h)
          (K := 0) (z := h) (allows_zero a h hh) ih)

def pattern : Nat → List Letter
  | 0 => [.B]
  | r + 1 => .B :: .A :: pattern r

def coeff : Nat → AffineBound
  | 0 => ⟨1, 7 / 4⟩
  | r + 1 => pushB (pushA (coeff r))

theorem wordBound_pattern (r : Nat) :
    wordBound (pattern r) = coeff r := by
  induction r with
  | zero => norm_num [pattern, wordBound, coeff, pushB]
  | succ r ih => simp only [pattern, wordBound, coeff, ih]

theorem coeff_slope_nonneg (r : Nat) : 0 ≤ (coeff r).slope := by
  induction r with
  | zero => norm_num [coeff]
  | succ r ih =>
      exact pushB_slope_nonneg (pushA (coeff r))
        (pushA_slope_nonneg (coeff r) ih)

theorem coeff_slope_ge (r : Nat) :
    (r : ℝ) + 1 ≤ (coeff r).slope := by
  induction r with
  | zero => norm_num [coeff]
  | succ r ih =>
      have ha : (coeff r).slope + 1 ≤ (pushA (coeff r)).slope :=
        pushA_slope_ge (coeff r) (coeff_slope_nonneg r)
      have hb :
          (pushA (coeff r)).slope ≤ (pushB (pushA (coeff r))).slope :=
        pushB_slope_ge (pushA (coeff r))
      simp only [coeff, Nat.cast_succ]
      linarith

theorem coeff_slope_recurrence (r : Nat) :
    (coeff (r + 1)).slope =
      max ((1 + alpha) * (coeff r).slope + 1)
        ((1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1) := by
  change
    (coeff r).slope + (1 + alpha * (coeff r).slope) +
      max (0 : ℝ)
        (1 - beta * ((coeff r).slope + (1 + alpha * (coeff r).slope))) =
    max ((1 + alpha) * (coeff r).slope + 1)
      ((1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1)
  have hA :
      (coeff r).slope + (1 + alpha * (coeff r).slope) =
        (1 + alpha) * (coeff r).slope + 1 := by ring
  rw [hA]
  by_cases hz : 0 ≤ 1 - beta * ((1 + alpha) * (coeff r).slope + 1)
  · have hR :
        (1 + alpha) * (coeff r).slope + 1 ≤
          (1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1 := by
      nlinarith
    rw [max_eq_right hz, max_eq_right hR]
    ring
  · have hz' :
        1 - beta * ((1 + alpha) * (coeff r).slope + 1) ≤ 0 := by linarith
    have hR :
        (1 - beta) * ((1 + alpha) * (coeff r).slope + 1) + 1 ≤
          (1 + alpha) * (coeff r).slope + 1 := by nlinarith
    rw [max_eq_left hz', max_eq_left hR]
    ring

theorem coeff_intercept_step (r : Nat) :
    (coeff (r + 1)).intercept ≤
      (coeff r).intercept - 17 / 8 -
        (31 / 8 : ℝ) * alpha * (coeff r).slope := by
  have hA0 : 0 ≤ (pushA (coeff r)).slope :=
    pushA_slope_nonneg (coeff r) (coeff_slope_nonneg r)
  have hp : 0 ≤ beta * (pushA (coeff r)).slope :=
    mul_nonneg beta_nonneg hA0
  have hz :
      max (0 : ℝ) (1 - beta * (pushA (coeff r)).slope) ≤ 1 := by
    apply max_le
    · norm_num
    · linarith
  change
    (pushA (coeff r)).intercept +
      (7 / 4 : ℝ) * max (0 : ℝ) (1 - beta * (pushA (coeff r)).slope) ≤
      (coeff r).intercept - 17 / 8 -
        (31 / 8 : ℝ) * alpha * (coeff r).slope
  dsimp only [pushA] at hz ⊢
  nlinarith

def dEnvelope (r : Nat) : ℝ :=
  7 / 4 - (17 / 8 : ℝ) * (r : ℝ) -
    (31 / 16 : ℝ) * alpha * (r : ℝ) * ((r : ℝ) + 1)

theorem coeff_intercept_le (r : Nat) :
    (coeff r).intercept ≤ dEnvelope r := by
  induction r with
  | zero => norm_num [coeff, dEnvelope]
  | succ r ih =>
      have hs := coeff_intercept_step r
      have hc := coeff_slope_ge r
      have hm : 0 ≤ (31 / 8 : ℝ) * alpha := by norm_num [alpha]
      have hp :
          (31 / 8 : ℝ) * alpha * ((r : ℝ) + 1) ≤
            (31 / 8 : ℝ) * alpha * (coeff r).slope :=
        mul_le_mul_of_nonneg_left hc hm
      dsimp [dEnvelope] at ih ⊢
      simp only [Nat.cast_succ]
      nlinarith [hs, hp]

theorem intercept104_lt : (coeff 104).intercept < -400 := by
  apply lt_of_le_of_lt (coeff_intercept_le 104)
  norm_num [dEnvelope, alpha]

theorem cap_final_A {h t : ℝ}
    (ht : 0 ≤ t) (hh : 31 / 8 ≤ h)
    (hcap : t ≤ h - 31 / 8 + 10) :
    ∃ c : ℝ,
      0 ≤ c ∧ c ≤ t ∧ t ≤ c + 10 ∧
      Allows .A h c (h + alpha * c) ∧
      31 / 8 ≤ h + alpha * c := by
  let c : ℝ := min t (h - 31 / 8)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    exact le_min ht (sub_nonneg.mpr hh)
  have hct : c ≤ t := min_le_left _ _
  have hccap : c ≤ h - 31 / 8 := min_le_right _ _
  have hcten : t - 10 ≤ c := by
    apply le_min
    · linarith
    · linarith
  have hallow : Allows .A h c (h + alpha * c) :=
    ⟨hc0, hccap, le_rfl⟩
  have hp : 0 ≤ alpha * c := mul_nonneg alpha_nonneg hc0
  refine ⟨c, hc0, hct, ?_, hallow, ?_⟩
  · linarith
  · linarith

theorem cap_final_B {h t h' : ℝ}
    (ht : 0 ≤ t) (hh : 31 / 8 ≤ h)
    (hcap : t ≤ h + 7 / 4 + 10)
    (hmove : h' ≤ h - beta * t) :
    ∃ c : ℝ,
      0 ≤ c ∧ c ≤ t ∧ t ≤ c + 10 ∧ Allows .B h c h' := by
  let c : ℝ := min t (h + 7 / 4)
  have hc0 : 0 ≤ c := by
    dsimp [c]
    apply le_min ht
    linarith
  have hct : c ≤ t := min_le_left _ _
  have hccap : c ≤ h + 7 / 4 := min_le_right _ _
  have hcten : t - 10 ≤ c := by
    apply le_min
    · linarith
    · linarith
  have hp : beta * c ≤ beta * t :=
    mul_le_mul_of_nonneg_left hct beta_nonneg
  have hcmove : h' ≤ h - beta * c := by linarith
  have hallow : Allows .B h c h' := ⟨hc0, hccap, hcmove⟩
  refine ⟨c, hc0, hct, ?_, hallow⟩
  linarith

theorem final_from_slots {h k z K ell : ℝ}
    (htrace : Trace (pattern 104) h k z)
    (hfull : K ≤ k + 10)
    (hheight : h ≤ ell + 1)
    (hell : 0 ≤ ell)
    (hnum : (coeff 104).slope < 227) :
    K < 227 * ell := by
  have hk := htrace.bound
  rw [wordBound_pattern] at hk
  dsimp [value] at hk
  have hC0 := coeff_slope_nonneg 104
  have hD := intercept104_lt
  have hm1 :
      (coeff 104).slope * h ≤ (coeff 104).slope * (ell + 1) :=
    mul_le_mul_of_nonneg_left hheight hC0
  have hm2 : (coeff 104).slope * ell ≤ 227 * ell :=
    mul_le_mul_of_nonneg_right (le_of_lt hnum) hell
  nlinarith

end StrictBoundedRuns.SlotKernel


namespace StrictBoundedRuns.SlotKernel

noncomputable def slopeUpdate (c : ℝ) : ℝ :=
  (1 + (1 + alpha) * c) +
    max 0 (1 - beta * (1 + (1 + alpha) * c))

noncomputable def epsilon : ℝ := beta - alpha + alpha * beta

theorem coeff_slope_succ (n : ℕ) :
    (coeff (n + 1)).slope = slopeUpdate (coeff n).slope := by
  have h : (coeff n).slope + (1 + alpha * (coeff n).slope) =
      1 + (1 + alpha) * (coeff n).slope := by ring
  simpa only [coeff, pushA, pushB, slopeUpdate] using
    congrArg (fun z : ℝ => z + max 0 (1 - beta * z)) h

theorem slopeUpdate_gain (c : ℝ) :
    c + 19 / 10 ≤ slopeUpdate c := by
  by_cases h : 0 ≤ 1 - beta * (1 + (1 + alpha) * c)
  · rw [slopeUpdate, max_eq_right h]
    dsimp [alpha, beta] at *
    nlinarith
  · have h' : 1 - beta * (1 + (1 + alpha) * c) ≤ 0 := by linarith
    rw [slopeUpdate, max_eq_left h']
    dsimp [alpha, beta] at *
    nlinarith

theorem coeff_slope_lower (n : ℕ) :
    1 + (19 / 10 : ℝ) * (n : ℝ) ≤ (coeff n).slope := by
  induction n with
  | zero => norm_num [coeff]
  | succ n ih =>
      have hg := slopeUpdate_gain (coeff n).slope
      rw [← coeff_slope_succ] at hg
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      linarith

theorem slopeUpdate_active {c : ℝ}
    (h : 0 ≤ 1 - beta * (1 + (1 + alpha) * c)) :
    slopeUpdate c = c + (2 - beta) - epsilon * c := by
  rw [slopeUpdate, max_eq_right h]
  unfold epsilon
  ring

theorem coeff_slope_early (n : ℕ) (hn : n ≤ 53) :
    (coeff n).slope ≤ 1 + (2 - beta) * (n : ℝ) := by
  revert hn
  induction n with
  | zero =>
      intro _
      norm_num [coeff]
  | succ n ih =>
      intro hn
      have hn52 : n ≤ 52 := by omega
      have hp := ih (by omega)
      have hnR : (n : ℝ) ≤ 52 := by exact_mod_cast hn52
      have hc := coeff_slope_nonneg n
      have ha : 0 ≤ 1 - beta * (1 + (1 + alpha) * (coeff n).slope) := by
        dsimp [alpha, beta] at *
        nlinarith
      rw [coeff_slope_succ, slopeUpdate_active ha]
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      dsimp [alpha, beta, epsilon] at *
      nlinarith

theorem coeff_slope_early_active (n : ℕ) (hn : n ≤ 52) :
    0 ≤ 1 - beta * (1 + (1 + alpha) * (coeff n).slope) := by
  have hp := coeff_slope_early n (by omega)
  have hnR : (n : ℝ) ≤ 52 := by exact_mod_cast hn
  dsimp [alpha, beta] at *
  nlinarith

theorem coeff_slope_early_refined (n : ℕ) (hn : n ≤ 53) :
    (coeff n).slope ≤
      1 + (2 - beta) * (n : ℝ) -
        epsilon * ((19 / 20 : ℝ) * (n : ℝ) ^ 2 + (1 / 20 : ℝ) * (n : ℝ)) := by
  revert hn
  induction n with
  | zero =>
      intro _
      norm_num [coeff]
  | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hl := coeff_slope_lower n
      have ha := coeff_slope_early_active n (by omega)
      rw [coeff_slope_succ, slopeUpdate_active ha]
      norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ]
      dsimp [alpha, beta, epsilon] at *
      nlinarith

theorem coeff_slope_53_lt : (coeff 53).slope < 209 / 2 := by
  apply lt_of_le_of_lt (coeff_slope_early_refined 53 (by norm_num))
  norm_num [alpha, beta, epsilon]

theorem coeff_slope_54_le : (coeff 54).slope ≤ 100000 / 937 := by
  have h53 := coeff_slope_53_lt
  have ha : 0 ≤ 1 - beta * (1 + (1 + alpha) * (coeff 53).slope) := by
    dsimp [alpha, beta] at *
    nlinarith
  change (coeff (53 + 1)).slope ≤ 100000 / 937
  rw [coeff_slope_succ, slopeUpdate, max_eq_right ha]
  dsimp [alpha, beta] at *
  nlinarith

noncomputable def slopeEnvelope (n : ℕ) : ℝ :=
  (1 + alpha) ^ n * ((100000 / 937 : ℝ) + 50000 / 431) - 50000 / 431

theorem slopeEnvelope_zero : slopeEnvelope 0 = 100000 / 937 := by
  norm_num [slopeEnvelope]

theorem slopeEnvelope_succ (n : ℕ) :
    slopeEnvelope (n + 1) = (1 + alpha) * slopeEnvelope n + 1 := by
  unfold slopeEnvelope
  rw [pow_succ]
  dsimp [alpha]
  ring

theorem slopeEnvelope_ge (n : ℕ) : (100000 / 937 : ℝ) ≤ slopeEnvelope n := by
  induction n with
  | zero =>
      simpa only [slopeEnvelope_zero] using (le_refl (100000 / 937 : ℝ))
  | succ n ih =>
      rw [slopeEnvelope_succ]
      dsimp [alpha]
      nlinarith

theorem slopeUpdate_le_envelope {c T : ℝ}
    (hc : c ≤ T) (hT : (100000 / 937 : ℝ) ≤ T) :
    slopeUpdate c ≤ (1 + alpha) * T + 1 := by
  by_cases h : 0 ≤ 1 - beta * (1 + (1 + alpha) * c)
  · rw [slopeUpdate, max_eq_right h]
    dsimp [alpha, beta] at *
    nlinarith
  · have h' : 1 - beta * (1 + (1 + alpha) * c) ≤ 0 := by linarith
    rw [slopeUpdate, max_eq_left h']
    dsimp [alpha, beta] at *
    nlinarith

theorem coeff_slope_envelope (n : ℕ) :
    (coeff (54 + n)).slope ≤ slopeEnvelope n := by
  induction n with
  | zero => simpa only [Nat.add_zero, slopeEnvelope_zero] using coeff_slope_54_le
  | succ n ih =>
      change (coeff ((54 + n) + 1)).slope ≤ slopeEnvelope (n + 1)
      rw [coeff_slope_succ, slopeEnvelope_succ]
      exact slopeUpdate_le_envelope ih (slopeEnvelope_ge n)

theorem coeff_slope_104_lt : (coeff 104).slope < 227 := by
  have hp : (1 + alpha) ^ 50 < (192 / 125 : ℝ) := by
    norm_num [alpha]
  have hn :
      (192 / 125 : ℝ) * ((100000 / 937 : ℝ) + 50000 / 431) -
        50000 / 431 < 227 := by
    norm_num
  have he := coeff_slope_envelope 50
  change (coeff 104).slope ≤ slopeEnvelope 50 at he
  calc
    (coeff 104).slope ≤ slopeEnvelope 50 := he
    _ < (192 / 125 : ℝ) * ((100000 / 937 : ℝ) + 50000 / 431) -
        50000 / 431 := by
      unfold slopeEnvelope
      exact sub_lt_sub_right (mul_lt_mul_of_pos_right hp (by norm_num)) _
    _ < 227 := hn

end StrictBoundedRuns.SlotKernel

namespace StrictBoundedRuns


theorem wordClock_append (u v : List Letter) :
    wordClock (u ++ v) = wordClock u + wordClock v := by
  induction u with
  | nil => simp [wordClock]
  | cons a u ih =>
      simp only [List.cons_append, wordClock, ih]
      omega

theorem wordClock_repeat (n : ℕ) (a : Letter) :
    wordClock (repeatWord n a) = bitClock a * n := by
  induction n with
  | zero => simp [repeatWord, wordClock]
  | succ n ih =>
      simp only [repeatWord, wordClock, ih, Nat.mul_succ]
      omega

theorem walk_append (u v : List Letter) (x : ℕ) :
    walk (u ++ v) x = walk v (walk u x) := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
      exact ih (step a x)

theorem follows_append (u v : List Letter) (x : ℕ) :
    Follows (u ++ v) x ↔ Follows u x ∧ Follows v (walk u x) := by
  induction u generalizing x with
  | nil => simp [Follows, walk]
  | cons a u ih =>
      simp [Follows, walk, ih, and_assoc]

theorem successful_prefix {u v : List Letter} {x : ℕ}
    (h : Successful (u ++ v) x) : Successful u x := by
  exact ⟨h.1, ((follows_append u v x).mp h.2).1⟩

theorem successful_suffix {u v : List Letter} {x : ℕ}
    (h : Successful (u ++ v) x) : Successful v (walk u x) := by
  exact ⟨successful_endpoint u x (successful_prefix h),
    ((follows_append u v x).mp h.2).2⟩

theorem repeatWord_ne_nil {n : ℕ} {a : Letter} (hn : 0 < n) :
    repeatWord n a ≠ [] := by
  cases n with
  | zero => omega
  | succ n => simp [repeatWord]

theorem nonempty_run_input (a : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x) : 809 ≤ x := by
  cases n with
  | zero => omega
  | succ n => exact successful_input_lower_bound h

def capOffset : Letter → ℝ
  | .A => -(31 / 8)
  | .B => 7 / 4

theorem actual_capacity_of_power (a : Letter) (n x k : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x)
    (hp : (2 : ℤ) ^ (bitClock a * n + k) ≤ center a (x : ℤ)) :
    ((bitClock a * n : ℕ) : ℝ) ≤
      height (x : ℝ) + capOffset a + (11 - (k : ℝ)) := by
  have hx : (809 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast nonempty_run_input a n x hn h
  cases a with
  | A =>
      change (2 : ℤ) ^ (11 * n + k) ≤ 139 * (x : ℤ) + 189 at hp
      have hpR : (2 : ℝ) ^ (11 * n + k) ≤ 139 * (x : ℝ) + 189 := by
        exact_mod_cast hp
      have hc := capacityA hx hpR
      change ((11 * n : ℕ) : ℝ) ≤
        height (x : ℝ) + -(31 / 8) + (11 - (k : ℝ))
      linarith only [hc]
  | B =>
      change (2 : ℤ) ^ (16 * n + k) ≤ 6487 * (x : ℤ) - 5103 at hp
      have hpR : (2 : ℝ) ^ (16 * n + k) ≤ 6487 * (x : ℝ) - 5103 := by
        exact_mod_cast hp
      have hc := capacityB hx hpR
      change ((16 * n : ℕ) : ℝ) ≤
        height (x : ℝ) + 7 / 4 + (11 - (k : ℝ))
      linarith only [hc]

theorem actual_nonterminal_capacity (a b : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x)
    (hab : a ≠ b) (hg : Guard b (walk (repeatWord n a) x)) :
    ((bitClock a * n : ℕ) : ℝ) ≤ height (x : ℝ) + capOffset a := by
  have hc := actual_capacity_of_power a n x 11 hn h
    (nonterminal_run_power_bound a b n x h hab hg)
  simpa only [Nat.cast_ofNat, sub_self, add_zero] using hc

theorem actual_terminal_capacity (a : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x) :
    ((bitClock a * n : ℕ) : ℝ) ≤ height (x : ℝ) + capOffset a + 10 := by
  have hc := actual_capacity_of_power a n x 1 hn h
    (terminal_run_power_bound a n x h)
  simpa only [Nat.cast_one, show (11 : ℝ) - 1 = 10 by norm_num] using hc

theorem actual_A_integer_capacity (n x : ℕ)
    (h : Successful (repeatWord n .A) x)
    (hg : Guard .B (walk (repeatWord n .A) x)) :
    2 ^ (8 * (11 * n) + 31) * 139 ^ 8 < (139 * x + 189) ^ 8 := by
  have hp := nonterminal_run_power_bound .A .B n x h
    (by intro he; cases he) hg
  change (2 : ℤ) ^ (11 * n + 11) ≤ 139 * (x : ℤ) + 189 at hp
  have hpN : (2 : ℕ) ^ (11 * n + 11) ≤ 139 * x + 189 := by
    exact_mod_cast hp
  exact A_integer_capacity hpN

theorem actual_B_integer_capacity (n x : ℕ)
    (h : Successful (repeatWord n .B) x)
    (hg : Guard .A (walk (repeatWord n .B) x)) :
    2 ^ (4 * (16 * n)) * 6487 ^ 4 <
      2 ^ 7 * (6487 * x - 5103) ^ 4 := by
  have hp := nonterminal_run_power_bound .B .A n x h
    (by intro he; cases he) hg
  change (2 : ℤ) ^ (16 * n + 11) ≤ 6487 * (x : ℤ) - 5103 at hp
  have hx := native_ge_nine h.1
  have hsub : 5103 ≤ 6487 * x := by omega
  have hcast : ((6487 * x - 5103 : ℕ) : ℤ) = 6487 * (x : ℤ) - 5103 := by
    rw [Nat.cast_sub hsub]
    push_cast; ring
  have hpZ : (2 : ℤ) ^ (16 * n + 11) ≤ ((6487 * x - 5103 : ℕ) : ℤ) := by
    rw [hcast]
    exact hp
  have hpN : (2 : ℕ) ^ (16 * n + 11) ≤ 6487 * x - 5103 := by
    exact_mod_cast hpZ
  exact B_integer_capacity hpN

theorem actual_nonterminal_allows (a b : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x)
    (hab : a ≠ b) (hg : Guard b (walk (repeatWord n a) x)) :
    SlotKernel.Allows a
      (height (x : ℝ)) ((bitClock a * n : ℕ) : ℝ)
      (height (walk (repeatWord n a) x : ℝ)) := by
  have hc := actual_nonterminal_capacity a b n x hn h hab hg
  have hm := actual_run_height n a x h.2
  have ht : 0 ≤ ((bitClock a * n : ℕ) : ℝ) := by positivity
  cases a with
  | A =>
      refine ⟨ht, ?_, ?_⟩
      · simpa only [capOffset, sub_eq_add_neg] using hc
      · change height (walk (repeatWord n .A) x : ℝ) ≤
          height (x : ℝ) + alpha * ((11 * n : ℕ) : ℝ)
        change height (walk (repeatWord n .A) x : ℝ) - height (x : ℝ) ≤
          alpha * ((11 * n : ℕ) : ℝ) at hm
        linarith only [hm]
  | B =>
      refine ⟨ht, ?_, ?_⟩
      · exact hc
      · change height (walk (repeatWord n .B) x : ℝ) ≤
          height (x : ℝ) - beta * ((16 * n : ℕ) : ℝ)
        change height (walk (repeatWord n .B) x : ℝ) - height (x : ℝ) ≤
          -beta * ((16 * n : ℕ) : ℝ) at hm
        linarith only [hm]

theorem actual_final_run_capped (a : Letter) (n x : ℕ)
    (hn : 0 < n) (h : Successful (repeatWord n a) x) :
    ∃ c z : ℝ,
      0 ≤ c ∧
      c ≤ ((bitClock a * n : ℕ) : ℝ) ∧
      ((bitClock a * n : ℕ) : ℝ) ≤ c + 10 ∧
      SlotKernel.Allows a (height (x : ℝ)) c z ∧
      31 / 8 ≤ z := by
  have hx : (809 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast nonempty_run_input a n x hn h
  have hh : (31 / 8 : ℝ) ≤ height (x : ℝ) :=
    (terminal_height_gt (by linarith : (27 : ℝ) ≤ (x : ℝ))).le
  have hyN := successful_terminal_lower_bound
    (repeatWord n a) x h (repeatWord_ne_nil hn)
  have hy : (27 : ℝ) ≤ (walk (repeatWord n a) x : ℝ) := by
    exact_mod_cast hyN
  have ht : 0 ≤ ((bitClock a * n : ℕ) : ℝ) := by positivity
  have hc := actual_terminal_capacity a n x hn h
  cases a with
  | A =>
      have hcA : ((11 * n : ℕ) : ℝ) ≤ height (x : ℝ) - 31 / 8 + 10 := by
        simpa only [capOffset, bitClock, sub_eq_add_neg] using hc
      obtain ⟨c, hc0, hct, hten, hallow, hz⟩ :=
        SlotKernel.cap_final_A ht hh hcA
      exact ⟨c, height (x : ℝ) + SlotKernel.alpha * c,
        hc0, hct, hten, hallow, hz⟩
  | B =>
      have hcB : ((16 * n : ℕ) : ℝ) ≤ height (x : ℝ) + 7 / 4 + 10 := hc
      have hm := actual_run_height n Letter.B x h.2
      change height (walk (repeatWord n .B) x : ℝ) - height (x : ℝ) ≤
        -beta * ((16 * n : ℕ) : ℝ) at hm
      have hmB : height (walk (repeatWord n .B) x : ℝ) ≤
          height (x : ℝ) - SlotKernel.beta * ((16 * n : ℕ) : ℝ) := by
        change height (walk (repeatWord n .B) x : ℝ) ≤
          height (x : ℝ) - beta * ((16 * n : ℕ) : ℝ)
        linarith only [hm]
      obtain ⟨c, hc0, hct, hten, hallow⟩ :=
        SlotKernel.cap_final_B ht hh hcB hmB
      exact ⟨c, height (walk (repeatWord n .B) x : ℝ),
        hc0, hct, hten, hallow, (terminal_height_gt hy).le⟩

def WordSlotCertificate (w : List Letter) (x : ℕ) : Prop :=
  ∃ k z : ℝ,
    SlotKernel.Trace (SlotKernel.pattern 104) (height (x : ℝ)) k z ∧
      (wordClock w : ℝ) ≤ k + 10

theorem bound227_of_wordSlotCertificate {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hcert : WordSlotCertificate w x) :
    (wordClock w : ℝ) < 227 * logTwo (x : ℝ) := by
  have hxN : 809 ≤ x := by
    cases w with
    | nil => exact False.elim (hne rfl)
    | cons a w => exact successful_input_lower_bound h
  have hx : (809 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN
  obtain ⟨k, z, ht, hk⟩ := hcert
  have hheight : height (x : ℝ) ≤ logTwo (x : ℝ) + 1 := by
    have hh := height_lt_one_add_logTwo hx
    linarith only [hh]
  have hlog : 0 ≤ logTwo (x : ℝ) := by
    unfold logTwo
    exact (div_pos (Real.log_pos (by linarith)) log_two_pos).le
  exact SlotKernel.final_from_slots ht hk hheight hlog
    SlotKernel.coeff_slope_104_lt

def RunBoundary (a : Letter) (v : List Letter) : Prop :=
  v = [] ∨ ∃ b u, v = b :: u ∧ a ≠ b

theorem first_run_decomposition (a : Letter) (w : List Letter) :
    ∃ n v,
      0 < n ∧
      a :: w = repeatWord n a ++ v ∧
      v.length < (a :: w).length ∧
      RunBoundary a v := by
  induction w with
  | nil =>
      refine ⟨1, [], Nat.succ_pos 0, rfl, ?_, Or.inl rfl⟩
      simp
  | cons b w ih =>
      by_cases hab : a = b
      · subst b
        obtain ⟨n, v, _, he, hlen, hv⟩ := ih
        refine ⟨n + 1, v, Nat.succ_pos n, ?_, ?_, hv⟩
        · exact congrArg (List.cons a) he
        · exact lt_trans hlen (by simp)
      · refine ⟨1, b :: w, Nat.succ_pos 0, rfl, ?_,
          Or.inr ⟨b, w, rfl, hab⟩⟩
        simp

theorem aRunsFrom_true_repeatA_append (n : ℕ) (v : List Letter) :
    aRunsFrom true (repeatWord n .A ++ v) = aRunsFrom true v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change
        0 + aRunsFrom true (repeatWord n .A ++ v) = aRunsFrom true v
      exact (Nat.zero_add _).trans ih

theorem aRunsFrom_true_of_boundary {v : List Letter}
    (hv : RunBoundary .A v) :
    aRunsFrom true v = aRuns v := by
  rcases hv with rfl | ⟨b, u, rfl, hab⟩
  · rfl
  · cases b with
    | A => exact False.elim (hab rfl)
    | B => rfl

theorem aRuns_repeatA_boundary (n : ℕ) (v : List Letter)
    (hn : 0 < n) (hv : RunBoundary .A v) :
    aRuns (repeatWord n .A ++ v) = 1 + aRuns v := by
  cases n with
  | zero => omega
  | succ n =>
      change
        1 + aRunsFrom true (repeatWord n .A ++ v) = 1 + aRuns v
      rw [aRunsFrom_true_repeatA_append, aRunsFrom_true_of_boundary hv]

theorem aRuns_repeatB_append (n : ℕ) (v : List Letter) :
    aRuns (repeatWord n .B ++ v) = aRuns v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change aRuns (repeatWord n .B ++ v) = aRuns v
      exact ih

def phaseSlots : Letter → ℕ → List Letter
  | .A, 0 => []
  | .A, r + 1 => .A :: SlotKernel.pattern r
  | .B, r => SlotKernel.pattern r

theorem phaseSlots_B (r : ℕ) :
    phaseSlots .B r = .B :: phaseSlots .A r := by
  cases r <;> rfl

theorem trace_after_final_run (a : Letter) (n x : ℕ)
    (s : List Letter)
    (hn : 0 < n)
    (h : Successful (repeatWord n a) x) :
    ∃ k z : ℝ,
      SlotKernel.Trace (a :: s) (height (x : ℝ)) k z ∧
      (wordClock (repeatWord n a) : ℝ) ≤ k + 10 := by
  obtain ⟨c, z, _, _, hclock, hallow, hz⟩ :=
    actual_final_run_capped a n x hn h
  refine ⟨c, z, ?_, ?_⟩
  · simpa only [add_zero] using
      (SlotKernel.Trace.cons hallow
        (SlotKernel.zero_trace s z hz))
  · simpa only [wordClock_repeat] using hclock

theorem trace_after_nonterminal_run
    (a b : Letter) (n x : ℕ)
    (v s : List Letter) (k z : ℝ)
    (hn : 0 < n)
    (hab : a ≠ b)
    (h : Successful (repeatWord n a ++ b :: v) x)
    (ht :
      SlotKernel.Trace s
        (height (walk (repeatWord n a) x : ℝ)) k z)
    (hk : (wordClock (b :: v) : ℝ) ≤ k + 10) :
    SlotKernel.Trace (a :: s) (height (x : ℝ))
        (((bitClock a * n : ℕ) : ℝ) + k) z ∧
      (wordClock (repeatWord n a ++ b :: v) : ℝ) ≤
        (((bitClock a * n : ℕ) : ℝ) + k) + 10 := by
  have hp : Successful (repeatWord n a) x :=
    successful_prefix h
  have hs :
      Successful (b :: v) (walk (repeatWord n a) x) :=
    successful_suffix h
  have ha :=
    actual_nonterminal_allows a b n x hn hp hab hs.2.1
  refine ⟨SlotKernel.Trace.cons ha ht, ?_⟩
  rw [wordClock_append, wordClock_repeat, Nat.cast_add]
  linarith only [hk]

theorem phase_trace_of_length (m : ℕ) :
    ∀ (a : Letter) (w : List Letter) (x r : ℕ),
      (a :: w).length = m →
      Successful (a :: w) x →
      aRuns (a :: w) ≤ r →
      ∃ k z : ℝ,
        SlotKernel.Trace (phaseSlots a r) (height (x : ℝ)) k z ∧
        (wordClock (a :: w) : ℝ) ≤ k + 10 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
      intro a w x r hlen h hruns
      obtain ⟨n, v, hn, heq, hshort, hv⟩ :=
        first_run_decomposition a w
      have hfull : Successful (repeatWord n a ++ v) x := by
        rw [← heq]
        exact h
      have hp : Successful (repeatWord n a) x :=
        successful_prefix hfull
      have hs : Successful v (walk (repeatWord n a) x) :=
        successful_suffix hfull
      have hvlt : v.length < m := by omega
      cases a with
      | A =>
          cases r with
          | zero =>
              change 1 + aRunsFrom true w ≤ 0 at hruns
              omega
          | succ r =>
              have hcount : aRuns (.A :: w) = 1 + aRuns v := by
                rw [heq]
                exact aRuns_repeatA_boundary n v hn hv
              have htail : aRuns v ≤ r := by omega
              rcases hv with rfl | ⟨b, u, rfl, hab⟩
              · obtain ⟨k, z, ht, hk⟩ :=
                  trace_after_final_run .A n x (SlotKernel.pattern r) hn hp
                refine ⟨k, z, ht, ?_⟩
                rw [heq, List.append_nil]
                exact hk
              · cases b with
                | A => exact False.elim (hab rfl)
                | B =>
                    obtain ⟨k, z, ht, hk⟩ :=
                      ih (Letter.B :: u).length hvlt .B u
                        (walk (repeatWord n .A) x) r rfl hs htail
                    obtain ⟨ht', hk'⟩ :=
                      trace_after_nonterminal_run .A .B n x u
                        (phaseSlots .B r) k z hn hab hfull ht hk
                    refine ⟨((bitClock .A * n : ℕ) : ℝ) + k, z, ht', ?_⟩
                    simpa only [← heq] using hk'
      | B =>
          have hcount : aRuns (.B :: w) = aRuns v := by
            rw [heq, aRuns_repeatB_append]
          have htail : aRuns v ≤ r := by omega
          rcases hv with rfl | ⟨b, u, rfl, hab⟩
          · obtain ⟨k, z, ht, hk⟩ :=
              trace_after_final_run .B n x (phaseSlots .A r) hn hp
            refine ⟨k, z, ?_, ?_⟩
            · rw [phaseSlots_B]
              exact ht
            · rw [heq, List.append_nil]
              exact hk
          · cases b with
            | A =>
                obtain ⟨k, z, ht, hk⟩ :=
                  ih (Letter.A :: u).length hvlt .A u
                    (walk (repeatWord n .B) x) r rfl hs htail
                obtain ⟨ht', hk'⟩ :=
                  trace_after_nonterminal_run .B .A n x u
                    (phaseSlots .A r) k z hn hab hfull ht hk
                refine ⟨((bitClock .B * n : ℕ) : ℝ) + k, z, ?_, ?_⟩
                · rw [phaseSlots_B]
                  exact ht'
                · simpa only [← heq] using hk'
            | B => exact False.elim (hab rfl)

theorem wordSlotCertificate_of_runs {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hruns : aRuns w ≤ 104) :
    WordSlotCertificate w x := by
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons a w =>
      obtain ⟨k, z, ht, hk⟩ :=
        phase_trace_of_length (a :: w).length a w x 104 rfl h hruns
      cases a with
      | A =>
          have hxN : 809 ≤ x := successful_input_lower_bound h
          have hx : (809 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hxN
          have hh : (31 / 8 : ℝ) ≤ height (x : ℝ) :=
            (terminal_height_gt (by linarith : (27 : ℝ) ≤ (x : ℝ))).le
          have hzero :=
            SlotKernel.allows_zero .B (height (x : ℝ)) hh
          refine ⟨k, z, ?_, hk⟩
          change SlotKernel.Trace (phaseSlots .B 104)
            (height (x : ℝ)) k z
          rw [phaseSlots_B]
          simpa only [zero_add] using (SlotKernel.Trace.cons hzero ht)
      | B =>
          exact ⟨k, z, ht, hk⟩

theorem bound227_of_runs {w : List Letter} {x : ℕ}
    (h : Successful w x) (hne : w ≠ [])
    (hruns : aRuns w ≤ 104) :
    (wordClock w : ℝ) < 227 * logTwo (x : ℝ) := by
  exact bound227_of_wordSlotCertificate h hne
    (wordSlotCertificate_of_runs h hne hruns)

theorem guard_deterministic {a b : Letter} {x : ℕ}
    (ha : Guard a x) (hb : Guard b x) : a = b := by
  have hclock : bitClock a = bitClock b :=
    ((guard_iff_padic a x).mp ha).symm.trans
      ((guard_iff_padic b x).mp hb)
  cases a <;> cases b
  · rfl
  · norm_num [bitClock] at hclock
  · norm_num [bitClock] at hclock
  · rfl

theorem successful_prefix_of_isPrefix
    {u v : List Letter} {x : ℕ}
    (hp : List.IsPrefix u v)
    (hv : Successful v x) : Successful u x := by
  rcases hp with ⟨t, rfl⟩
  exact successful_prefix hv

theorem follows_prefix_comparable :
    ∀ (u v : List Letter) (x : ℕ),
      Follows u x → Follows v x →
        List.IsPrefix u v ∨ List.IsPrefix v u := by
  intro u
  induction u with
  | nil =>
      intro v _ _ _
      exact Or.inl ⟨v, rfl⟩
  | cons a u ih =>
      intro v x hu hv
      cases v with
      | nil =>
          exact Or.inr ⟨a :: u, rfl⟩
      | cons b v =>
          have hab : a = b := guard_deterministic hu.1 hv.1
          subst b
          rcases ih v (step a x) hu.2 hv.2 with hp | hp
          · left
            rcases hp with ⟨t, ht⟩
            exact ⟨t, congrArg (List.cons a) ht⟩
          · right
            rcases hp with ⟨t, ht⟩
            exact ⟨t, congrArg (List.cons a) ht⟩

theorem successful_prefix_comparable
    {u v : List Letter} {x : ℕ}
    (hu : Successful u x) (hv : Successful v x) :
    List.IsPrefix u v ∨ List.IsPrefix v u := by
  exact follows_prefix_comparable u v x hu.2 hv.2

theorem wordClock_length_bounds (w : List Letter) :
    11 * w.length ≤ wordClock w ∧
      wordClock w ≤ 16 * w.length := by
  induction w with
  | nil =>
      norm_num [wordClock]
  | cons a w ih =>
      rcases ih with ⟨hlo, hhi⟩
      cases a <;>
        simp only [wordClock, bitClock, List.length_cons] <;>
        constructor <;> omega

theorem length_le_wordClock (w : List Letter) :
    w.length ≤ wordClock w := by
  have h := (wordClock_length_bounds w).1
  omega

theorem wordClock_pos {w : List Letter} (hw : w ≠ []) :
    0 < wordClock w := by
  cases w with
  | nil =>
      exact False.elim (hw rfl)
  | cons a w =>
      have hlo := (wordClock_length_bounds (a :: w)).1
      simp only [List.length_cons] at hlo
      omega


theorem wordClock_le_tau {w : List Letter} {x : ℕ}
    (hw : Successful w x) :
    (wordClock w : ℕ∞) ≤ tau x := by
  unfold tau
  exact le_iSup_of_le w (le_iSup_of_le hw le_rfl)

theorem tau_le_nat_iff (x N : ℕ) :
    tau x ≤ (N : ℕ∞) ↔
      ∀ w, Successful w x → wordClock w ≤ N := by
  constructor
  · intro h w hw
    exact WithTop.coe_le_coe.mp (le_trans (wordClock_le_tau hw) h)
  · intro h
    unfold tau
    refine iSup_le fun w => ?_
    refine iSup_le fun hw => ?_
    exact WithTop.coe_le_coe.mpr (h w hw)

theorem tau_le_floor_iff (x : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    tau x ≤ (Nat.floor b : ℕ∞) ↔
      ∀ w, Successful w x → (wordClock w : ℝ) ≤ b := by
  rw [tau_le_nat_iff]
  constructor
  · intro h w hw
    exact (Nat.le_floor_iff hb).mp (h w hw)
  · intro h w hw
    exact (Nat.le_floor_iff hb).mpr (h w hw)

theorem logTwo_pos_of_two_le {x : ℕ} (hx : 2 ≤ x) :
    0 < logTwo (x : ℝ) := by
  have hxR : (2 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast hx
  have hmono :=
    logTwo_mono (by norm_num : (0 : ℝ) < 2) hxR
  rw [logTwo_two] at hmono
  linarith



theorem hStar_iff_tauLogBound :
    HStar ↔ TauLogBound := by
  constructor
  · rintro ⟨θ, hθ, hbound⟩
    refine ⟨θ⁻¹, inv_pos.mpr hθ, ?_⟩
    intro x _hx hx2
    have hb : 0 ≤ θ⁻¹ * logTwo (x : ℝ) :=
      mul_nonneg (inv_pos.mpr hθ).le
        (logTwo_pos_of_two_le hx2).le
    apply (tau_le_floor_iff x hb).mpr
    intro w hw
    by_cases hnil : w = []
    · subst w
      simpa only [wordClock, Nat.cast_zero] using hb
    · have hclock := hbound w x hnil hw
      simpa only [div_eq_mul_inv, mul_comm] using hclock
  · rintro ⟨C, hC, hbound⟩
    refine ⟨C⁻¹, inv_pos.mpr hC, ?_⟩
    intro w x _hne hw
    have hx2 : 2 ≤ x :=
      le_trans (by norm_num : (2 : ℕ) ≤ 9)
        (native_ge_nine hw.1)
    have hb : 0 ≤ C * logTwo (x : ℝ) :=
      mul_nonneg hC.le (logTwo_pos_of_two_le hx2).le
    have hclock : (wordClock w : ℝ) ≤ C * logTwo (x : ℝ) :=
      (tau_le_floor_iff x hb).mp
        (hbound x hw.1 hx2) w hw
    simpa only [div_eq_mul_inv, inv_inv, mul_comm] using hclock

theorem tau_lt_top_of_hStar (hH : HStar) {x : ℕ}
    (hx : Native x) :
    tau x < ⊤ := by
  rcases hStar_iff_tauLogBound.mp hH with ⟨C, _hC, hbound⟩
  have hx2 : 2 ≤ x :=
    le_trans (by norm_num : (2 : ℕ) ≤ 9)
      (native_ge_nine hx)
  have hfinite :
      (Nat.floor (C * logTwo (x : ℝ)) : ℕ∞) < ⊤ := by
    simp
  exact lt_of_le_of_lt (hbound x hx hx2) hfinite

theorem tau_eq_top_iff_forall_length (x : ℕ) :
    tau x = ⊤ ↔
      ∀ n : ℕ, ∃ w : List Letter, Successful w x ∧ w.length = n := by
  classical
  constructor
  · intro htop n
    by_contra hnone
    have hbound : tau x ≤ ((16 * n : ℕ) : ℕ∞) := by
      apply (tau_le_nat_iff x (16 * n)).2
      intro w hw
      have hlen : w.length < n := by
        by_contra hlarge
        have hnle : n ≤ w.length := by omega
        apply hnone
        exact ⟨w.take n,
          successful_prefix_of_isPrefix (List.take_prefix n w) hw,
          List.length_take_of_le hnle⟩
      have hclock := (wordClock_length_bounds w).2
      omega
    have hfinite : ((16 * n : ℕ) : ℕ∞) < ⊤ := WithTop.coe_lt_top (16 * n)
    have htop_le : (⊤ : ℕ∞) ≤ ((16 * n : ℕ) : ℕ∞) := by
      simpa only [htop] using hbound
    exact (not_le_of_gt hfinite) htop_le
  · intro hlengths
    apply ENat.eq_top_iff_forall_ge.mpr
    intro n
    obtain ⟨w, hw, hlen⟩ := hlengths n
    have hclock : n ≤ wordClock w := by
      have hlength := length_le_wordClock w
      omega
    have hcast : (n : ℕ∞) ≤ (wordClock w : ℕ∞) := by
      exact_mod_cast hclock
    exact le_trans hcast (wordClock_le_tau hw)

theorem no_infinite_itinerary_of_hStar
    (hH : HStar) {x : ℕ} (hx : Native x) :
    ¬ (∀ n : ℕ, ∃ w : List Letter,
      Successful w x ∧ w.length = n) := by
  intro hlengths
  exact (ne_of_lt (tau_lt_top_of_hStar hH hx))
    ((tau_eq_top_iff_forall_length x).2 hlengths)

def repeatBlock (w : List Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => w ++ repeatBlock w n

theorem wordClock_repeatBlock (w : List Letter) (n : ℕ) :
    wordClock (repeatBlock w n) = n * wordClock w := by
  induction n with
  | zero =>
      simp [repeatBlock, wordClock]
  | succ n ih =>
      change wordClock (w ++ repeatBlock w n) =
        (n + 1) * wordClock w
      rw [wordClock_append, ih, Nat.succ_mul]
      omega

theorem successful_repeatBlock_of_cycle
    {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hclose : walk w x = x) (n : ℕ) :
    Successful (repeatBlock w n) x := by
  induction n with
  | zero =>
      exact ⟨hw.1, trivial⟩
  | succ n ih =>
      refine ⟨hw.1, ?_⟩
      change Follows (w ++ repeatBlock w n) x
      apply (follows_append w (repeatBlock w n) x).2
      refine ⟨hw.2, ?_⟩
      rw [hclose]
      exact ih.2

theorem tau_eq_top_of_cycle
    {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hne : w ≠ [])
    (hclose : walk w x = x) :
    tau x = ⊤ := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro n
  have hpositive : 0 < wordClock w := wordClock_pos hne
  have hone : 1 ≤ wordClock w := by omega
  have hclock : n ≤ wordClock (repeatBlock w n) := by
    rw [wordClock_repeatBlock]
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n hone
  have hcast :
      (n : ℕ∞) ≤ (wordClock (repeatBlock w n) : ℕ∞) := by
    exact_mod_cast hclock
  exact le_trans hcast
    (wordClock_le_tau (successful_repeatBlock_of_cycle hw hclose n))

theorem no_cycle_of_tau_lt_top
    {x : ℕ} (hfinite : tau x < ⊤)
    {w : List Letter} (hw : Successful w x) (hne : w ≠ []) :
    walk w x ≠ x := by
  intro hclose
  exact (ne_of_lt hfinite) (tau_eq_top_of_cycle hw hne hclose)

theorem no_cycle_of_hStar
    (hH : HStar) {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hne : w ≠ []) :
    walk w x ≠ x := by
  exact no_cycle_of_tau_lt_top
    (tau_lt_top_of_hStar hH hw.1) hw hne

theorem hStar_no_native_cycle (hH : HStar) :
    ¬ ∃ (w : List Letter) (x : ℕ),
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  rintro ⟨_, _, hne, hw, hclose⟩
  exact (no_cycle_of_hStar hH hw hne) hclose

theorem successful_cylinder_modEq
    {w : List Letter} {x y : ℕ}
    (hx : Successful w x) (hy : Successful w y) :
    Nat.ModEq (10 * 2 ^ wordClock w) x y := by
  induction w generalizing x y with
  | nil =>
      change x % 10 = y % 10
      exact Eq.trans hx.1 (Eq.symm hy.1)
  | cons a w ih =>
      have ht := ih (x := step a x) (y := step a y)
        (successful_tail hx) (successful_tail hy)
      have hm := Nat.ModEq.mul_left' (2 ^ bitClock a) ht
      rw [step_equation a x hx.2.1, step_equation a y hy.2.1] at hm
      have h23 : Nat.Coprime 2 3 := by norm_num
      have h103 : Nat.Coprime 10 3 := by norm_num
      have hc : Nat.Coprime
          (2 ^ bitClock a * (10 * 2 ^ wordClock w)) 3 :=
        (h23.pow_left (bitClock a)).mul_left
          (h103.mul_left (h23.pow_left (wordClock w)))
      have hd := Nat.ModEq.cancel_left_of_coprime
        (hc.pow_right (ternaryClock a))
        (Nat.ModEq.add_right_cancel' (offset a) hm)
      have hmod :
          2 ^ bitClock a * (10 * 2 ^ wordClock w) =
            10 * 2 ^ wordClock (a :: w) := by
        simp only [wordClock, pow_add]
        ring
      rw [hmod] at hd
      exact hd

theorem successful_eq_of_lt_cylinder
    {w : List Letter} {x y : ℕ}
    (hx : Successful w x) (hy : Successful w y)
    (hxm : x < 10 * 2 ^ wordClock w)
    (hym : y < 10 * 2 ^ wordClock w) : x = y := by
  exact (successful_cylinder_modEq hx hy).eq_of_lt_of_lt hxm hym

theorem successful_eq_of_le_of_cylinder_gt
    {w : List Letter} {x y N : ℕ}
    (hx : Successful w x) (hy : Successful w y)
    (hxN : x ≤ N) (hyN : y ≤ N)
    (hmod : N < 10 * 2 ^ wordClock w) : x = y := by
  exact successful_eq_of_lt_cylinder hx hy
    (lt_of_le_of_lt hxN hmod) (lt_of_le_of_lt hyN hmod)

theorem successful_cylinder_card_le_one
    {w : List Letter} {N : ℕ} {s : Finset ℕ}
    (hmod : N < 10 * 2 ^ wordClock w)
    (hs : ∀ x ∈ s, x ≤ N ∧ Successful w x) :
    s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact successful_eq_of_le_of_cylinder_gt
    (hs x hx).2 (hs y hy).2 (hs x hx).1 (hs y hy).1 hmod

theorem guarded_step_predecessor_unique
    {a b : Letter} {x y : ℕ}
    (hx : Guard a x) (hy : Guard b y)
    (hxy : step a x = step b y) :
    a = b ∧ x = y := by
  have hx' := step_equation a x hx
  have hy' := step_equation b y hy
  rw [hxy] at hx'
  cases a <;> cases b <;>
    norm_num [bitClock, ternaryClock, offset] at hx' hy' ⊢ <;>
    omega

theorem follows_reverse_unique :
    ∀ (u v : List Letter) (x y : ℕ),
      u.length = v.length →
      Follows u x →
      Follows v y →
      walk u x = walk v y →
      u = v ∧ x = y := by
  intro u
  induction u with
  | nil =>
      intro v x y hlen _ _ hxy
      cases v with
      | nil =>
          exact ⟨rfl, hxy⟩
      | cons b v =>
          simp at hlen
  | cons a u ih =>
      intro v x y hlen hu hv hxy
      cases v with
      | nil =>
          simp at hlen
      | cons b v =>
          have hlen' : u.length = v.length := by
            simp only [List.length_cons] at hlen
            omega
          rcases ih v (step a x) (step b y)
              hlen' hu.2 hv.2 hxy with ⟨huv, hstep⟩
          rcases guarded_step_predecessor_unique
              hu.1 hv.1 hstep with ⟨hab, hxy'⟩
          exact ⟨by rw [hab, huv], hxy'⟩

theorem successful_reverse_unique
    {u v : List Letter} {x y : ℕ}
    (hu : Successful u x) (hv : Successful v y)
    (hlen : u.length = v.length)
    (hxy : walk u x = walk v y) :
    u = v ∧ x = y := by
  exact follows_reverse_unique u v x y hlen hu.2 hv.2 hxy

theorem successful_walk_injOn (w : List Letter) :
    Set.InjOn (walk w) {x : ℕ | Successful w x} := by
  intro x hx y hy hxy
  exact (successful_reverse_unique hx hy rfl hxy).2

theorem successful_fixed_length_fiber_subsingleton (n z : ℕ) :
    Set.Subsingleton
      {x : ℕ | ∃ w : List Letter,
        w.length = n ∧ Successful w x ∧ walk w x = z} := by
  rintro x ⟨u, hu, hux, huz⟩ y ⟨v, hv, hvy, hvz⟩
  exact (successful_reverse_unique hux hvy
    (hu.trans hv.symm) (huz.trans hvz.symm)).2

theorem successful_fixed_length_fiber_card_le_one
    {n z : ℕ} {s : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w : List Letter,
      w.length = n ∧ Successful w x ∧ walk w x = z) :
    s.card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact (successful_fixed_length_fiber_subsingleton n z)
    (hs x hx) (hs y hy)




theorem isClockCutoff_nil_iff (h : ℕ) :
    IsClockCutoff h [] ↔ h = 0 := by
  constructor
  · intro hh
    have hle := hh.1
    change h ≤ 0 at hle
    omega
  · rintro rfl
    exact (isClockCutoff_zero_iff []).2 rfl


theorem mem_clockCutoffWords_cons
    (h : ℕ) (a : Letter) (w : List Letter) :
    a :: w ∈ clockCutoffWords (h + 1) ↔
      w ∈ clockCutoffWords (h + 1 - bitClock a) := by
  cases a <;> simp [clockCutoffWords, bitClock]

theorem mem_clockCutoffWords_iff (h : ℕ) (w : List Letter) :
    w ∈ clockCutoffWords h ↔ IsClockCutoff h w := by
  induction h using Nat.strong_induction_on generalizing w with
  | h h ih =>
      cases h with
      | zero =>
          simp only [clockCutoffWords, Finset.mem_singleton,
            isClockCutoff_zero_iff]
      | succ h =>
          cases w with
          | nil =>
              rw [isClockCutoff_nil_iff]
              simp [clockCutoffWords]
          | cons a w =>
              rw [mem_clockCutoffWords_cons, isClockCutoff_cons_iff]
              have hlt : h + 1 - bitClock a < h + 1 := by
                cases a <;> norm_num [bitClock]
              simpa using ih (h + 1 - bitClock a) hlt (w := w)

theorem clockCutoff_clock_bounds
    {h : ℕ} {w : List Letter} (hw : IsClockCutoff h w) :
    h ≤ wordClock w ∧ wordClock w ≤ h + 15 := by
  refine ⟨hw.1, ?_⟩
  induction w generalizing h with
  | nil =>
      simp [wordClock]
  | cons a w ih =>
      have hh := (isClockCutoff_cons_iff h a w).1 hw
      have hpos := hh.1
      by_cases hsmall : h ≤ bitClock a
      · have hzero : h - bitClock a = 0 := by omega
        have hwzero : IsClockCutoff 0 w := by
          simpa only [hzero] using hh.2
        have hnil := (isClockCutoff_zero_iff w).1 hwzero
        subst w
        have hbit : bitClock a ≤ 16 := by
          cases a <;> norm_num [bitClock]
        change bitClock a + 0 ≤ h + 15
        omega
      · have htail := ih (h := h - bitClock a) hh.2
        change bitClock a + wordClock w ≤ h + 15
        omega

theorem mem_clockCutoffWords_clock_bounds
    {h : ℕ} {w : List Letter} (hw : w ∈ clockCutoffWords h) :
    h ≤ wordClock w ∧ wordClock w ≤ h + 15 :=
  clockCutoff_clock_bounds ((mem_clockCutoffWords_iff h w).1 hw)

theorem clockCutoff_eq_of_prefix
    {h : ℕ} {u v : List Letter}
    (hu : IsClockCutoff h u) (hv : IsClockCutoff h v)
    (hp : List.IsPrefix u v) : u = v := by
  by_contra hne
  have hlo := hu.1
  have hhi := hv.2 u hp hne
  omega

theorem clockCutoffWords_eq_of_prefix
    {h : ℕ} {u v : List Letter}
    (hu : u ∈ clockCutoffWords h) (hv : v ∈ clockCutoffWords h)
    (hp : List.IsPrefix u v) : u = v :=
  clockCutoff_eq_of_prefix
    ((mem_clockCutoffWords_iff h u).1 hu)
    ((mem_clockCutoffWords_iff h v).1 hv) hp

theorem clockCutoff_eq_of_common_prefix
    {h : ℕ} {u v w : List Letter}
    (hu : IsClockCutoff h u) (hv : IsClockCutoff h v)
    (hup : List.IsPrefix u w) (hvp : List.IsPrefix v w) :
    u = v := by
  rcases List.prefix_or_prefix_of_prefix hup hvp with hp | hp
  · exact clockCutoff_eq_of_prefix hu hv hp
  · exact (clockCutoff_eq_of_prefix hv hu hp).symm


theorem existsUnique_clockCutoff_prefix
    {h : ℕ} {w : List Letter} (hw : h ≤ wordClock w) :
    ∃! u : List Letter,
      u ∈ clockCutoffWords h ∧ List.IsPrefix u w := by
  rcases exists_clockCutoff_prefix hw with ⟨u, hu, hup⟩
  refine ⟨u, ⟨(mem_clockCutoffWords_iff h u).2 hu, hup⟩, ?_⟩
  rintro v ⟨hv, hvp⟩
  exact clockCutoff_eq_of_common_prefix
    ((mem_clockCutoffWords_iff h v).1 hv) hu hvp hup

theorem existsUnique_successful_clockCutoff_prefix
    {h x : ℕ} {w : List Letter}
    (hw : Successful w x) (hclock : h ≤ wordClock w) :
    ∃! u : List Letter,
      u ∈ clockCutoffWords h ∧
        List.IsPrefix u w ∧ Successful u x := by
  rcases existsUnique_clockCutoff_prefix hclock with ⟨u, hu, huniq⟩
  refine ⟨u, ⟨hu.1, hu.2, successful_prefix_of_isPrefix hu.2 hw⟩, ?_⟩
  rintro v ⟨hv, hvp, _⟩
  exact huniq v ⟨hv, hvp⟩

theorem existsUnique_successful_clockCutoff
    {h x : ℕ}
    (hex : ∃ w : List Letter, Successful w x ∧ h ≤ wordClock w) :
    ∃! w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  rcases hex with ⟨v, hv, hclock⟩
  rcases existsUnique_clockCutoff_prefix hclock with ⟨u, ⟨hu, hup⟩, _⟩
  have hux := successful_prefix_of_isPrefix hup hv
  refine ⟨u, ⟨hu, hux⟩, ?_⟩
  rintro w ⟨hw, hwx⟩
  rcases successful_prefix_comparable hwx hux with hp | hp
  · exact clockCutoffWords_eq_of_prefix hw hu hp
  · exact (clockCutoffWords_eq_of_prefix hu hw hp).symm

theorem existsUnique_clockCutoff_of_tau_eq_top
    {h x : ℕ} (ht : tau x = ⊤) :
    ∃! w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  rcases (tau_eq_top_iff_forall_length x).1 ht h with ⟨w, hw, hlen⟩
  apply existsUnique_successful_clockCutoff
  refine ⟨w, hw, ?_⟩
  have hclock := length_le_wordClock w
  omega

def cutoffWordWeight (a b : ℝ) : List Letter → ℝ
  | [] => 1
  | .A :: w => a * cutoffWordWeight a b w
  | .B :: w => b * cutoffWordWeight a b w

theorem cutoffWordWeight_eq_counts (a b : ℝ) (w : List Letter) :
    cutoffWordWeight a b w =
      a ^ w.count Letter.A * b ^ w.count Letter.B := by
  induction w with
  | nil =>
      simp [cutoffWordWeight]
  | cons e w ih =>
      cases e <;>
        simp [cutoffWordWeight, ih, pow_succ] <;>
        ring

theorem clockCutoff_cons_images_disjoint
    (s t : Finset (List Letter)) :
    Disjoint (s.image (List.cons Letter.A))
      (t.image (List.cons Letter.B)) := by
  apply Finset.disjoint_left.mpr
  intro w hwA hwB
  rcases Finset.mem_image.mp hwA with ⟨u, _, rfl⟩
  rcases Finset.mem_image.mp hwB with ⟨v, _, hv⟩
  have hBA : Letter.B = Letter.A := (List.cons.inj hv).1
  cases hBA

theorem cutoffWordWeight_sum_cons
    (a b : ℝ) (e : Letter) (s : Finset (List Letter)) :
    (∑ w ∈ s.image (List.cons e), cutoffWordWeight a b w) =
      (match e with | .A => a | .B => b) *
        ∑ w ∈ s, cutoffWordWeight a b w := by
  have hinj : Set.InjOn (List.cons e) (s : Set (List Letter)) := by
    intro u _ v _ huv
    exact (List.cons.inj huv).2
  rw [Finset.sum_image hinj]
  cases e <;> simp only [cutoffWordWeight, Finset.mul_sum]

theorem clockCutoff_weight_sum_le_one
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : ℕ) :
    (∑ w ∈ clockCutoffWords h, cutoffWordWeight a b w) ≤ 1 := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
      cases h with
      | zero =>
          simp [clockCutoffWords, cutoffWordWeight]
      | succ h =>
          have hA := ih (h + 1 - 11) (by omega)
          have hB := ih (h + 1 - 16) (by omega)
          rw [clockCutoffWords]
          rw [Finset.sum_union (clockCutoff_cons_images_disjoint _ _)]
          rw [cutoffWordWeight_sum_cons, cutoffWordWeight_sum_cons]
          have hA' := mul_le_mul_of_nonneg_left hA ha
          have hB' := mul_le_mul_of_nonneg_left hB hb
          simp only [mul_one] at hA' hB'
          change
            a * (∑ w ∈ clockCutoffWords (h + 1 - 11),
              cutoffWordWeight a b w) +
            b * (∑ w ∈ clockCutoffWords (h + 1 - 16),
              cutoffWordWeight a b w) ≤ 1
          linarith

theorem clockCutoff_count_weight_sum_le_one
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b ≤ 1)
    (h : ℕ) :
    (∑ w ∈ clockCutoffWords h,
      a ^ w.count Letter.A * b ^ w.count Letter.B) ≤ 1 := by
  simpa only [cutoffWordWeight_eq_counts] using
    clockCutoff_weight_sum_le_one a b ha hb hab h



theorem cutoffWeightA_nonneg : 0 ≤ cutoffWeightA := by
  norm_num [cutoffWeightA]

theorem cutoffWeightB_nonneg : 0 ≤ cutoffWeightB := by
  norm_num [cutoffWeightB]

theorem cutoffWeight_sum :
    cutoffWeightA + cutoffWeightB = 1999 / 2000 := by
  norm_num [cutoffWeightA, cutoffWeightB]

theorem cutoffWeight_sum_le_one :
    cutoffWeightA + cutoffWeightB ≤ 1 := by
  norm_num [cutoffWeightA, cutoffWeightB]

theorem clockCutoff_rational_weight_sum_le_one (h : ℕ) :
    (∑ w ∈ clockCutoffWords h,
      cutoffWeightA ^ w.count Letter.A *
        cutoffWeightB ^ w.count Letter.B) ≤ 1 := by
  exact clockCutoff_count_weight_sum_le_one
    cutoffWeightA cutoffWeightB cutoffWeightA_nonneg
    cutoffWeightB_nonneg cutoffWeight_sum_le_one h

theorem successful_word_family_card_le
    {N h : ℕ} {s : Finset ℕ} {W : Finset (List Letter)}
    (hmod : N < 10 * 2 ^ h)
    (hW : ∀ w ∈ W, h ≤ wordClock w)
    (hs : ∀ x ∈ s, x ≤ N ∧ ∃ w ∈ W, Successful w x) :
    s.card ≤ W.card := by
  classical
  have hex :
      ∀ x : ℕ, ∃ w : List Letter,
        x ∈ s → w ∈ W ∧ Successful w x := by
    intro x
    by_cases hx : x ∈ s
    · rcases (hs x hx).2 with ⟨w, hw, hsuccess⟩
      exact ⟨w, fun _ => ⟨hw, hsuccess⟩⟩
    · exact ⟨[], fun h => False.elim (hx h)⟩
  choose f hf using hex
  apply Finset.card_le_card_of_injOn f
  · intro x hx
    exact (hf x hx).1
  · intro x hx y hy hxy
    have hy' : Successful (f x) y := by
      rw [hxy]
      exact (hf y hy).2
    have hclock : h ≤ wordClock (f x) :=
      hW (f x) (hf x hx).1
    have hpow : 2 ^ h ≤ 2 ^ wordClock (f x) :=
      Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hclock
    have hmod' : N < 10 * 2 ^ wordClock (f x) := by
      omega
    exact successful_eq_of_le_of_cylinder_gt
      (hf x hx).2 hy' (hs x hx).1 (hs y hy).1 hmod'

def clockCutoffStarts (N h : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun x => ∃ w ∈ clockCutoffWords h, Successful w x)

theorem mem_clockCutoffStarts {N h x : ℕ} :
    x ∈ clockCutoffStarts N h ↔
      x ≤ N ∧ ∃ w ∈ clockCutoffWords h, Successful w x := by
  classical
  simp only [clockCutoffStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem clockCutoffStarts_card_le (N h : ℕ)
    (hmod : N < 10 * 2 ^ h) :
    (clockCutoffStarts N h).card ≤ (clockCutoffWords h).card := by
  apply successful_word_family_card_le hmod
  · intro w hw
    exact (mem_clockCutoffWords_clock_bounds hw).1
  · intro x hx
    exact mem_clockCutoffStarts.mp hx

theorem le_two_pow_ceil_logTwo (N : ℝ) :
    N ≤ (2 : ℝ) ^ Nat.ceil (logTwo N) := by
  by_contra hN
  have hlt : (2 : ℝ) ^ Nat.ceil (logTwo N) < N :=
    lt_of_not_ge hN
  have hlog := logTwo_lt
    (by positivity : 0 < (2 : ℝ) ^ Nat.ceil (logTwo N)) hlt
  rw [logTwo_pow, logTwo_two, mul_one] at hlog
  have hceil := Nat.le_ceil (logTwo N)
  exact (not_lt_of_ge hceil) hlog

theorem nat_le_two_pow_ceil_logTwo (N : ℕ) :
    N ≤ 2 ^ Nat.ceil (logTwo (N : ℝ)) := by
  have h := le_two_pow_ceil_logTwo (N : ℝ)
  exact_mod_cast h

theorem nat_lt_cylinder_at_ceil_logTwo (N : ℕ) :
    N < 10 * 2 ^ Nat.ceil (logTwo (N : ℝ)) := by
  have hN := nat_le_two_pow_ceil_logTwo N
  have hp : 0 < (2 : ℕ) ^ Nat.ceil (logTwo (N : ℝ)) := by
    positivity
  omega

theorem clockCutoffStarts_card_le_nat_ceil_logTwo (N : ℕ) :
    (clockCutoffStarts N (Nat.ceil (logTwo (N : ℝ)))).card ≤
      (clockCutoffWords (Nat.ceil (logTwo (N : ℝ)))).card := by
  exact clockCutoffStarts_card_le N _
    (nat_lt_cylinder_at_ceil_logTwo N)

theorem floor_lt_cylinder_at_ceil_logTwo
    {N : ℝ} (hN : 0 ≤ N) :
    Nat.floor N < 10 * 2 ^ Nat.ceil (logTwo N) := by
  have hfloor : (Nat.floor N : ℝ) ≤ N := Nat.floor_le hN
  have hpow := le_two_pow_ceil_logTwo N
  have hp : 0 < (2 : ℝ) ^ Nat.ceil (logTwo N) := by
    positivity
  have hlt :
      (Nat.floor N : ℝ) < 10 * (2 : ℝ) ^ Nat.ceil (logTwo N) := by
    linarith
  exact_mod_cast hlt

theorem mem_clockCutoffStarts_floor
    {N : ℝ} (hN : 0 ≤ N) {h x : ℕ} :
    x ∈ clockCutoffStarts (Nat.floor N) h ↔
      (x : ℝ) ≤ N ∧
        ∃ w ∈ clockCutoffWords h, Successful w x := by
  rw [mem_clockCutoffStarts, Nat.le_floor_iff hN]

theorem clockCutoffStarts_card_le_ceil_logTwo
    {N : ℝ} (hN : 0 ≤ N) :
    (clockCutoffStarts (Nat.floor N) (Nat.ceil (logTwo N))).card ≤
      (clockCutoffWords (Nat.ceil (logTwo N))).card := by
  exact clockCutoffStarts_card_le _ _
    (floor_lt_cylinder_at_ceil_logTwo hN)

def ReachesHeight (H : ℝ) (x : ℕ) : Prop :=
  ∃ w : List Letter, Successful w x ∧ H ≤ (walk w x : ℝ)



theorem reachesHeight_native {H : ℝ} {x : ℕ}
    (hx : ReachesHeight H x) : Native x := by
  rcases hx with ⟨w, hw, _⟩
  exact hw.1

theorem escapesStrict_native {x : ℕ}
    (hx : EscapesStrict x) : Native x := by
  rcases (tau_eq_top_iff_forall_length x).1 hx.1 0 with ⟨w, hw, _⟩
  exact hw.1

theorem reachesHeight_mono_height {H₁ H₂ : ℝ} {x : ℕ}
    (hH : H₁ ≤ H₂) (hx : ReachesHeight H₂ x) :
    ReachesHeight H₁ x := by
  rcases hx with ⟨w, hw, hreach⟩
  exact ⟨w, hw, le_trans hH hreach⟩

theorem reachesHeight_prepend
    {H : ℝ} {u : List Letter} {x : ℕ}
    (hu : Successful u x)
    (hhit : ReachesHeight H (walk u x)) :
    ReachesHeight H x := by
  rcases hhit with ⟨v, hv, hreach⟩
  refine ⟨u ++ v, ⟨hu.1, (follows_append u v x).2 ⟨hu.2, hv.2⟩⟩, ?_⟩
  simpa only [walk_append] using hreach

theorem reachesHeight_of_successful_prefix
    {H : ℝ} {u : List Letter} {x : ℕ}
    (hu : Successful u x)
    (hbefore : ∀ v : List Letter,
      List.IsPrefix v u → (walk v x : ℝ) < H)
    (hhit : ReachesHeight H x) :
    ReachesHeight H (walk u x) := by
  rcases hhit with ⟨v, hv, hreach⟩
  rcases successful_prefix_comparable hu hv with hp | hp
  · rcases hp with ⟨t, rfl⟩
    refine ⟨t, successful_suffix hv, ?_⟩
    simpa only [walk_append] using hreach
  · have hsmall := hbefore v hp
    linarith

theorem tau_eq_top_of_successful_prefix
    {u : List Letter} {x : ℕ}
    (hu : Successful u x) (hx : tau x = ⊤) :
    tau (walk u x) = ⊤ := by
  apply (tau_eq_top_iff_forall_length (walk u x)).2
  intro n
  rcases (tau_eq_top_iff_forall_length x).1 hx (u.length + n + 1)
      with ⟨v, hv, hlen⟩
  have hp : List.IsPrefix u v := by
    rcases successful_prefix_comparable hu hv with hp | hp
    · exact hp
    · have hle := hp.length_le
      omega
  rcases hp with ⟨t, rfl⟩
  have ht : Successful t (walk u x) := successful_suffix hv
  have hn : n ≤ t.length := by
    simp only [List.length_append] at hlen
    omega
  exact ⟨t.take n,
    successful_prefix_of_isPrefix (List.take_prefix n t) ht,
    List.length_take_of_le hn⟩

theorem strictWord_eq_append_singleton :
    ∀ w : List Letter, w ≠ [] →
      ∃ (u : List Letter) (a : Letter), w = u ++ [a] := by
  intro w
  induction w with
  | nil =>
      intro h
      exact False.elim (h rfl)
  | cons a w ih =>
      intro _
      cases w with
      | nil =>
          exact ⟨[], a, rfl⟩
      | cons b w =>
          rcases ih (by simp) with ⟨u, c, hu⟩
          refine ⟨a :: u, c, ?_⟩
          simpa only [List.cons_append] using congrArg (List.cons a) hu

theorem onStrictCycle_of_guarded_step
    {a : Letter} {x : ℕ}
    (hx : Native x) (hg : Guard a x)
    (hc : OnStrictCycle (step a x)) :
    OnStrictCycle x := by
  rcases hc with ⟨v, hvne, hv, hclose⟩
  rcases strictWord_eq_append_singleton v hvne with ⟨u, b, rfl⟩
  have hu := successful_prefix hv
  have hb := successful_suffix hv
  have hlast :
      step b (walk u (step a x)) = step a x := by
    simpa only [walk_append, walk] using hclose
  have hstate :
      walk u (step a x) = x :=
    (guarded_step_predecessor_unique hb.2.1 hg hlast).2
  refine ⟨a :: u, by simp, ⟨hx, hg, hu.2⟩, ?_⟩
  exact hstate

theorem onStrictCycle_of_successful_endpoint
    {u : List Letter} {x : ℕ}
    (hu : Successful u x) (hc : OnStrictCycle (walk u x)) :
    OnStrictCycle x := by
  induction u generalizing x with
  | nil =>
      exact hc
  | cons a u ih =>
      exact onStrictCycle_of_guarded_step hu.1 hu.2.1
        (ih (x := step a x) (successful_tail hu) hc)

theorem escapesStrict_of_successful_prefix
    {u : List Letter} {x : ℕ}
    (hu : Successful u x) (hx : EscapesStrict x) :
    EscapesStrict (walk u x) := by
  refine ⟨tau_eq_top_of_successful_prefix hu hx.1, ?_⟩
  intro hc
  exact hx.2 (onStrictCycle_of_successful_endpoint hu hc)

def heightHitStarts (N H : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.floor N + 1)).filter (ReachesHeight H)


def heightHitCount (N H : ℝ) : ℕ :=
  (heightHitStarts N H).card


theorem mem_heightHitStarts {N H : ℝ} {x : ℕ} :
    x ∈ heightHitStarts N H ↔
      x ≤ Nat.floor N ∧ ReachesHeight H x := by
  classical
  simp only [heightHitStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem mem_escapingStarts {N : ℝ} {x : ℕ} :
    x ∈ escapingStarts N ↔
      x ≤ Nat.floor N ∧ EscapesStrict x := by
  classical
  simp only [escapingStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem mem_heightHitStarts_real
    {N H : ℝ} (hN : 0 ≤ N) {x : ℕ} :
    x ∈ heightHitStarts N H ↔
      (x : ℝ) ≤ N ∧ ReachesHeight H x := by
  rw [mem_heightHitStarts, Nat.le_floor_iff hN]

theorem mem_escapingStarts_real
    {N : ℝ} (hN : 0 ≤ N) {x : ℕ} :
    x ∈ escapingStarts N ↔
      (x : ℝ) ≤ N ∧ EscapesStrict x := by
  rw [mem_escapingStarts, Nat.le_floor_iff hN]

theorem heightHitStarts_mono_bound {N₁ N₂ H : ℝ}
    (hN : N₁ ≤ N₂) :
    heightHitStarts N₁ H ⊆ heightHitStarts N₂ H := by
  intro x hx
  rcases mem_heightHitStarts.mp hx with ⟨hxN, hhit⟩
  exact mem_heightHitStarts.mpr
    ⟨le_trans hxN (Nat.floor_mono hN), hhit⟩

theorem escapingStarts_mono_bound {N₁ N₂ : ℝ}
    (hN : N₁ ≤ N₂) :
    escapingStarts N₁ ⊆ escapingStarts N₂ := by
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hxN, hesc⟩
  exact mem_escapingStarts.mpr
    ⟨le_trans hxN (Nat.floor_mono hN), hesc⟩

theorem heightHitStarts_antitone_height {N H₁ H₂ : ℝ}
    (hH : H₁ ≤ H₂) :
    heightHitStarts N H₂ ⊆ heightHitStarts N H₁ := by
  intro x hx
  rcases mem_heightHitStarts.mp hx with ⟨hxN, hhit⟩
  exact mem_heightHitStarts.mpr
    ⟨hxN, reachesHeight_mono_height hH hhit⟩

theorem heightHitCount_mono_bound {N₁ N₂ H : ℝ}
    (hN : N₁ ≤ N₂) :
    heightHitCount N₁ H ≤ heightHitCount N₂ H :=
  Finset.card_le_card (heightHitStarts_mono_bound hN)

theorem escapingCount_mono_bound {N₁ N₂ : ℝ}
    (hN : N₁ ≤ N₂) :
    escapingCount N₁ ≤ escapingCount N₂ :=
  Finset.card_le_card (escapingStarts_mono_bound hN)

theorem heightHitCount_antitone_height {N H₁ H₂ : ℝ}
    (hH : H₁ ≤ H₂) :
    heightHitCount N H₂ ≤ heightHitCount N H₁ :=
  Finset.card_le_card (heightHitStarts_antitone_height hH)

theorem escapingStarts_subset_clockCutoffStarts (N : ℝ) (h : ℕ) :
    escapingStarts N ⊆ clockCutoffStarts (Nat.floor N) h := by
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hxN, hesc⟩
  rcases existsUnique_clockCutoff_of_tau_eq_top (h := h) hesc.1
      with ⟨w, hw, _⟩
  exact mem_clockCutoffStarts.mpr ⟨hxN, w, hw.1, hw.2⟩

theorem escapingCount_le_clockCutoffStarts (N : ℝ) (h : ℕ) :
    escapingCount N ≤ (clockCutoffStarts (Nat.floor N) h).card :=
  Finset.card_le_card (escapingStarts_subset_clockCutoffStarts N h)

theorem escapingCount_le_cutoff_card
    {N : ℝ} (hN : 0 ≤ N) :
    escapingCount N ≤
      (clockCutoffWords (Nat.ceil (logTwo N))).card := by
  exact le_trans
    (escapingCount_le_clockCutoffStarts N (Nat.ceil (logTwo N)))
    (clockCutoffStarts_card_le_ceil_logTwo hN)

theorem reachesHeight_has_clockCutoff
    {H : ℝ} {h x : ℕ}
    (hhit : ReachesHeight H x)
    (hshort : ∀ w : List Letter, Successful w x →
      wordClock w < h → (walk w x : ℝ) < H) :
    ∃ w : List Letter, w ∈ clockCutoffWords h ∧ Successful w x := by
  rcases hhit with ⟨v, hv, hreach⟩
  have hclock : h ≤ wordClock v := by
    by_contra hbelow
    have hsmall := hshort v hv (by omega)
    linarith
  rcases existsUnique_successful_clockCutoff ⟨v, hv, hclock⟩
      with ⟨w, hw, _⟩
  exact ⟨w, hw⟩

theorem native_finset_card_le
    {N : ℕ} {S : Finset ℕ}
    (hS : ∀ x ∈ S, Native x ∧ x ≤ N) :
    S.card ≤ N := by
  classical
  have hcard : S.card ≤ (Finset.range N).card := by
    apply Finset.card_le_card_of_injOn (fun x : ℕ => x - 1)
    · intro x hx
      apply Finset.mem_range.mpr
      change x - 1 < N
      have hx9 := native_ge_nine (hS x hx).1
      have hxN := (hS x hx).2
      omega
    · intro x hx y hy hxy
      change x - 1 = y - 1 at hxy
      have hx9 := native_ge_nine (hS x hx).1
      have hy9 := native_ge_nine (hS y hy).1
      omega
  simpa only [Finset.card_range] using hcard

theorem heightHitCount_le_floor (N H : ℝ) :
    heightHitCount N H ≤ Nat.floor N := by
  apply native_finset_card_le
  intro x hx
  rcases mem_heightHitStarts.mp hx with ⟨hbound, hhit⟩
  exact ⟨reachesHeight_native hhit, hbound⟩

theorem escapingCount_le_floor (N : ℝ) :
    escapingCount N ≤ Nat.floor N := by
  apply native_finset_card_le
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hbound, hescape⟩
  exact ⟨escapesStrict_native hescape, hbound⟩

theorem heightHitCount_le_real
    {N H : ℝ} (hN : 0 ≤ N) :
    (heightHitCount N H : ℝ) ≤ N := by
  have hcount : (heightHitCount N H : ℝ) ≤ (Nat.floor N : ℝ) := by
    exact_mod_cast heightHitCount_le_floor N H
  exact hcount.trans (Nat.floor_le hN)

theorem escapingCount_le_real
    {N : ℝ} (hN : 0 ≤ N) :
    (escapingCount N : ℝ) ≤ N := by
  have hcount : (escapingCount N : ℝ) ≤ (Nat.floor N : ℝ) := by
    exact_mod_cast escapingCount_le_floor N
  exact hcount.trans (Nat.floor_le hN)

theorem cutoffWordWeight_nonneg
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (w : List Letter) :
    0 ≤ cutoffWordWeight a b w := by
  induction w with
  | nil =>
      norm_num [cutoffWordWeight]
  | cons e w ih =>
      cases e with
      | A => exact mul_nonneg ha ih
      | B => exact mul_nonneg hb ih

theorem cutoffWordWeight_pos
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : List Letter) :
    0 < cutoffWordWeight a b w := by
  induction w with
  | nil =>
      norm_num [cutoffWordWeight]
  | cons e w ih =>
      cases e with
      | A => exact mul_pos ha ih
      | B => exact mul_pos hb ih

theorem clockCutoff_weighted_subfamily_card_le
    {h : ℕ} {W : Finset (List Letter)} {δ : ℝ}
    (hW : W ⊆ clockCutoffWords h) (hδ : 0 < δ)
    (hweight : ∀ w ∈ W,
      δ ≤ cutoffWordWeight cutoffWeightA cutoffWeightB w) :
    (W.card : ℝ) ≤ 1 / δ := by
  have hcharge :
      (W.card : ℝ) * δ ≤
        ∑ w ∈ W, cutoffWordWeight cutoffWeightA cutoffWeightB w := by
    calc
      (W.card : ℝ) * δ = ∑ _w ∈ W, δ := by
        simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W, cutoffWordWeight cutoffWeightA cutoffWeightB w :=
        Finset.sum_le_sum hweight
  have hsum :
      (∑ w ∈ W, cutoffWordWeight cutoffWeightA cutoffWeightB w) ≤
        ∑ w ∈ clockCutoffWords h,
          cutoffWordWeight cutoffWeightA cutoffWeightB w :=
    Finset.sum_le_sum_of_subset_of_nonneg hW
      (fun w _ _ => cutoffWordWeight_nonneg
        cutoffWeightA_nonneg cutoffWeightB_nonneg w)
  have hmass := clockCutoff_weight_sum_le_one
    cutoffWeightA cutoffWeightB cutoffWeightA_nonneg
    cutoffWeightB_nonneg cutoffWeight_sum_le_one h
  exact (le_div_iff₀ hδ).2 (hcharge.trans (hsum.trans hmass))

theorem successful_cutoff_weighted_card_le
    {N h : ℕ} {S : Finset ℕ} {δ : ℝ}
    (hmod : N < 10 * 2 ^ h) (hδ : 0 < δ)
    (hS : ∀ x ∈ S, x ≤ N ∧
      ∃ w ∈ clockCutoffWords h, Successful w x ∧
        δ ≤ cutoffWordWeight cutoffWeightA cutoffWeightB w) :
    (S.card : ℝ) ≤ 1 / δ := by
  classical
  let W := (clockCutoffWords h).filter
    (fun w => δ ≤ cutoffWordWeight cutoffWeightA cutoffWeightB w)
  have hW : W ⊆ clockCutoffWords h := by
    intro w hw
    exact (Finset.mem_filter.mp hw).1
  have hcard : S.card ≤ W.card := by
    apply successful_word_family_card_le hmod
    · intro w hw
      exact (mem_clockCutoffWords_clock_bounds (hW hw)).1
    · intro x hx
      rcases hS x hx with ⟨hxN, w, hw, hsuccess, hweight⟩
      exact ⟨hxN, w, Finset.mem_filter.mpr ⟨hw, hweight⟩, hsuccess⟩
  have hcardReal : (S.card : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast hcard
  have hbound : (W.card : ℝ) ≤ 1 / δ :=
    clockCutoff_weighted_subfamily_card_le hW hδ
      (fun w hw => (Finset.mem_filter.mp hw).2)
  exact hcardReal.trans hbound

theorem logTwo_rpow {x : ℝ} (hx : 0 < x) (t : ℝ) :
    logTwo (x ^ (t : ℝ)) = t * logTwo x := by
  unfold logTwo
  rw [Real.log_rpow hx]
  ring

theorem logTwo_two_rpow (t : ℝ) :
    logTwo ((2 : ℝ) ^ (t : ℝ)) = t := by
  rw [logTwo_rpow (by norm_num : 0 < (2 : ℝ)), logTwo_two, mul_one]

theorem two_rpow_le_of_le_logTwo {x t : ℝ}
    (hx : 0 < x) (ht : t ≤ logTwo x) :
    (2 : ℝ) ^ (t : ℝ) ≤ x := by
  apply (Real.rpow_le_iff_le_log (by norm_num : 0 < (2 : ℝ)) hx).2
  change t ≤ Real.log x / Real.log 2 at ht
  exact (le_div_iff₀ log_two_pos).mp ht

theorem one_div_two_rpow_neg (t : ℝ) :
    1 / ((2 : ℝ) ^ (-t : ℝ)) = (2 : ℝ) ^ (t : ℝ) := by
  rw [Real.rpow_neg (by norm_num : 0 ≤ (2 : ℝ)) t]
  simp only [one_div, inv_inv]

theorem two_rpow_mul_logTwo {x : ℝ} (hx : 0 < x) (t : ℝ) :
    (2 : ℝ) ^ (t * logTwo x) = x ^ (t : ℝ) := by
  rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ)),
    Real.rpow_def_of_pos hx]
  congr 1
  unfold logTwo
  field_simp [ne_of_gt log_two_pos]


def r17Tilt : ℝ := 6 / 5


def r17LetterWeight : Letter → ℝ
  | .A => cutoffWeightA
  | .B => cutoffWeightB

def r17LogError (Y : ℝ) : ℝ :=
  ((7 : ℝ) / 81 / Y) / Real.log 2

theorem r17Exponent_pos : 0 < r17Exponent := by
  norm_num [r17Exponent]

theorem r17Exponent_nonneg : 0 ≤ r17Exponent := by
  norm_num [r17Exponent]

theorem r17Tilt_pos : 0 < r17Tilt := by
  norm_num [r17Tilt]

theorem r17Tilt_nonneg : 0 ≤ r17Tilt := by
  norm_num [r17Tilt]

theorem r17Multiplier_pos (a : Letter) :
    0 < r17Multiplier a := by
  cases a <;> norm_num [r17Multiplier]

theorem r17LetterWeight_pos (a : Letter) :
    0 < r17LetterWeight a := by
  cases a <;>
    norm_num [r17LetterWeight, cutoffWeightA, cutoffWeightB]

theorem r17LogError_nonneg {Y : ℝ} (hY : 0 < Y) :
    0 ≤ r17LogError Y := by
  unfold r17LogError
  exact div_nonneg
    (div_nonneg (by norm_num : 0 ≤ (7 : ℝ) / 81) hY.le)
    log_two_pos.le

theorem r17WeightA_small_power :
    (1 : ℝ) < cutoffWeightA ^ 197 * (2 : ℝ) ^ 139 := by
  norm_num [cutoffWeightA]

theorem r17WeightB_small_power :
    (1 : ℝ) < cutoffWeightB ^ 94 * (2 : ℝ) ^ 129 := by
  norm_num [cutoffWeightB]

theorem r17_logTwo_one : logTwo 1 = 0 := by
  norm_num [logTwo]

theorem r17LogWeightA_lower :
    -(139 : ℝ) / 197 < logTwo cutoffWeightA := by
  have hq : 0 < cutoffWeightA := by norm_num [cutoffWeightA]
  have hh := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    r17WeightA_small_power
  rw [r17_logTwo_one, logTwo_mul (pow_pos hq 197)
      (by positivity : 0 < (2 : ℝ) ^ 139),
    logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  linarith only [hh]

theorem r17LogWeightB_lower :
    -(129 : ℝ) / 94 < logTwo cutoffWeightB := by
  have hq : 0 < cutoffWeightB := by norm_num [cutoffWeightB]
  have hh := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    r17WeightB_small_power
  rw [r17_logTwo_one, logTwo_mul (pow_pos hq 94)
      (by positivity : 0 < (2 : ℝ) ^ 129),
    logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  linarith only [hh]

theorem r17Multiplier_log (a : Letter) :
    logTwo (r17Multiplier a) =
      (ternaryClock a : ℝ) * logTwo 3 - (bitClock a : ℝ) := by
  have hm :
      r17Multiplier a =
        (3 : ℝ) ^ ternaryClock a / (2 : ℝ) ^ bitClock a := by
    cases a <;>
      norm_num [r17Multiplier, ternaryClock, bitClock]
  rw [hm, logTwo_div
      (by positivity : 0 < (3 : ℝ) ^ ternaryClock a)
      (by positivity : 0 < (2 : ℝ) ^ bitClock a),
    logTwo_pow, logTwo_pow, logTwo_two, mul_one]

theorem r17_branch_log_weight (a : Letter) :
    r17Tilt * logTwo (r17Multiplier a) ≤
      logTwo (r17LetterWeight a) +
        r17Exponent * (bitClock a : ℝ) := by
  cases a with
  | A =>
      have hm := logTwo_A_multiplier_lt
      have hq := r17LogWeightA_lower
      norm_num [r17Tilt, r17Multiplier, r17LetterWeight,
        r17Exponent, bitClock, alpha] at hm hq ⊢
      linarith only [hm, hq]
  | B =>
      have hm := logTwo_three_lt_485_306
      have hq := r17LogWeightB_lower
      rw [r17Multiplier_log]
      norm_num [r17Tilt, r17LetterWeight, r17Exponent,
        ternaryClock, bitClock]
      linarith only [hm, hq]

theorem r17_step_real
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    (step a x : ℝ) =
      r17Multiplier a * ((x : ℝ) + (7 : ℝ) / 81) := by
  have hstep := step_equation a x hg
  have hr :
      (2 : ℝ) ^ bitClock a * (step a x : ℝ) =
        (3 : ℝ) ^ ternaryClock a * (x : ℝ) + (offset a : ℝ) := by
    exact_mod_cast hstep
  cases a <;>
    norm_num [bitClock, ternaryClock, offset, r17Multiplier] at hr ⊢ <;>
    linarith only [hr]

theorem r17_step_log_bound
    {a : Letter} {x : ℕ} {Y : ℝ}
    (hg : Guard a x) (hY : 0 < Y) (hxy : Y < (x : ℝ)) :
    logTwo (step a x : ℝ) - logTwo (x : ℝ) ≤
      logTwo (r17Multiplier a) + r17LogError Y := by
  have hx : 0 < (x : ℝ) := lt_trans hY hxy
  have hz : 0 < (x : ℝ) + (7 : ℝ) / 81 := by linarith
  have hlog :
      Real.log ((x : ℝ) + (7 : ℝ) / 81) - Real.log (x : ℝ) ≤
        (7 : ℝ) / 81 / (x : ℝ) := by
    have hh := Real.log_le_sub_one_of_pos (div_pos hz hx)
    rw [Real.log_div (ne_of_gt hz) (ne_of_gt hx)] at hh
    have he :
        ((x : ℝ) + (7 : ℝ) / 81) / (x : ℝ) - 1 =
          (7 : ℝ) / 81 / (x : ℝ) := by
      rw [add_div, div_self (ne_of_gt hx)]
      ring
    rw [he] at hh
    exact hh
  have hrecip :
      (7 : ℝ) / 81 / (x : ℝ) ≤ (7 : ℝ) / 81 / Y := by
    apply (div_le_div_iff₀ hx hY).2
    linarith
  have hcorr :
      logTwo ((x : ℝ) + (7 : ℝ) / 81) - logTwo (x : ℝ) ≤
        r17LogError Y := by
    unfold logTwo r17LogError
    rw [← sub_div]
    exact div_le_div_of_nonneg_right
      (le_trans hlog hrecip) log_two_pos.le
  rw [r17_step_real hg, logTwo_mul (r17Multiplier_pos a) hz]
  linarith only [hcorr]

theorem r17_analytic_weight_le (a : Letter) :
    (2 : ℝ) ^ (-r17Exponent * (bitClock a : ℝ)) *
        (r17Multiplier a) ^ (r17Tilt : ℝ) ≤
      r17LetterWeight a := by
  by_contra h
  have hlt := logTwo_lt (r17LetterWeight_pos a) (lt_of_not_ge h)
  rw [logTwo_mul
      (Real.rpow_pos_of_pos (by norm_num : 0 < (2 : ℝ)) _)
      (Real.rpow_pos_of_pos (r17Multiplier_pos a) _),
    logTwo_two_rpow, logTwo_rpow (r17Multiplier_pos a)] at hlt
  have hb := r17_branch_log_weight a
  linarith only [hlt, hb]

def StaysAbove (Y : ℝ) (w : List Letter) (x : ℕ) : Prop :=
  ∀ u : List Letter, List.IsPrefix u w → Y < (walk u x : ℝ)

theorem staysAbove_initial
    {Y : ℝ} {w : List Letter} {x : ℕ}
    (hstay : StaysAbove Y w x) : Y < (x : ℝ) := by
  simpa only [walk] using hstay [] List.nil_prefix

theorem staysAbove_endpoint
    {Y : ℝ} {w : List Letter} {x : ℕ}
    (hstay : StaysAbove Y w x) : Y < (walk w x : ℝ) :=
  hstay w List.prefix_rfl

theorem staysAbove_tail
    {Y : ℝ} {a : Letter} {w : List Letter} {x : ℕ}
    (hstay : StaysAbove Y (a :: w) x) :
    StaysAbove Y w (step a x) := by
  intro u hu
  exact hstay (a :: u) (List.cons_prefix_cons.mpr ⟨rfl, hu⟩)

theorem r17_wordWeight_cons (a : Letter) (w : List Letter) :
    cutoffWordWeight cutoffWeightA cutoffWeightB (a :: w) =
      r17LetterWeight a * cutoffWordWeight cutoffWeightA cutoffWeightB w := by
  cases a <;> rfl

theorem r17_weighted_log_growth
    {Y : ℝ} {w : List Letter} {x : ℕ}
    (hY : 0 < Y) (hw : Successful w x) (hstay : StaysAbove Y w x) :
    r17Tilt * (logTwo (walk w x : ℝ) - logTwo (x : ℝ)) ≤
      logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) +
        r17Exponent * (wordClock w : ℝ) +
        r17Tilt * (w.length : ℝ) * r17LogError Y := by
  induction w generalizing x with
  | nil =>
      simp [walk, cutoffWordWeight, wordClock, logTwo]
  | cons a w ih =>
      have htail := ih (x := step a x)
        (successful_tail hw) (staysAbove_tail hstay)
      have hstep := r17_step_log_bound hw.2.1 hY
        (staysAbove_initial hstay)
      have hstepMul := mul_le_mul_of_nonneg_left hstep r17Tilt_nonneg
      have hbranch := r17_branch_log_weight a
      have hweightPos :
          0 < cutoffWordWeight cutoffWeightA cutoffWeightB w :=
        cutoffWordWeight_pos
          (by norm_num [cutoffWeightA]) (by norm_num [cutoffWeightB]) w
      have hlogWeight :
          logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB (a :: w)) =
            logTwo (r17LetterWeight a) +
              logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) := by
        rw [r17_wordWeight_cons,
          logTwo_mul (r17LetterWeight_pos a) hweightPos]
      simp only [walk, wordClock, List.length_cons, Nat.cast_add,
        Nat.cast_one, hlogWeight]
      nlinarith only [htail, hstepMul, hbranch]

def r17NoDropExponent (N Y : ℝ) (h : ℕ) : ℝ :=
  r17Exponent * ((h : ℝ) + 15) + r17Tilt +
    r17Tilt * (logTwo N - logTwo Y)

theorem r17_noDrop_log_weight_lower
    {N Y : ℝ} {h x : ℕ} {w : List Letter}
    (hY : 0 < Y) (hxN : (x : ℝ) ≤ N)
    (hcut : w ∈ clockCutoffWords h)
    (hw : Successful w x) (hstay : StaysAbove Y w x)
    (hbudget : ((h : ℝ) + 15) * r17LogError Y ≤ 11) :
    -r17NoDropExponent N Y h ≤
      logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) := by
  have hxPos : 0 < (x : ℝ) := lt_trans hY (staysAbove_initial hstay)
  have hlow := logTwo_mono hY (staysAbove_endpoint hstay).le
  have hhigh := logTwo_mono hxPos hxN
  have hgrowth := r17_weighted_log_growth hY hw hstay
  have hclockNat := (mem_clockCutoffWords_clock_bounds hcut).2
  have hclock : (wordClock w : ℝ) ≤ (h : ℝ) + 15 := by
    exact_mod_cast hclockNat
  have hlenNat : 11 * w.length ≤ h + 15 :=
    le_trans (wordClock_length_bounds w).1 hclockNat
  have hlen : 11 * (w.length : ℝ) ≤ (h : ℝ) + 15 := by
    exact_mod_cast hlenNat
  have hlenError := mul_le_mul_of_nonneg_right hlen
    (r17LogError_nonneg hY)
  have herror : (w.length : ℝ) * r17LogError Y ≤ 1 := by
    nlinarith only [hlenError, hbudget]
  have hclockTerm := mul_le_mul_of_nonneg_left hclock r17Exponent_nonneg
  have hgap :
      logTwo Y - logTwo N ≤
        logTwo (walk w x : ℝ) - logTwo (x : ℝ) := by
    linarith only [hlow, hhigh]
  have hgapTerm := mul_le_mul_of_nonneg_left hgap r17Tilt_nonneg
  have herrorTerm := mul_le_mul_of_nonneg_left herror r17Tilt_nonneg
  dsimp [r17NoDropExponent]
  nlinarith only [hgrowth, hclockTerm, hgapTerm, herrorTerm]

theorem r17_noDrop_weight_lower
    {N Y : ℝ} {h x : ℕ} {w : List Letter}
    (hY : 0 < Y) (hxN : (x : ℝ) ≤ N)
    (hcut : w ∈ clockCutoffWords h)
    (hw : Successful w x) (hstay : StaysAbove Y w x)
    (hbudget : ((h : ℝ) + 15) * r17LogError Y ≤ 11) :
    (2 : ℝ) ^ (-r17NoDropExponent N Y h) ≤
      cutoffWordWeight cutoffWeightA cutoffWeightB w := by
  apply two_rpow_le_of_le_logTwo
    (cutoffWordWeight_pos
      (by norm_num [cutoffWeightA]) (by norm_num [cutoffWeightB]) w)
  exact r17_noDrop_log_weight_lower hY hxN hcut hw hstay hbudget

def noDropCutoffStarts (N h : ℕ) (Y : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter
    (fun x => ∃ w ∈ clockCutoffWords h,
      Successful w x ∧ StaysAbove Y w x)

theorem mem_noDropCutoffStarts {N h x : ℕ} {Y : ℝ} :
    x ∈ noDropCutoffStarts N h Y ↔
      x ≤ N ∧ ∃ w ∈ clockCutoffWords h,
        Successful w x ∧ StaysAbove Y w x := by
  classical
  simp only [noDropCutoffStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem noDropCutoffStarts_card_le
    {N Y : ℝ} {h : ℕ}
    (hN : 0 < N) (hY : 0 < Y)
    (hmod : Nat.floor N < 10 * 2 ^ h)
    (hbudget : ((h : ℝ) + 15) * r17LogError Y ≤ 11) :
    ((noDropCutoffStarts (Nat.floor N) h Y).card : ℝ) ≤
      (2 : ℝ) ^ (r17NoDropExponent N Y h) := by
  have hδ : 0 < (2 : ℝ) ^ (-r17NoDropExponent N Y h) :=
    Real.rpow_pos_of_pos (by norm_num) _
  have hbound :
      ((noDropCutoffStarts (Nat.floor N) h Y).card : ℝ) ≤
        1 / ((2 : ℝ) ^ (-r17NoDropExponent N Y h)) := by
    apply successful_cutoff_weighted_card_le hmod hδ
    intro x hx
    rcases mem_noDropCutoffStarts.mp hx with
      ⟨hxN, w, hcut, hw, hstay⟩
    refine ⟨hxN, w, hcut, hw, ?_⟩
    have hxNReal : (x : ℝ) ≤ N := (Nat.le_floor_iff hN.le).mp hxN
    exact r17_noDrop_weight_lower hY hxNReal hcut hw hstay hbudget
  simpa only [one_div_two_rpow_neg] using hbound

theorem r17_noDrop_bound
    {N Y : ℝ} (hN : 2 ≤ N) (hY : 0 < Y)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) * r17LogError Y ≤ 11) :
    ((noDropCutoffStarts (Nat.floor N)
        (Nat.ceil (logTwo N)) Y).card : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ logTwo N by linarith)
  have hexp :
      r17NoDropExponent N Y (Nat.ceil (logTwo N)) ≤
        3 + r17Exponent * logTwo N +
          r17Tilt * logTwo (N / Y) := by
    rw [logTwo_div hNpos hY]
    unfold r17NoDropExponent r17Exponent r17Tilt
    linarith
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (by norm_num : 1 ≤ (2 : ℝ)) hexp
  have hfactor :
      (2 : ℝ) ^
          (3 + r17Exponent * logTwo N +
            r17Tilt * logTwo (N / Y)) =
        8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) := by
    rw [Real.rpow_add (by norm_num : 0 < (2 : ℝ))
        (3 + r17Exponent * logTwo N) (r17Tilt * logTwo (N / Y)),
      Real.rpow_add (by norm_num : 0 < (2 : ℝ))
        3 (r17Exponent * logTwo N),
      two_rpow_mul_logTwo hNpos r17Exponent,
      two_rpow_mul_logTwo (div_pos hNpos hY) r17Tilt]
    norm_num
  have hraw := noDropCutoffStarts_card_le
    (N := N) (Y := Y) (h := Nat.ceil (logTwo N))
    hNpos hY (floor_lt_cylinder_at_ceil_logTwo hNpos.le) hbudget
  exact hraw.trans (hpow.trans_eq hfactor)

theorem r17_noDrop_bound_scale
    {N : ℝ} (hN : 2 ≤ N)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) *
        r17LogError (N / (logTwo N) ^ (27 : ℕ)) ≤ 11) :
    ((noDropCutoffStarts (Nat.floor N) (Nat.ceil (logTwo N))
        (N / (logTwo N) ^ (27 : ℕ))).card : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
        (logTwo N) ^ (162 / 5 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hLpos : 0 < logTwo N := by linarith
  have hY : 0 < N / (logTwo N) ^ (27 : ℕ) :=
    div_pos hNpos (pow_pos hLpos _)
  have hraw := r17_noDrop_bound hN hY hbudget
  have hquot :
      N / (N / (logTwo N) ^ (27 : ℕ)) =
        (logTwo N) ^ (27 : ℕ) := by
    field_simp [ne_of_gt hNpos]
  have hscale :
      (N / (N / (logTwo N) ^ (27 : ℕ))) ^ (r17Tilt : ℝ) =
        (logTwo N) ^ (162 / 5 : ℝ) := by
    rw [hquot, ← Real.rpow_natCast_mul hLpos.le 27 r17Tilt]
    norm_num [r17Tilt]
  simpa only [hscale] using hraw

theorem r17LogError_budget_of_scale
    {h : ℕ} {Y : ℝ} (hscale : (h : ℝ) + 15 ≤ Y) :
    ((h : ℝ) + 15) * r17LogError Y ≤ 11 := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hscale
  have hratio :
      ((h : ℝ) + 15) * ((7 : ℝ) / 81) / Y ≤ (7 : ℝ) / 81 := by
    apply (div_le_iff₀ hY).2
    linarith only [hscale]
  have hcorr := div_le_div_of_nonneg_right hratio log_two_pos.le
  have hconstant : ((7 : ℝ) / 81) / Real.log 2 ≤ 11 := by
    apply (div_le_iff₀ log_two_pos).2
    linarith only [log_two_gt_two_thirds]
  calc
    ((h : ℝ) + 15) * r17LogError Y =
        (((h : ℝ) + 15) * ((7 : ℝ) / 81) / Y) / Real.log 2 := by
          unfold r17LogError
          ring
    _ ≤ ((7 : ℝ) / 81) / Real.log 2 := hcorr
    _ ≤ 11 := hconstant

theorem successful_bounded_length_preimage_card_le
    {m : ℕ} {s T : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w : List Letter,
      Successful w x ∧ w.length ≤ m ∧ walk w x ∈ T) :
    s.card ≤ (m + 1) * T.card := by
  classical
  have hex :
      ∀ x : ℕ, ∃ w : List Letter,
        x ∈ s → Successful w x ∧ w.length ≤ m ∧ walk w x ∈ T := by
    intro x
    by_cases hx : x ∈ s
    · rcases hs x hx with ⟨w, hw, hlen, hend⟩
      exact ⟨w, fun _ => ⟨hw, hlen, hend⟩⟩
    · exact ⟨[], fun h => False.elim (hx h)⟩
  choose f hf using hex
  let tag : ℕ → ℕ × ℕ := fun x => ((f x).length, walk (f x) x)
  have hcard :
      s.card ≤ ((Finset.range (m + 1)).product T).card := by
    apply Finset.card_le_card_of_injOn tag
    · intro x hx
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hf x hx).2.1),
          (hf x hx).2.2⟩
    · intro x hx y hy hxy
      have hlen : (f x).length = (f y).length :=
        congrArg Prod.fst hxy
      have hend : walk (f x) x = walk (f y) y :=
        congrArg Prod.snd hxy
      exact (successful_reverse_unique
        (hf x hx).1 (hf y hy).1 hlen hend).2
  calc
    s.card ≤ ((Finset.range (m + 1)).product T).card := hcard
    _ = (m + 1) * T.card := by
      calc
        ((Finset.range (m + 1)).product T).card =
            (Finset.range (m + 1)).card * T.card :=
          Finset.card_product _ _
        _ = (m + 1) * T.card := by rw [Finset.card_range]

theorem clockCutoff_prefix_length_le
    {h : ℕ} {w u : List Letter}
    (hw : w ∈ clockCutoffWords h) (hp : List.IsPrefix u w) :
    u.length ≤ (h + 15) / 11 := by
  have hprefix := hp.length_le
  have hclock := (mem_clockCutoffWords_clock_bounds hw).2
  have hlength := (wordClock_length_bounds w).1
  omega

theorem successful_cutoff_drop_card_le
    {h : ℕ} {s T : Finset ℕ}
    (hs : ∀ x ∈ s, ∃ w ∈ clockCutoffWords h,
      Successful w x ∧
        ∃ u : List Letter, List.IsPrefix u w ∧ walk u x ∈ T) :
    s.card ≤ ((h + 15) / 11 + 1) * T.card := by
  apply successful_bounded_length_preimage_card_le
  intro x hx
  rcases hs x hx with ⟨w, hw, hsuccess, u, hup, htarget⟩
  exact ⟨u, successful_prefix_of_isPrefix hup hsuccess,
    clockCutoff_prefix_length_le hw hup, htarget⟩

def cutoffDropStarts (N h : ℕ) (T : Finset ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun x =>
    ∃ w ∈ clockCutoffWords h, Successful w x ∧
      ∃ u : List Letter, List.IsPrefix u w ∧ walk u x ∈ T)

theorem mem_cutoffDropStarts {N h x : ℕ} {T : Finset ℕ} :
    x ∈ cutoffDropStarts N h T ↔
      x ≤ N ∧ ∃ w ∈ clockCutoffWords h, Successful w x ∧
        ∃ u : List Letter, List.IsPrefix u w ∧ walk u x ∈ T := by
  classical
  simp only [cutoffDropStarts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem cutoffDropStarts_card_le (N h : ℕ) (T : Finset ℕ) :
    (cutoffDropStarts N h T).card ≤
      ((h + 15) / 11 + 1) * T.card := by
  apply successful_cutoff_drop_card_le
  intro x hx
  exact (mem_cutoffDropStarts.mp hx).2

theorem cutoff_drop_multiplicity_le
    {N : ℝ} (hN : 2 ≤ N) :
    (((Nat.ceil (logTwo N) + 15) / 11 + 1 : ℕ) : ℝ) ≤
      3 * logTwo N := by
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      (logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ logTwo N by linarith)
  have hq :
      11 * ((Nat.ceil (logTwo N) + 15) / 11) ≤
        Nat.ceil (logTwo N) + 15 := by
    omega
  have hqr :
      11 * (((Nat.ceil (logTwo N) + 15) / 11 : ℕ) : ℝ) ≤
        (Nat.ceil (logTwo N) : ℝ) + 15 := by
    exact_mod_cast hq
  norm_num only [Nat.cast_add, Nat.cast_one]
  linarith only [hL, hceil, hqr]

theorem cutoffDropStarts_card_le_log
    {N : ℝ} (hN : 2 ≤ N) (T : Finset ℕ) :
    ((cutoffDropStarts (Nat.floor N) (Nat.ceil (logTwo N)) T).card : ℝ) ≤
      3 * logTwo N * (T.card : ℝ) := by
  have hnat := cutoffDropStarts_card_le
    (Nat.floor N) (Nat.ceil (logTwo N)) T
  have hreal :
      ((cutoffDropStarts (Nat.floor N) (Nat.ceil (logTwo N)) T).card : ℝ) ≤
        (((Nat.ceil (logTwo N) + 15) / 11 + 1 : ℕ) : ℝ) *
          (T.card : ℝ) := by
    exact_mod_cast hnat
  exact hreal.trans
    (mul_le_mul_of_nonneg_right (cutoff_drop_multiplicity_le hN)
      (by positivity))

theorem escapingStarts_subset_cutoff_split
    {N Y : ℝ} (h : ℕ) (hY : 0 ≤ Y) :
    escapingStarts N ⊆
      noDropCutoffStarts (Nat.floor N) h Y ∪
        cutoffDropStarts (Nat.floor N) h (escapingStarts Y) := by
  classical
  intro x hx
  rcases mem_escapingStarts.mp hx with ⟨hxN, hescape⟩
  rcases existsUnique_clockCutoff_of_tau_eq_top
      (h := h) hescape.1 with ⟨w, ⟨hw, hsuccess⟩, _⟩
  by_cases hstay : StaysAbove Y w x
  · apply Finset.mem_union.mpr
    left
    exact mem_noDropCutoffStarts.mpr
      ⟨hxN, w, hw, hsuccess, hstay⟩
  · unfold StaysAbove at hstay
    obtain ⟨u, hup, hsmall⟩ :
        ∃ u : List Letter, List.IsPrefix u w ∧ (walk u x : ℝ) ≤ Y := by
      by_contra hcon
      exact hstay fun u hu => not_le.mp fun hle => hcon ⟨u, hu, hle⟩
    have htarget : walk u x ∈ escapingStarts Y := by
      apply (mem_escapingStarts_real hY).mpr
      exact ⟨hsmall, escapesStrict_of_successful_prefix
        (successful_prefix_of_isPrefix hup hsuccess) hescape⟩
    apply Finset.mem_union.mpr
    right
    exact mem_cutoffDropStarts.mpr
      ⟨hxN, w, hw, hsuccess, u, hup, htarget⟩

theorem escapingCount_le_cutoff_split
    {N Y : ℝ} (h : ℕ) (hY : 0 ≤ Y) :
    escapingCount N ≤
      (noDropCutoffStarts (Nat.floor N) h Y).card +
        (cutoffDropStarts (Nat.floor N) h (escapingStarts Y)).card := by
  unfold escapingCount
  exact (Finset.card_le_card
    (escapingStarts_subset_cutoff_split (N := N) h hY)).trans
      (Finset.card_union_le _ _)

theorem escapingCount_le_noDrop_add_log_drop
    {N Y : ℝ} (hN : 2 ≤ N) (hY : 0 ≤ Y) :
    (escapingCount N : ℝ) ≤
      ((noDropCutoffStarts (Nat.floor N)
        (Nat.ceil (logTwo N)) Y).card : ℝ) +
        3 * logTwo N * (escapingCount Y : ℝ) := by
  have hnat := escapingCount_le_cutoff_split
    (N := N) (Y := Y) (Nat.ceil (logTwo N)) hY
  have hreal :
      (escapingCount N : ℝ) ≤
        ((noDropCutoffStarts (Nat.floor N)
          (Nat.ceil (logTwo N)) Y).card : ℝ) +
        ((cutoffDropStarts (Nat.floor N)
          (Nat.ceil (logTwo N)) (escapingStarts Y)).card : ℝ) := by
    exact_mod_cast hnat
  have hdrop :
      ((cutoffDropStarts (Nat.floor N)
        (Nat.ceil (logTwo N)) (escapingStarts Y)).card : ℝ) ≤
        3 * logTwo N * (escapingCount Y : ℝ) := by
    simpa only [escapingCount] using
      cutoffDropStarts_card_le_log hN (escapingStarts Y)
  linarith only [hreal, hdrop]

theorem r17_escape_recursion
    {N Y : ℝ} (hN : 2 ≤ N) (hY : 0 < Y)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) * r17LogError Y ≤ 11) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) +
        3 * logTwo N * (escapingCount Y : ℝ) := by
  have hsplit := escapingCount_le_noDrop_add_log_drop hN hY.le
  have hno := r17_noDrop_bound hN hY hbudget
  linarith only [hsplit, hno]

theorem r17_escape_recursion_scale
    {N : ℝ} (hN : 2 ≤ N)
    (hbudget :
      ((Nat.ceil (logTwo N) : ℝ) + 15) *
        r17LogError (N / (logTwo N) ^ (27 : ℕ)) ≤ 11) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) +
        3 * logTwo N *
          (escapingCount (N / (logTwo N) ^ (27 : ℕ)) : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hLpos : 0 < logTwo N := by linarith
  have hY : 0 < N / (logTwo N) ^ (27 : ℕ) :=
    div_pos hNpos (pow_pos hLpos _)
  have hsplit := escapingCount_le_noDrop_add_log_drop hN hY.le
  have hno := r17_noDrop_bound_scale hN hbudget
  linarith only [hsplit, hno]

theorem r17_escape_recursion_of_large_scale
    {N Y : ℝ} (hN : 2 ≤ N)
    (hscale : (Nat.ceil (logTwo N) : ℝ) + 15 ≤ Y) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) * (N / Y) ^ (r17Tilt : ℝ) +
        3 * logTwo N * (escapingCount Y : ℝ) := by
  have hY : 0 < Y := lt_of_lt_of_le (by positivity) hscale
  exact r17_escape_recursion hN hY (r17LogError_budget_of_scale hscale)

theorem r17_logTwo_le_div_thirty_two
    {L : ℝ} (hL : 256 ≤ L) :
    logTwo L ≤ L / 32 := by
  have hLpos : 0 < L := by linarith
  have hlog256 : Real.log (256 : ℝ) = 8 * Real.log 2 := by
    rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num,
      Real.log_pow]
    norm_num
  have ht := Real.log_le_sub_one_of_pos
    (div_pos hLpos (by norm_num : 0 < (256 : ℝ)))
  rw [Real.log_div (ne_of_gt hLpos)
    (by norm_num : (256 : ℝ) ≠ 0), hlog256] at ht
  have hmul : 0 ≤ (L - 256) * (8 * Real.log 2 - 1) :=
    mul_nonneg (by linarith)
      (by linarith [log_two_gt_two_thirds])
  unfold logTwo
  apply (div_le_iff₀ log_two_pos).2
  nlinarith only [ht, hmul]

theorem r17_logTwo_ge_256
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    256 ≤ logTwo N := by
  have hh := logTwo_mono
    (pow_pos (by norm_num : 0 < (2 : ℝ)) 256) hN
  rw [logTwo_pow, logTwo_two] at hh
  norm_num at hh
  exact hh

theorem r17_scale_ge_ceil_logTwo_add_fifteen
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    (Nat.ceil (logTwo N) : ℝ) + 15 ≤
      N / (logTwo N) ^ (27 : ℕ) := by
  let L := logTwo N
  have hNpos : 0 < N :=
    lt_of_lt_of_le (pow_pos (by norm_num : 0 < (2 : ℝ)) 256) hN
  have hL : 256 ≤ L := r17_logTwo_ge_256 hN
  have hLpos : 0 < L := by linarith
  have hlogL := r17_logTwo_le_div_thirty_two hL
  have hpowlog : logTwo (2 * L ^ (28 : ℕ)) ≤ logTwo N := by
    rw [logTwo_mul (by norm_num : 0 < (2 : ℝ)) (pow_pos hLpos 28),
      logTwo_two, logTwo_pow]
    norm_num only [Nat.cast_ofNat]
    change 1 + 28 * logTwo L ≤ L
    linarith
  have hpow : 2 * L ^ (28 : ℕ) ≤ N := by
    by_contra hnot
    exact (not_lt_of_ge hpowlog)
      (logTwo_lt hNpos (lt_of_not_ge hnot))
  have hY : 2 * L ≤ N / L ^ (27 : ℕ) := by
    apply (le_div_iff₀ (pow_pos hLpos 27)).2
    calc
      (2 * L) * L ^ (27 : ℕ) = 2 * L ^ (28 : ℕ) := by ring
      _ ≤ N := hpow
  have hceil := Nat.ceil_lt_add_one hLpos.le
  change (Nat.ceil L : ℝ) + 15 ≤ N / L ^ (27 : ℕ)
  linarith only [hceil, hY, hL]

theorem r17_scale_budget
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    ((Nat.ceil (logTwo N) : ℝ) + 15) *
      r17LogError (N / (logTwo N) ^ (27 : ℕ)) ≤ 11 := by
  exact r17LogError_budget_of_scale
    (r17_scale_ge_ceil_logTwo_add_fifteen hN)

theorem r17_noDrop_bound_large
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    ((noDropCutoffStarts (Nat.floor N) (Nat.ceil (logTwo N))
        (N / (logTwo N) ^ (27 : ℕ))).card : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
        (logTwo N) ^ (162 / 5 : ℝ) := by
  have hNtwo : 2 ≤ N :=
    le_trans (by norm_num : (2 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ)) hN
  exact r17_noDrop_bound_scale hNtwo (r17_scale_budget hN)

theorem r17_escape_recursion_large
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    (escapingCount N : ℝ) ≤
      8 * N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) +
        3 * logTwo N *
          (escapingCount (N / (logTwo N) ^ (27 : ℕ)) : ℝ) := by
  have htwo : (2 : ℝ) ≤ (2 : ℝ) ^ (256 : ℕ) := by norm_num
  exact r17_escape_recursion_scale (htwo.trans hN)
    (r17_scale_budget hN)

theorem r17_base_bound
    {N : ℝ} (hN : 2 ≤ N) (hupper : N ≤ (2 : ℝ) ^ (256 : ℕ)) :
    N ≤ (2 : ℝ) ^ (237 : ℕ) * N ^ (r17Exponent : ℝ) *
      (logTwo N) ^ (162 / 5 : ℝ) := by
  have hNpos : 0 < N := by linarith
  have hLlow : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN
  have hLhigh : logTwo N ≤ 256 := by
    have hh := logTwo_mono hNpos hupper
    rw [logTwo_pow, logTwo_two] at hh
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    exact hh
  have hfactorPos :
      0 < (2 : ℝ) ^ (237 : ℕ) * N ^ (r17Exponent : ℝ) :=
    mul_pos (by positivity) (Real.rpow_pos_of_pos hNpos _)
  have hmain :
      N ≤ (2 : ℝ) ^ (237 : ℕ) * N ^ (r17Exponent : ℝ) := by
    by_contra h
    have hh := logTwo_lt hfactorPos (lt_of_not_ge h)
    rw [logTwo_mul (by positivity)
        (Real.rpow_pos_of_pos hNpos r17Exponent),
      logTwo_pow, logTwo_two, logTwo_rpow hNpos] at hh
    norm_num only [Nat.cast_ofNat, mul_one] at hh
    dsimp [r17Exponent] at hh
    linarith only [hh, hLhigh]
  have hlogPow : 1 ≤ (logTwo N) ^ (162 / 5 : ℝ) :=
    Real.one_le_rpow hLlow (by norm_num)
  have hfinish := mul_le_mul_of_nonneg_left hlogPow hfactorPos.le
  exact hmain.trans (by simpa only [mul_one] using hfinish)

def r17Scale (N : ℝ) : ℝ :=
  N / (logTwo N) ^ 27

def r17Profile (N : ℝ) : ℝ :=
  N ^ (r17Exponent : ℝ) *
    (logTwo N) ^ (162 / 5 : ℝ)

theorem r17Profile_nonneg
    {N : ℝ} (hN : 2 ≤ N) :
    0 ≤ r17Profile N := by
  have hL : 1 ≤ logTwo N := by
    simpa only [logTwo_two] using
      (logTwo_mono (by norm_num : 0 < (2 : ℝ)) hN)
  unfold r17Profile
  exact mul_nonneg
    (Real.rpow_nonneg (by linarith : 0 ≤ N) _)
    (Real.rpow_nonneg (by linarith : 0 ≤ logTwo N) _)

theorem r17Scale_bounds
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    2 ≤ r17Scale N ∧ r17Scale N ≤ N / 2 := by
  have hL := r17_logTwo_ge_256 hN
  have hY : 2 ≤ r17Scale N := by
    have hs := r17_scale_ge_ceil_logTwo_add_fifteen hN
    have hc := Nat.le_ceil (logTwo N)
    change 2 ≤ N / (logTwo N) ^ 27
    linarith
  have hden : (2 : ℝ) ≤ (logTwo N) ^ (27 : ℕ) := by
    calc
      (2 : ℝ) ≤ logTwo N := by linarith
      _ = (logTwo N) ^ (1 : ℝ) :=
        (Real.rpow_one _).symm
      _ ≤ (logTwo N) ^ ((27 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le
          (by linarith : 1 ≤ logTwo N) (by norm_num)
      _ = (logTwo N) ^ (27 : ℕ) :=
        Real.rpow_natCast _ _
  have hdenpos : 0 < (logTwo N) ^ (27 : ℕ) :=
    pow_pos (by linarith : 0 < logTwo N) 27
  have hprod : r17Scale N * (logTwo N) ^ (27 : ℕ) = N := by
    unfold r17Scale
    exact div_mul_cancel₀ _ (ne_of_gt hdenpos)
  have hmul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ r17Scale N by linarith)
  rw [hprod] at hmul
  exact ⟨hY, by linarith only [hmul]⟩

theorem r17Scale_floor_lt
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    Nat.floor (r17Scale N) < Nat.floor N := by
  rcases r17Scale_bounds hN with ⟨hY, hhalf⟩
  have hf := Nat.lt_floor_add_one N
  apply (Nat.floor_lt
    (show 0 ≤ r17Scale N by linarith)).2
  linarith only [hY, hhalf, hf]

theorem r17Profile_scale_contract
    {N : ℝ} (hN : (2 : ℝ) ^ (256 : ℕ) ≤ N) :
    3 * logTwo N * r17Profile (r17Scale N) ≤
      r17Profile N / 2 := by
  have hL := r17_logTwo_ge_256 hN
  have hL0 : 0 ≤ logTwo N := by linarith
  have hL1 : 1 ≤ logTwo N := by linarith
  rcases r17Scale_bounds hN with ⟨hY2, hYhalf⟩
  have hY0 : 0 ≤ r17Scale N := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hYN : r17Scale N ≤ N := by linarith
  have hlogY : 1 ≤ logTwo (r17Scale N) := by
    simpa only [logTwo_two] using
      (logTwo_mono (by norm_num : 0 < (2 : ℝ)) hY2)
  have hlogYN : logTwo (r17Scale N) ≤ logTwo N :=
    logTwo_mono (by linarith : 0 < r17Scale N) hYN
  have hdenpos : 0 < (logTwo N) ^ (27 : ℕ) :=
    pow_pos (by linarith : 0 < logTwo N) 27
  have hprod : r17Scale N * (logTwo N) ^ (27 : ℕ) = N := by
    unfold r17Scale
    exact div_mul_cancel₀ _ (ne_of_gt hdenpos)
  have hpow :
      (logTwo N) ^ (2 : ℕ) ≤
        ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) := by
    calc
      (logTwo N) ^ (2 : ℕ) =
          (logTwo N) ^ ((2 : ℕ) : ℝ) :=
        (Real.rpow_natCast _ _).symm
      _ ≤ (logTwo N) ^ ((27 : ℝ) * r17Exponent) :=
        Real.rpow_le_rpow_of_exponent_le hL1
          (by norm_num [r17Exponent])
      _ = ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) :=
        Real.rpow_natCast_mul hL0 27 r17Exponent
  have hidentity :
      (r17Scale N) ^ (r17Exponent : ℝ) *
        ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) =
          N ^ (r17Exponent : ℝ) := by
    calc
      _ = (r17Scale N * (logTwo N) ^ (27 : ℕ)) ^
          (r17Exponent : ℝ) :=
        (Real.mul_rpow hY0 (pow_nonneg hL0 27)).symm
      _ = N ^ (r17Exponent : ℝ) := by rw [hprod]
  have hpower :
      (r17Scale N) ^ (r17Exponent : ℝ) *
        (logTwo N) ^ (2 : ℕ) ≤
          N ^ (r17Exponent : ℝ) := by
    calc
      _ ≤ (r17Scale N) ^ (r17Exponent : ℝ) *
          ((logTwo N) ^ (27 : ℕ)) ^ (r17Exponent : ℝ) :=
        mul_le_mul_of_nonneg_left hpow
          (Real.rpow_nonneg hY0 _)
      _ = N ^ (r17Exponent : ℝ) := hidentity
  have hlogfactor :
      (logTwo (r17Scale N)) ^ (162 / 5 : ℝ) ≤
        (logTwo N) ^ (162 / 5 : ℝ) :=
    Real.rpow_le_rpow (by linarith : 0 ≤ logTwo (r17Scale N))
      hlogYN (by norm_num)
  have hprofile :
      r17Profile (r17Scale N) * (logTwo N) ^ (2 : ℕ) ≤
        r17Profile N := by
    unfold r17Profile
    calc
      _ = ((r17Scale N) ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (2 : ℕ)) *
            (logTwo (r17Scale N)) ^ (162 / 5 : ℝ) := by
        ring
      _ ≤ N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) :=
        mul_le_mul hpower hlogfactor
          (Real.rpow_nonneg
            (by linarith : 0 ≤ logTwo (r17Scale N)) _)
          (Real.rpow_nonneg hN0 _)
  have hcoef :
      6 * logTwo N ≤ (logTwo N) ^ (2 : ℕ) := by
    simpa only [pow_two] using
      (mul_le_mul_of_nonneg_right
        (show (6 : ℝ) ≤ logTwo N by linarith) hL0)
  have hweighted := mul_le_mul_of_nonneg_right hcoef
    (r17Profile_nonneg hY2)
  nlinarith only [hweighted, hprofile]

theorem escapingCount_explicit_bound
    {N : ℝ} (hN : 2 ≤ N) :
    (escapingCount N : ℝ) ≤
      (2 : ℝ) ^ (237 : ℕ) *
        N ^ (r17Exponent : ℝ) *
          (logTwo N) ^ (162 / 5 : ℝ) := by
  have hmain :
      ∀ n : ℕ, ∀ X : ℝ, Nat.floor X = n → 2 ≤ X →
        (escapingCount X : ℝ) ≤
          (2 : ℝ) ^ (237 : ℕ) * r17Profile X := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro X hx hX
        by_cases hsmall : X ≤ (2 : ℝ) ^ (256 : ℕ)
        · have hc := escapingCount_le_real
            (show 0 ≤ X by linarith)
          have hb := r17_base_bound hX hsmall
          simpa only [r17Profile, mul_assoc] using hc.trans hb
        · have hlarge : (2 : ℝ) ^ (256 : ℕ) ≤ X :=
            le_of_lt (lt_of_not_ge hsmall)
          have hY := (r17Scale_bounds hlarge).1
          have hfloor : Nat.floor (r17Scale X) < n := by
            rw [← hx]
            exact r17Scale_floor_lt hlarge
          have hIH := ih (Nat.floor (r17Scale X)) hfloor
            (r17Scale X) rfl hY
          have hrec :
              (escapingCount X : ℝ) ≤
                8 * r17Profile X +
                  3 * logTwo X * (escapingCount (r17Scale X) : ℝ) := by
            simpa only [r17Profile, r17Scale, mul_assoc] using
              r17_escape_recursion_large hlarge
          have hL := r17_logTwo_ge_256 hlarge
          have hIHmul := mul_le_mul_of_nonneg_left hIH
            (show 0 ≤ 3 * logTwo X by linarith)
          have hC0 : 0 ≤ (2 : ℝ) ^ (237 : ℕ) := by
            positivity
          have hcontract := mul_le_mul_of_nonneg_left
            (r17Profile_scale_contract hlarge) hC0
          have hC : (16 : ℝ) ≤ (2 : ℝ) ^ (237 : ℕ) := by
            norm_num
          have hallow := mul_le_mul_of_nonneg_right hC
            (r17Profile_nonneg hX)
          nlinarith only [hrec, hIHmul, hcontract, hallow]
  simpa only [r17Profile, mul_assoc] using
    hmain (Nat.floor N) N rfl hN



theorem oneOrbit_take_add_of_prefix :
    ∀ (w : List Letter) (i : ℕ) (u : List Letter),
      i ≤ w.length → List.IsPrefix u (w.drop i) →
        w.take (i + u.length) = w.take i ++ u := by
  intro w i
  induction i generalizing w with
  | zero =>
      intro u _ hp
      rcases hp with ⟨t, rfl⟩
      simp
  | succ i ih =>
      intro u hi hp
      cases w with
      | nil =>
          simp at hi
      | cons a w =>
          have hi' : i ≤ w.length := by
            simpa using hi
          have hp' : List.IsPrefix u (w.drop i) := by
            simpa using hp
          have hrec := ih (w := w) (u := u) hi' hp'
          simp [Nat.succ_add, hrec]

theorem oneOrbit_cutClock_strict
    {w : List Letter} {i j : ℕ}
    (hij : i < j) (hj : j ≤ w.length) :
    wordClock (w.take i) < wordClock (w.take j) := by
  let u := (w.drop i).take (j - i)
  have hrem : j - i ≤ (w.drop i).length := by
    simp only [List.length_drop]
    omega
  have hprefix : List.IsPrefix u (w.drop i) := by
    exact List.take_prefix (j - i) (w.drop i)
  have hlen : u.length = j - i := by
    unfold u
    exact List.length_take_of_le hrem
  have hune : u ≠ [] := by
    intro hu
    have : u.length = 0 := by simp [hu]
    omega
  have htake := oneOrbit_take_add_of_prefix w i u (by omega) hprefix
  have hsum : i + u.length = j := by
    omega
  have htake' : w.take j = w.take i ++ u := by
    rw [← hsum]
    exact htake
  rw [htake', wordClock_append]
  have hpos := wordClock_pos hune
  omega

theorem oneOrbit_cutClock_injective
    {w : List Letter} {i j : ℕ}
    (hi : i ≤ w.length) (hj : j ≤ w.length)
    (heq : wordClock (w.take i) = wordClock (w.take j)) :
    i = j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim ((ne_of_lt (oneOrbit_cutClock_strict hij hj)) heq)
  · exact hij
  · exact False.elim ((ne_of_gt (oneOrbit_cutClock_strict hij hi)) heq)

theorem oneOrbit_cutClock_add_remaining (w : List Letter) (i : ℕ) :
    wordClock (w.take i) + wordClock (w.drop i) = wordClock w := by
  calc
    wordClock (w.take i) + wordClock (w.drop i) =
        wordClock (w.take i ++ w.drop i) := by
          rw [wordClock_append]
    _ = wordClock w := by rw [List.take_append_drop]

theorem oneOrbit_remainingClock_strict
    {w : List Letter} {i j : ℕ}
    (hij : i < j) (hj : j ≤ w.length) :
    wordClock (w.drop j) < wordClock (w.drop i) := by
  have hcut := oneOrbit_cutClock_strict hij hj
  have hi := oneOrbit_cutClock_add_remaining w i
  have hj' := oneOrbit_cutClock_add_remaining w j
  omega

def oneOrbitCutoffWord (h : ℕ) (w : List Letter) (i : ℕ) : List Letter :=
  if hi : i ≤ w.length ∧ h ≤ wordClock (w.drop i) then
    Classical.choose (existsUnique_clockCutoff_prefix hi.2)
  else
    []

theorem oneOrbitCutoffWord_spec
    {h : ℕ} {w : List Letter} {i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    oneOrbitCutoffWord h w i ∈ clockCutoffWords h ∧
      List.IsPrefix (oneOrbitCutoffWord h w i) (w.drop i) := by
  unfold oneOrbitCutoffWord
  rw [dif_pos ⟨hi, hfuture⟩]
  exact (Classical.choose_spec
    (existsUnique_clockCutoff_prefix hfuture)).1

def oneOrbitCutoffEnd (h : ℕ) (w : List Letter) (i : ℕ) : ℕ :=
  i + (oneOrbitCutoffWord h w i).length

theorem oneOrbitCutoffEnd_le
    {h : ℕ} {w : List Letter} {i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    oneOrbitCutoffEnd h w i ≤ w.length := by
  have hp := (oneOrbitCutoffWord_spec hi hfuture).2.length_le
  simp only [List.length_drop] at hp
  unfold oneOrbitCutoffEnd
  omega

theorem oneOrbitCutState_cutoffEnd
    {h : ℕ} {w : List Letter} {x i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    oneOrbitCutState w x (oneOrbitCutoffEnd h w i) =
      walk (oneOrbitCutoffWord h w i) (oneOrbitCutState w x i) := by
  have hp := (oneOrbitCutoffWord_spec hi hfuture).2
  unfold oneOrbitCutState oneOrbitCutoffEnd
  rw [oneOrbit_take_add_of_prefix w i
      (oneOrbitCutoffWord h w i) hi hp,
    walk_append]

theorem oneOrbit_cutClock_cutoffEnd
    {h : ℕ} {w : List Letter} {i : ℕ}
    (hi : i ≤ w.length) (hfuture : h ≤ wordClock (w.drop i)) :
    wordClock (w.take (oneOrbitCutoffEnd h w i)) =
      wordClock (w.take i) + wordClock (oneOrbitCutoffWord h w i) := by
  have hp := (oneOrbitCutoffWord_spec hi hfuture).2
  unfold oneOrbitCutoffEnd
  rw [oneOrbit_take_add_of_prefix w i
      (oneOrbitCutoffWord h w i) hi hp,
    wordClock_append]

theorem oneOrbit_suffix_successful
    {w : List Letter} {x i : ℕ}
    (hw : Successful w x) :
    Successful (w.drop i) (oneOrbitCutState w x i) := by
  have hall : Successful (w.take i ++ w.drop i) x := by
    simpa only [List.take_append_drop] using hw
  simpa only [oneOrbitCutState] using successful_suffix hall

theorem oneOrbit_cutoff_successful
    {h : ℕ} {w : List Letter} {x i : ℕ}
    (hw : Successful w x) (hi : i ≤ w.length)
    (hfuture : h ≤ wordClock (w.drop i)) :
    Successful (oneOrbitCutoffWord h w i) (oneOrbitCutState w x i) := by
  exact successful_prefix_of_isPrefix
    (oneOrbitCutoffWord_spec hi hfuture).2
    (oneOrbit_suffix_successful (w := w) (x := x) (i := i) hw)


theorem mem_oneOrbitLowCuts
    {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitLowCuts H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H := by
  classical
  simp [oneOrbitLowCuts]

def oneOrbitLowStates (H : ℝ) (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitLowCuts H w x).image (oneOrbitCutState w x)

theorem oneOrbitLowStates_card
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hdist : OneOrbitCutStatesDistinct w x) :
    (oneOrbitLowStates H w x).card = (oneOrbitLowCuts H w x).card := by
  classical
  unfold oneOrbitLowStates
  apply Finset.card_image_of_injOn
  intro i hi j hj heq
  exact hdist
    (mem_oneOrbitLowCuts.mp hi).1
    (mem_oneOrbitLowCuts.mp hj).1 heq

def oneOrbitInteriorCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitLowCuts H w x).filter
    (fun i => h ≤ wordClock (w.drop i))

def oneOrbitTerminalCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitLowCuts H w x).filter
    (fun i => wordClock (w.drop i) < h)

def oneOrbitHeightScale : ℝ := (2 : ℝ) ^ (80 : ℕ)

def oneOrbitGoodCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitInteriorCuts h H w x).filter (fun i =>
    H / oneOrbitHeightScale <
      (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ))

def oneOrbitBadCuts (h : ℕ) (H : ℝ)
    (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (oneOrbitInteriorCuts h H w x).filter (fun i =>
    (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ) ≤
      H / oneOrbitHeightScale)

theorem mem_oneOrbitInteriorCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitInteriorCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        h ≤ wordClock (w.drop i) := by
  classical
  simp only [oneOrbitInteriorCuts, Finset.mem_filter, mem_oneOrbitLowCuts]
  tauto

theorem mem_oneOrbitTerminalCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitTerminalCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        wordClock (w.drop i) < h := by
  classical
  simp only [oneOrbitTerminalCuts, Finset.mem_filter, mem_oneOrbitLowCuts]
  tauto

theorem mem_oneOrbitGoodCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitGoodCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        h ≤ wordClock (w.drop i) ∧
        H / oneOrbitHeightScale <
          (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ) := by
  classical
  simp only [oneOrbitGoodCuts, Finset.mem_filter, mem_oneOrbitInteriorCuts]
  tauto

theorem mem_oneOrbitBadCuts
    {h : ℕ} {H : ℝ} {w : List Letter} {x i : ℕ} :
    i ∈ oneOrbitBadCuts h H w x ↔
      i ≤ w.length ∧ (oneOrbitCutState w x i : ℝ) ≤ H ∧
        h ≤ wordClock (w.drop i) ∧
        (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ) ≤
          H / oneOrbitHeightScale := by
  classical
  simp only [oneOrbitBadCuts, Finset.mem_filter, mem_oneOrbitInteriorCuts]
  tauto

theorem oneOrbitTerminalCuts_card_le
    (h : ℕ) (H : ℝ) (w : List Letter) (x : ℕ) :
    (oneOrbitTerminalCuts h H w x).card ≤ h := by
  classical
  let f : ℕ → ℕ := fun i => wordClock (w.drop i)
  have hmaps : Set.MapsTo f
      (oneOrbitTerminalCuts h H w x) (Finset.range h) := by
    intro i hi
    change wordClock (w.drop i) ∈ Finset.range h
    exact Finset.mem_range.mpr (mem_oneOrbitTerminalCuts.mp hi).2.2
  have hinj : Set.InjOn f (oneOrbitTerminalCuts h H w x) := by
    intro i hi j hj heq
    change wordClock (w.drop i) = wordClock (w.drop j) at heq
    rcases lt_trichotomy i j with hij | hij | hij
    · have hs := oneOrbit_remainingClock_strict hij
        (mem_oneOrbitTerminalCuts.mp hj).1
      omega
    · exact hij
    · have hs := oneOrbit_remainingClock_strict hij
        (mem_oneOrbitTerminalCuts.mp hi).1
      omega
  have hcard := Finset.card_le_card_of_injOn f hmaps hinj
  simpa only [Finset.card_range] using hcard

theorem occupation_log_two_gt_seventeen_twentyfive :
    (17 : ℝ) / 25 < Real.log 2 := by
  have hp : ((50 : ℝ) / 49) ^ (34 : ℕ) < 2 := by
    norm_num
  have hh := Real.log_lt_log
    (by positivity : 0 < ((50 : ℝ) / 49) ^ (34 : ℕ)) hp
  rw [Real.log_pow] at hh
  norm_num only [Nat.cast_ofNat] at hh
  have hb := Real.one_sub_inv_le_log_of_pos
    (by norm_num : 0 < (50 : ℝ) / 49)
  norm_num at hb
  nlinarith only [hh, hb]

theorem occupation_three_pow_971_lt_two_pow_1539 :
    (3 : ℕ) ^ (971 : ℕ) < 2 ^ (1539 : ℕ) := by
  rw [show (971 : ℕ) = 256 + 256 + 256 + 203 by norm_num,
    show (1539 : ℕ) = 256 + 256 + 256 + 256 + 256 + 256 + 3 by norm_num]
  simp only [pow_add]
  norm_num

theorem occupation_logTwo_three_lt_1539_971 :
    logTwo 3 < (1539 : ℝ) / 971 := by
  have hp : (3 : ℝ) ^ (971 : ℕ) < (2 : ℝ) ^ (1539 : ℕ) := by
    exact_mod_cast occupation_three_pow_971_lt_two_pow_1539
  have hh := logTwo_pow_lt (by norm_num : 0 < (3 : ℝ)) hp
  norm_num only [Nat.cast_ofNat] at hh
  nlinarith only [hh]

theorem occupation_weightB_sharp_power :
    (1 : ℝ) < cutoffWeightB ^ (180 : ℕ) * (2 : ℝ) ^ (247 : ℕ) := by
  norm_num [cutoffWeightB]

theorem occupation_logWeightB_lower :
    -(247 : ℝ) / 180 < logTwo cutoffWeightB := by
  have hq : 0 < cutoffWeightB := by
    norm_num [cutoffWeightB]
  have hh := logTwo_lt (by norm_num : 0 < (1 : ℝ))
    occupation_weightB_sharp_power
  rw [r17_logTwo_one,
    logTwo_mul (pow_pos hq 180) (by positivity : 0 < (2 : ℝ) ^ (247 : ℕ)),
    logTwo_pow, logTwo_pow, logTwo_two] at hh
  norm_num only [Nat.cast_ofNat, mul_one] at hh
  linarith only [hh]

def occupationLogError : ℝ := r17LogError 808

theorem occupationLogError_small :
    r17Tilt * occupationLogError < (19 : ℝ) / 100000 := by
  have hlog := occupation_log_two_gt_seventeen_twentyfive
  unfold occupationLogError r17LogError r17Tilt
  rw [show
      (6 / 5 : ℝ) * ((((7 : ℝ) / 81) / 808) / Real.log 2) =
        (((6 / 5 : ℝ) * (((7 : ℝ) / 81) / 808)) / Real.log 2) by ring]
  apply (div_lt_iff₀ log_two_pos).2
  nlinarith only [hlog]

theorem occupation_step_log_bound
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    logTwo (step a x : ℝ) - logTwo (x : ℝ) ≤
      logTwo (r17Multiplier a) + occupationLogError := by
  have hx := guarded_input_lower_bound a x hg
  exact r17_step_log_bound hg (by norm_num)
    (by exact_mod_cast (show (808 : ℕ) < x by omega))

theorem occupation_branch_slack (a : Letter) :
    r17Tilt * logTwo (r17Multiplier a) + (19 : ℝ) / 100000 ≤
      logTwo (r17LetterWeight a) +
        r17Exponent * (bitClock a : ℝ) := by
  cases a with
  | A =>
      have h3 := logTwo_three_lt_485_306
      have hq := r17LogWeightA_lower
      rw [r17Multiplier_log]
      norm_num [r17Tilt, r17LetterWeight, r17Exponent,
        ternaryClock, bitClock] at hq ⊢
      linarith only [h3, hq]
  | B =>
      have h3 := occupation_logTwo_three_lt_1539_971
      have hq := occupation_logWeightB_lower
      rw [r17Multiplier_log]
      norm_num [r17Tilt, r17LetterWeight, r17Exponent,
        ternaryClock, bitClock] at hq ⊢
      linarith only [h3, hq]

theorem occupation_branch_log_weight
    {a : Letter} {x : ℕ} (hg : Guard a x) :
    r17Tilt * (logTwo (step a x : ℝ) - logTwo (x : ℝ)) ≤
      logTwo (r17LetterWeight a) +
        r17Exponent * (bitClock a : ℝ) := by
  have hs := occupation_step_log_bound hg
  have hsmul := mul_le_mul_of_nonneg_left hs r17Tilt_nonneg
  have herr := occupationLogError_small
  have hslack := occupation_branch_slack a
  nlinarith only [hsmul, herr, hslack]

theorem occupation_word_log_weight
    {w : List Letter} {x : ℕ} (hw : Successful w x) :
    r17Tilt * (logTwo (walk w x : ℝ) - logTwo (x : ℝ)) ≤
      logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) +
        r17Exponent * (wordClock w : ℝ) := by
  induction w generalizing x with
  | nil =>
      simp [walk, cutoffWordWeight, wordClock, logTwo]
  | cons a w ih =>
      have ht := ih (x := step a x) (successful_tail hw)
      have hb := occupation_branch_log_weight hw.2.1
      have hweightPos :
          0 < cutoffWordWeight cutoffWeightA cutoffWeightB w :=
        cutoffWordWeight_pos
          (by norm_num [cutoffWeightA])
          (by norm_num [cutoffWeightB]) w
      have hlogWeight :
          logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB (a :: w)) =
            logTwo (r17LetterWeight a) +
              logTwo (cutoffWordWeight cutoffWeightA cutoffWeightB w) := by
        rw [r17_wordWeight_cons,
          logTwo_mul (r17LetterWeight_pos a) hweightPos]
      simp only [walk, wordClock, Nat.cast_add, hlogWeight]
      nlinarith only [ht, hb]

theorem oneOrbitHeightScale_pos : 0 < oneOrbitHeightScale := by
  norm_num [oneOrbitHeightScale]

theorem logTwo_oneOrbitHeightScale : logTwo oneOrbitHeightScale = 80 := by
  unfold oneOrbitHeightScale
  rw [logTwo_pow, logTwo_two]
  norm_num

theorem oneOrbit_good_cutoff_weight_lower
    {H : ℝ} {h y : ℕ} {u : List Letter}
    (hH : 1 ≤ H) (hy : (y : ℝ) ≤ H)
    (hh : h = Nat.ceil (logTwo H))
    (hu : u ∈ clockCutoffWords h)
    (hs : Successful u y)
    (hend : H / oneOrbitHeightScale < (walk u y : ℝ)) :
    (2 : ℝ) ^ (-98 - r17Exponent * logTwo H) ≤
      cutoffWordWeight cutoffWeightA cutoffWeightB u := by
  have hHpos : 0 < H := by linarith
  have hypos : 0 < (y : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < (9 : ℕ))
      (native_ge_nine hs.1))
  have hendpos : 0 < (walk u y : ℝ) := by
    have hn := native_ge_nine (successful_endpoint u y hs)
    exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < (9 : ℕ)) hn)
  have hlogEnd := logTwo_lt
    (div_pos hHpos oneOrbitHeightScale_pos) hend
  rw [logTwo_div hHpos oneOrbitHeightScale_pos,
    logTwo_oneOrbitHeightScale] at hlogEnd
  have hlogStart := logTwo_mono hypos hy
  have hgap :
      -80 < logTwo (walk u y : ℝ) - logTwo (y : ℝ) := by
    linarith only [hlogEnd, hlogStart]
  have hgrowth := occupation_word_log_weight hs
  have hclockNat := (mem_clockCutoffWords_clock_bounds hu).2
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ logTwo H by
      rw [← r17_logTwo_one]
      exact logTwo_mono (by norm_num) hH)
  have hclockR : (wordClock u : ℝ) ≤ (h : ℝ) + 15 := by
    exact_mod_cast hclockNat
  rw [hh] at hclockR
  have hclock : (wordClock u : ℝ) < logTwo H + 16 := by
    linarith only [hclockR, hceil]
  have hgapMul := mul_lt_mul_of_pos_left hgap r17Tilt_pos
  have hclockMul := mul_lt_mul_of_pos_left hclock r17Exponent_pos
  have hconst :
      16 * r17Exponent + 80 * r17Tilt < 98 := by
    norm_num [r17Exponent, r17Tilt]
  apply two_rpow_le_of_le_logTwo
    (cutoffWordWeight_pos
      (by norm_num [cutoffWeightA])
      (by norm_num [cutoffWeightB]) u)
  nlinarith only [hgrowth, hgapMul, hclockMul, hconst]

theorem oneOrbitGoodCuts_card_le
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitGoodCuts (Nat.ceil (logTwo H)) H w x).card : ℝ) ≤
      (2 : ℝ) ^ (98 : ℕ) * H ^ (r17Exponent : ℝ) := by
  classical
  let h := Nat.ceil (logTwo H)
  let G := oneOrbitGoodCuts h H w x
  let S := G.image (oneOrbitCutState w x)
  let δ : ℝ := (2 : ℝ) ^ (-98 - r17Exponent * logTwo H)
  have hHpos : 0 < H := by linarith
  have hδ : 0 < δ := by
    unfold δ
    exact Real.rpow_pos_of_pos (by norm_num) _
  have hSCard : S.card = G.card := by
    unfold S
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    exact hdist
      (mem_oneOrbitGoodCuts.mp hi).1
      (mem_oneOrbitGoodCuts.mp hj).1 heq
  have hbound : (S.card : ℝ) ≤ 1 / δ := by
    apply successful_cutoff_weighted_card_le
      (N := Nat.floor H) (h := h) (S := S)
      (floor_lt_cylinder_at_ceil_logTwo hHpos.le) hδ
    intro y hyS
    rcases Finset.mem_image.mp hyS with ⟨i, hiG, rfl⟩
    rcases mem_oneOrbitGoodCuts.mp hiG with
      ⟨hi, hlow, hfuture, hhigh⟩
    have hspec := oneOrbitCutoffWord_spec hi hfuture
    have hsuccess := oneOrbit_cutoff_successful hw hi hfuture
    refine ⟨(Nat.le_floor_iff hHpos.le).2 hlow,
      oneOrbitCutoffWord h w i, hspec.1, hsuccess, ?_⟩
    apply oneOrbit_good_cutoff_weight_lower hH hlow rfl hspec.1 hsuccess
    rw [← oneOrbitCutState_cutoffEnd hi hfuture]
    exact hhigh
  have hrecip :
      1 / δ = (2 : ℝ) ^ (98 : ℕ) * H ^ (r17Exponent : ℝ) := by
    unfold δ
    rw [show -98 - r17Exponent * logTwo H =
        -(98 + r17Exponent * logTwo H) by ring,
      one_div_two_rpow_neg,
      Real.rpow_add (by norm_num : 0 < (2 : ℝ))
        98 (r17Exponent * logTwo H),
      two_rpow_mul_logTwo hHpos r17Exponent]
    norm_num
  calc
    ((oneOrbitGoodCuts (Nat.ceil (logTwo H)) H w x).card : ℝ) =
        (S.card : ℝ) := by
          change (G.card : ℝ) = (S.card : ℝ)
          exact_mod_cast hSCard.symm
    _ ≤ 1 / δ := hbound
    _ = (2 : ℝ) ^ (98 : ℕ) * H ^ (r17Exponent : ℝ) := hrecip

def oneOrbitBadTag (h : ℕ) (w : List Letter) (x i : ℕ) : ℕ × ℕ :=
  (wordClock (oneOrbitCutoffWord h w i) - h,
    oneOrbitCutState w x (oneOrbitCutoffEnd h w i))

theorem oneOrbitBadCuts_card_le
    {h : ℕ} {H : ℝ} {w : List Letter} {x : ℕ}
    (_hw : Successful w x) (hdist : OneOrbitCutStatesDistinct w x) :
    (oneOrbitBadCuts h H w x).card ≤
      16 * (oneOrbitLowCuts (H / oneOrbitHeightScale) w x).card := by
  classical
  let T := (Finset.range 16).product
    (oneOrbitLowStates (H / oneOrbitHeightScale) w x)
  have hmaps : Set.MapsTo (oneOrbitBadTag h w x)
      (oneOrbitBadCuts h H w x) T := by
    intro i hiBad
    rcases mem_oneOrbitBadCuts.mp hiBad with
      ⟨hi, _, hfuture, hend⟩
    have hspec := oneOrbitCutoffWord_spec hi hfuture
    have hbounds := mem_clockCutoffWords_clock_bounds hspec.1
    change oneOrbitBadTag h w x i ∈ T
    apply Finset.mem_product.mpr
    constructor
    · apply Finset.mem_range.mpr
      unfold oneOrbitBadTag
      dsimp
      omega
    · apply Finset.mem_image.mpr
      refine ⟨oneOrbitCutoffEnd h w i, ?_, rfl⟩
      apply mem_oneOrbitLowCuts.mpr
      exact ⟨oneOrbitCutoffEnd_le hi hfuture, hend⟩
  have hinj : Set.InjOn (oneOrbitBadTag h w x)
      (oneOrbitBadCuts h H w x) := by
    intro i hiBad j hjBad htag
    rcases mem_oneOrbitBadCuts.mp hiBad with
      ⟨hi, _, hfuturei, _⟩
    rcases mem_oneOrbitBadCuts.mp hjBad with
      ⟨hj, _, hfuturej, _⟩
    have hsI := oneOrbitCutoffWord_spec hi hfuturei
    have hsJ := oneOrbitCutoffWord_spec hj hfuturej
    have hbI := mem_clockCutoffWords_clock_bounds hsI.1
    have hbJ := mem_clockCutoffWords_clock_bounds hsJ.1
    have hfirst := congrArg Prod.fst htag
    have hsecond := congrArg Prod.snd htag
    simp only [oneOrbitBadTag] at hfirst hsecond
    have hclockWord :
        wordClock (oneOrbitCutoffWord h w i) =
          wordClock (oneOrbitCutoffWord h w j) := by
      omega
    have hendi := oneOrbitCutoffEnd_le hi hfuturei
    have hendj := oneOrbitCutoffEnd_le hj hfuturej
    have hendEq : oneOrbitCutoffEnd h w i = oneOrbitCutoffEnd h w j :=
      hdist hendi hendj hsecond
    have hclockI := oneOrbit_cutClock_cutoffEnd hi hfuturei
    have hclockJ := oneOrbit_cutClock_cutoffEnd hj hfuturej
    have hstartClock : wordClock (w.take i) = wordClock (w.take j) := by
      rw [hendEq] at hclockI
      omega
    exact oneOrbit_cutClock_injective hi hj hstartClock
  have hcard := Finset.card_le_card_of_injOn
    (oneOrbitBadTag h w x) hmaps hinj
  calc
    (oneOrbitBadCuts h H w x).card ≤ T.card := hcard
    _ = 16 * (oneOrbitLowStates
        (H / oneOrbitHeightScale) w x).card := by
          simp [T]
    _ = 16 * (oneOrbitLowCuts
        (H / oneOrbitHeightScale) w x).card := by
          rw [oneOrbitLowStates_card hdist]

theorem oneOrbitLowCuts_subset_split
    (h : ℕ) (H : ℝ) (w : List Letter) (x : ℕ) :
    oneOrbitLowCuts H w x ⊆
      oneOrbitTerminalCuts h H w x ∪
        (oneOrbitGoodCuts h H w x ∪ oneOrbitBadCuts h H w x) := by
  classical
  intro i hi
  rcases mem_oneOrbitLowCuts.mp hi with ⟨hibound, hilow⟩
  by_cases hfuture : h ≤ wordClock (w.drop i)
  · by_cases hhigh :
        H / oneOrbitHeightScale <
          (oneOrbitCutState w x (oneOrbitCutoffEnd h w i) : ℝ)
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      left
      exact mem_oneOrbitGoodCuts.mpr
        ⟨hibound, hilow, hfuture, hhigh⟩
    · apply Finset.mem_union.mpr
      right
      apply Finset.mem_union.mpr
      right
      exact mem_oneOrbitBadCuts.mpr
        ⟨hibound, hilow, hfuture, le_of_not_gt hhigh⟩
  · apply Finset.mem_union.mpr
    left
    exact mem_oneOrbitTerminalCuts.mpr
      ⟨hibound, hilow, Nat.lt_of_not_ge hfuture⟩

theorem oneOrbitLowCuts_card_split
    (h : ℕ) (H : ℝ) (w : List Letter) (x : ℕ) :
    (oneOrbitLowCuts H w x).card ≤
      (oneOrbitTerminalCuts h H w x).card +
        (oneOrbitGoodCuts h H w x).card +
          (oneOrbitBadCuts h H w x).card := by
  have hsub := Finset.card_le_card
    (oneOrbitLowCuts_subset_split h H w x)
  have houter := Finset.card_union_le
    (oneOrbitTerminalCuts h H w x)
    (oneOrbitGoodCuts h H w x ∪ oneOrbitBadCuts h H w x)
  have hinner := Finset.card_union_le
    (oneOrbitGoodCuts h H w x) (oneOrbitBadCuts h H w x)
  omega

theorem oneOrbit_ceil_logTwo_le
    {H : ℝ} (hH : 1 ≤ H) :
    (Nat.ceil (logTwo H) : ℝ) ≤
      32 * H ^ (r17Exponent : ℝ) := by
  have hH0 : 0 ≤ H := by linarith
  have hHpos : 0 < H := by linarith
  have hpow0 : 0 ≤ H ^ (r17Exponent : ℝ) :=
    Real.rpow_nonneg hH0 _
  have hpow1 : 1 ≤ H ^ (r17Exponent : ℝ) :=
    Real.one_le_rpow hH (by norm_num [r17Exponent])
  have hraw := Real.log_le_rpow_div hH0 r17Exponent_pos
  have hlogmul := mul_le_mul_of_nonneg_right
    occupation_log_two_gt_seventeen_twentyfive.le hpow0
  have hL : logTwo H ≤ 20 * H ^ (r17Exponent : ℝ) := by
    unfold logTwo
    apply (div_le_iff₀ log_two_pos).2
    simp only [r17Exponent] at hraw hlogmul hpow0 ⊢
    linarith only [hraw, hlogmul, hpow0]
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ logTwo H by
      rw [← r17_logTwo_one]
      exact logTwo_mono (by norm_num) hH)
  nlinarith only [hL, hceil, hpow1]

theorem oneOrbitLowCuts_eq_empty_of_lt_nine
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hw : Successful w x) (hH : H < 9) :
    oneOrbitLowCuts H w x = ∅ := by
  classical
  ext i
  constructor
  · intro hi
    rcases mem_oneOrbitLowCuts.mp hi with ⟨_, hilow⟩
    have hp := successful_prefix_of_isPrefix (List.take_prefix i w) hw
    have hn := native_ge_nine (successful_endpoint (w.take i) x hp)
    have hnR : (9 : ℝ) ≤ (oneOrbitCutState w x i : ℝ) := by
      unfold oneOrbitCutState
      exact_mod_cast hn
    exact False.elim (by linarith)
  · intro hi
    simp at hi

theorem oneOrbit_occupation_recursion
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitLowCuts H w x).card : ℝ) ≤
      ((2 : ℝ) ^ (98 : ℕ) + 32) * H ^ (r17Exponent : ℝ) +
        16 * ((oneOrbitLowCuts (H / oneOrbitHeightScale) w x).card : ℝ) := by
  let h := Nat.ceil (logTwo H)
  have hsplit := oneOrbitLowCuts_card_split h H w x
  have hterm := oneOrbitTerminalCuts_card_le h H w x
  have hgood := oneOrbitGoodCuts_card_le hH hw hdist
  have hbad := oneOrbitBadCuts_card_le
    (h := h) (H := H) hw hdist
  have hceil := oneOrbit_ceil_logTwo_le hH
  have hsplitR :
      ((oneOrbitLowCuts H w x).card : ℝ) ≤
        ((oneOrbitTerminalCuts h H w x).card : ℝ) +
          ((oneOrbitGoodCuts h H w x).card : ℝ) +
            ((oneOrbitBadCuts h H w x).card : ℝ) := by
    exact_mod_cast hsplit
  have htermR :
      ((oneOrbitTerminalCuts h H w x).card : ℝ) ≤ h := by
    exact_mod_cast hterm
  have hbadR :
      ((oneOrbitBadCuts h H w x).card : ℝ) ≤
        16 * ((oneOrbitLowCuts (H / oneOrbitHeightScale) w x).card : ℝ) := by
    exact_mod_cast hbad
  change ((oneOrbitLowCuts H w x).card : ℝ) ≤ _
  nlinarith only [hsplitR, htermR, hgood, hbadR, hceil]

theorem oneOrbitHeightScale_ge_two : (2 : ℝ) ≤ oneOrbitHeightScale := by
  norm_num [oneOrbitHeightScale]

theorem oneOrbitHeightScale_rpow_ge_thirty_two :
    (32 : ℝ) ≤ oneOrbitHeightScale ^ (r17Exponent : ℝ) := by
  unfold oneOrbitHeightScale
  calc
    (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) := by norm_num
    _ = (2 : ℝ) ^ (5 : ℝ) :=
      (Real.rpow_natCast (2 : ℝ) 5).symm
    _ ≤ (2 : ℝ) ^ ((80 : ℝ) * r17Exponent) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (by norm_num [r17Exponent])
    _ = ((2 : ℝ) ^ (80 : ℕ)) ^ (r17Exponent : ℝ) :=
      Real.rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ))
        80 r17Exponent

theorem oneOrbit_scale_contraction
    {H : ℝ} (hH : 0 ≤ H) :
    16 * (H / oneOrbitHeightScale) ^ (r17Exponent : ℝ) ≤
      H ^ (r17Exponent : ℝ) / 2 := by
  have hscale0 : 0 ≤ oneOrbitHeightScale := oneOrbitHeightScale_pos.le
  have hpowH : 0 ≤ H ^ (r17Exponent : ℝ) :=
    Real.rpow_nonneg hH _
  have hpowScale : 0 < oneOrbitHeightScale ^ (r17Exponent : ℝ) :=
    Real.rpow_pos_of_pos oneOrbitHeightScale_pos _
  have hdiv := div_le_div_of_nonneg_left hpowH
    (by norm_num : 0 < (32 : ℝ))
    oneOrbitHeightScale_rpow_ge_thirty_two
  rw [Real.div_rpow hH hscale0] at ⊢
  have hmul := mul_le_mul_of_nonneg_left hdiv (by norm_num : 0 ≤ (16 : ℝ))
  nlinarith only [hmul]


theorem oneOrbit_local_charge_le_half
    {H : ℝ} (hH : 1 ≤ H) :
    ((2 : ℝ) ^ (98 : ℕ) + 32) * H ^ (r17Exponent : ℝ) ≤
      oneOrbitOccupationConstant * H ^ (r17Exponent : ℝ) / 2 := by
  have hpow : 0 ≤ H ^ (r17Exponent : ℝ) :=
    Real.rpow_nonneg (by linarith) _
  have hc :
      (2 : ℝ) ^ (98 : ℕ) + 32 ≤ oneOrbitOccupationConstant / 2 := by
    norm_num [oneOrbitOccupationConstant]
  nlinarith only [hpow, hc]

theorem one_orbit_occupation_bound
    {H : ℝ} {w : List Letter} {x : ℕ}
    (hH : 1 ≤ H) (hw : Successful w x)
    (hdist : OneOrbitCutStatesDistinct w x) :
    ((oneOrbitLowCuts H w x).card : ℝ) ≤
      oneOrbitOccupationConstant * H ^ (r17Exponent : ℝ) := by
  have hmain :
      ∀ n : ℕ, ∀ Y : ℝ, Nat.floor Y = n → 1 ≤ Y →
        ((oneOrbitLowCuts Y w x).card : ℝ) ≤
          oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro Y hfloor hY
        have hrec := oneOrbit_occupation_recursion hY hw hdist
        have hlocal := oneOrbit_local_charge_le_half hY
        by_cases hsmall : Y / oneOrbitHeightScale < 1
        · have hempty := oneOrbitLowCuts_eq_empty_of_lt_nine
            (w := w) (x := x) hw (by linarith)
          rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero, add_zero] at hrec
          have hpow : 0 ≤ Y ^ (r17Exponent : ℝ) :=
            Real.rpow_nonneg (by linarith) _
          have hprofile :
              0 ≤ oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) :=
            mul_nonneg (by norm_num [oneOrbitOccupationConstant]) hpow
          have hhalf :
              oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) / 2 ≤
                oneOrbitOccupationConstant * Y ^ (r17Exponent : ℝ) := by
            linarith only [hprofile]
          exact hrec.trans (hlocal.trans hhalf)
        · have hnext : 1 ≤ Y / oneOrbitHeightScale := le_of_not_gt hsmall
          have hY0 : 0 ≤ Y := by linarith
          have hdiv0 : 0 ≤ Y / oneOrbitHeightScale :=
            div_nonneg hY0 oneOrbitHeightScale_pos.le
          have hhalf : Y / oneOrbitHeightScale ≤ Y / 2 := by
            exact div_le_div_of_nonneg_left hY0
              (by norm_num : 0 < (2 : ℝ)) oneOrbitHeightScale_ge_two
          have hfloorNext : Nat.floor (Y / oneOrbitHeightScale) < n := by
            rw [← hfloor]
            have hf := Nat.lt_floor_add_one Y
            apply (Nat.floor_lt hdiv0).2
            linarith only [hnext, hhalf, hf]
          have hih := ih (Nat.floor (Y / oneOrbitHeightScale))
            hfloorNext (Y / oneOrbitHeightScale) rfl hnext
          have hihmul := mul_le_mul_of_nonneg_left hih
            (by norm_num : 0 ≤ (16 : ℝ))
          have hC0 : 0 ≤ oneOrbitOccupationConstant := by
            norm_num [oneOrbitOccupationConstant]
          have hcontract := mul_le_mul_of_nonneg_left
            (oneOrbit_scale_contraction hY0) hC0
          nlinarith only [hrec, hlocal, hihmul, hcontract]
  exact hmain (Nat.floor H) H rfl hH



def itinerarySegment (e : ℕ → Letter) (m n : ℕ) : List Letter :=
  itineraryPrefix (fun i => e (m + i)) n




theorem itineraryPrefix_length (e : ℕ → Letter) (n : ℕ) :
    (itineraryPrefix e n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [itineraryPrefix, ih]

theorem itinerarySegment_length (e : ℕ → Letter) (m n : ℕ) :
    (itinerarySegment e m n).length = n := by
  exact itineraryPrefix_length (fun i => e (m + i)) n

theorem itineraryPrefix_add (e : ℕ → Letter) (m n : ℕ) :
    itineraryPrefix e (m + n) =
      itineraryPrefix e m ++ itinerarySegment e m n := by
  induction n with
  | zero =>
      simp [itinerarySegment, itineraryPrefix]
  | succ n ih =>
      calc
        itineraryPrefix e (m + (n + 1)) =
            itineraryPrefix e (m + n) ++ [e (m + n)] := by
              rw [show m + (n + 1) = (m + n) + 1 by omega,
                itineraryPrefix]
        _ = (itineraryPrefix e m ++ itinerarySegment e m n) ++
            [e (m + n)] := by rw [ih]
        _ = itineraryPrefix e m ++
            (itinerarySegment e m n ++ [e (m + n)]) := by
              rw [List.append_assoc]
        _ = itineraryPrefix e m ++ itinerarySegment e m (n + 1) := by
              rfl

theorem itineraryState_add (e : ℕ → Letter) (x m n : ℕ) :
    itineraryState e x (m + n) =
      walk (itinerarySegment e m n) (itineraryState e x m) := by
  unfold itineraryState
  rw [itineraryPrefix_add, walk_append]

theorem itineraryState_succ (e : ℕ → Letter) (x n : ℕ) :
    itineraryState e x (n + 1) = step (e n) (itineraryState e x n) := by
  simpa [itinerarySegment, itineraryPrefix, walk] using
    (itineraryState_add e x n 1)

theorem follows_word_eq_of_length :
    ∀ (u v : List Letter) (x : ℕ),
      u.length = v.length →
      Follows u x → Follows v x → u = v := by
  intro u
  induction u with
  | nil =>
      intro v x hlen _ _
      cases v with
      | nil => rfl
      | cons b v => simp at hlen
  | cons a u ih =>
      intro v x hlen hu hv
      cases v with
      | nil => simp at hlen
      | cons b v =>
          have hab : a = b := guard_deterministic hu.1 hv.1
          subst b
          have hlen' : u.length = v.length := by
            simpa using hlen
          have huv : u = v :=
            ih v (step a x) hlen' hu.2 hv.2
          exact congrArg (List.cons a) huv

theorem infiniteItinerary_guard
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (n : ℕ) :
    Guard (e n) (itineraryState e x n) := by
  have hfull :
      Successful (itineraryPrefix e n ++ [e n]) x := by
    simpa only [itineraryPrefix] using hinf (n + 1)
  have hs :
      Successful [e n] (walk (itineraryPrefix e n) x) :=
    successful_suffix hfull
  simpa [itineraryState] using hs.2.1

theorem infiniteItinerary_segment
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (m n : ℕ) :
    Successful (itinerarySegment e m n) (itineraryState e x m) := by
  have hfull :
      Successful
        (itineraryPrefix e m ++ itinerarySegment e m n) x := by
    simpa only [itineraryPrefix_add] using hinf (m + n)
  simpa [itineraryState] using (successful_suffix hfull)

theorem infiniteItinerary_shift
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) (m : ℕ) :
    InfiniteItinerary (itineraryState e x m) (fun n => e (m + n)) := by
  intro n
  simpa [itinerarySegment] using
    (infiniteItinerary_segment hinf m n)

theorem tau_eq_top_of_infiniteItinerary
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e) :
    tau x = ⊤ := by
  apply (tau_eq_top_iff_forall_length x).2
  intro n
  exact ⟨itineraryPrefix e n, hinf n, itineraryPrefix_length e n⟩

theorem infiniteItinerary_unique
    {x : ℕ} {e f : ℕ → Letter}
    (he : InfiniteItinerary x e)
    (hf : InfiniteItinerary x f) :
    e = f := by
  funext n
  have hlen :
      (itineraryPrefix e n).length = (itineraryPrefix f n).length := by
    simp only [itineraryPrefix_length]
  have hp : itineraryPrefix e n = itineraryPrefix f n :=
    follows_word_eq_of_length
      (itineraryPrefix e n) (itineraryPrefix f n) x
      hlen (he n).2 (hf n).2
  have hs : itineraryState e x n = itineraryState f x n := by
    unfold itineraryState
    rw [hp]
  have hgf : Guard (f n) (itineraryState e x n) := by
    rw [hs]
    exact infiniteItinerary_guard hf n
  exact guard_deterministic (infiniteItinerary_guard he n) hgf

theorem infiniteItinerary_state_unique
    {x y : ℕ} {e : ℕ → Letter}
    (hx : InfiniteItinerary x e)
    (hy : InfiniteItinerary y e) :
    x = y := by
  let n := max x y
  let w := itineraryPrefix e n
  have hxw : Successful w x := by
    simpa [w] using hx n
  have hyw : Successful w y := by
    simpa [w] using hy n
  have hlen : w.length = n := by
    simpa [w] using itineraryPrefix_length e n
  have hclock : n ≤ wordClock w := by
    have hw := length_le_wordClock w
    omega
  have hxc : x ≤ wordClock w := by
    have hxn : x ≤ n := by
      dsimp [n]
      exact Nat.le_max_left x y
    exact le_trans hxn hclock
  have hyc : y ≤ wordClock w := by
    have hyn : y ≤ n := by
      dsimp [n]
      exact Nat.le_max_right x y
    exact le_trans hyn hclock
  have hxpow : x < 2 ^ wordClock w :=
    lt_of_lt_of_le x.lt_two_pow_self
      (Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hxc)
  have hypow : y < 2 ^ wordClock w :=
    lt_of_lt_of_le y.lt_two_pow_self
      (Nat.pow_le_pow_of_le (by norm_num : 1 < (2 : ℕ)) hyc)
  have hpos : 0 < 2 ^ wordClock w := by positivity
  have hxm : x < 10 * 2 ^ wordClock w := by omega
  have hym : y < 10 * 2 ^ wordClock w := by omega
  exact successful_eq_of_lt_cylinder hxw hyw hxm hym

theorem itineraryState_repeat_imp_cycle
    {x i j : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hij : i < j)
    (hstate : itineraryState e x i = itineraryState e x j) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  induction i generalizing j with
  | zero =>
      have hne : itineraryPrefix e j ≠ [] := by
        intro hnil
        have hlen := itineraryPrefix_length e j
        rw [hnil] at hlen
        simp at hlen
        omega
      have hclose : walk (itineraryPrefix e j) x = x := hstate.symm
      exact ⟨itineraryPrefix e j, hne, hinf j, hclose⟩
  | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
          have hstep :
              step (e i) (itineraryState e x i) =
                step (e j) (itineraryState e x j) := by
            simpa only [itineraryState_succ] using hstate
          have hpred := guarded_step_predecessor_unique
            (infiniteItinerary_guard hinf i)
            (infiniteItinerary_guard hinf j) hstep
          exact ih (j := j) (by omega) hpred.2

theorem eventually_periodic_itinerary_state_eq
    {x m p : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hperiod : ∀ n, e (m + p + n) = e (m + n)) :
    itineraryState e x m = itineraryState e x (m + p) := by
  let f : ℕ → Letter := fun n => e (m + n)
  let g : ℕ → Letter := fun n => e (m + p + n)
  have hleft : InfiniteItinerary (itineraryState e x m) f := by
    simpa [f] using infiniteItinerary_shift hinf m
  have hright : InfiniteItinerary (itineraryState e x (m + p)) g := by
    simpa [g] using infiniteItinerary_shift hinf (m + p)
  have hfg : g = f := by
    funext n
    simpa [f, g] using hperiod n
  rw [hfg] at hright
  exact infiniteItinerary_state_unique hleft hright

theorem eventually_periodic_itinerary_imp_cycle
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hperiodic : EventuallyPeriodicItinerary e) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  rcases hperiodic with ⟨m, p, hp, hperiod⟩
  have hstate :
      itineraryState e x m = itineraryState e x (m + p) :=
    eventually_periodic_itinerary_state_eq hinf hperiod
  exact itineraryState_repeat_imp_cycle hinf (by omega) hstate

theorem bounded_orbit_imp_cycle
    {x : ℕ} {e : ℕ → Letter}
    (hinf : InfiniteItinerary x e)
    (hbounded : ∃ N : ℕ, ∀ n, itineraryState e x n ≤ N) :
    ∃ w : List Letter,
      w ≠ [] ∧ Successful w x ∧ walk w x = x := by
  classical
  rcases hbounded with ⟨N, hN⟩
  let f : Fin (N + 2) → Fin (N + 1) := fun i =>
    ⟨itineraryState e x i.val, Nat.lt_succ_of_le (hN i.val)⟩
  have hnotinj : ¬ Function.Injective f :=
    Fintype.not_injective_of_card_lt f (by
      simp only [Fintype.card_fin]
      omega)
  rcases Function.not_injective_iff.mp hnotinj with
    ⟨i, j, hfij, hij⟩
  have hstate :
      itineraryState e x i.val = itineraryState e x j.val := by
    have hval := congrArg (fun q : Fin (N + 1) => q.val) hfij
    simpa [f] using hval
  have hne : i.val ≠ j.val := by
    intro h
    exact hij (Fin.ext h)
  by_cases hlt : i.val < j.val
  · exact itineraryState_repeat_imp_cycle hinf hlt hstate
  · have hgt : j.val < i.val := by omega
    exact itineraryState_repeat_imp_cycle hinf hgt hstate.symm



theorem clockWindowSignature_spec
    {k : ℕ} {v : List Letter} (h : k ≤ wordClock v) :
    clockWindowSignature k v ∈ clockCutoffWords k ∧
      List.IsPrefix (clockWindowSignature k v) v := by
  rw [clockWindowSignature, dif_pos h]
  have hs :=
    Classical.choose_spec
      (exists_clockCutoff_prefix (h := k) (w := v) h)
  exact ⟨(mem_clockCutoffWords_iff k _).2 hs.1, hs.2⟩




theorem mem_lowClockWindowCuts
    {w : List Letter} {x k H i : ℕ} :
    i ∈ lowClockWindowCuts w x k H ↔
      i ≤ w.length ∧
        k ≤ wordClock (w.drop i) ∧
          orbitCutState w x i ≤ H := by
  simp only [lowClockWindowCuts, Finset.mem_filter, Finset.mem_range,
    Nat.lt_succ_iff]

theorem successful_drop_at_cut
    {w : List Letter} {x i : ℕ} (hw : Successful w x) :
    Successful (w.drop i) (orbitCutState w x i) := by
  change Successful (w.drop i) (walk (w.take i) x)
  have hsplit : Successful (w.take i ++ w.drop i) x := by
    simpa only [List.take_append_drop] using hw
  exact successful_suffix hsplit

theorem successful_orbitClockWindowSignature
    {w : List Letter} {x k i : ℕ}
    (hw : Successful w x)
    (hk : k ≤ wordClock (w.drop i)) :
    Successful (orbitClockWindowSignature w k i)
      (orbitCutState w x i) := by
  unfold orbitClockWindowSignature
  exact successful_prefix_of_isPrefix
    (clockWindowSignature_spec hk).2
    (successful_drop_at_cut hw)

theorem orbitClockWindowSignature_clock_ge
    {w : List Letter} {k i : ℕ}
    (hk : k ≤ wordClock (w.drop i)) :
    k ≤ wordClock (orbitClockWindowSignature w k i) := by
  unfold orbitClockWindowSignature
  exact
    (mem_clockCutoffWords_clock_bounds
      (clockWindowSignature_spec hk).1).1

/-- Equal clock-window signatures force the two cut states into the
same residue class modulo `10 * 2^k`. -/
theorem orbitCutState_modEq_of_same_clockWindowSignature
    {w : List Letter} {x k i j : ℕ}
    (hw : Successful w x)
    (hi : k ≤ wordClock (w.drop i))
    (hj : k ≤ wordClock (w.drop j))
    (hsig : orbitClockWindowSignature w k i =
      orbitClockWindowSignature w k j) :
    Nat.ModEq (10 * 2 ^ k)
      (orbitCutState w x i) (orbitCutState w x j) := by
  have hsi := successful_orbitClockWindowSignature hw hi
  have hsj := successful_orbitClockWindowSignature hw hj
  have hsi' :
      Successful (orbitClockWindowSignature w k j)
        (orbitCutState w x i) := by
    rw [← hsig]
    exact hsi
  have hfull := successful_cylinder_modEq hsi' hsj
  have hclock := orbitClockWindowSignature_clock_ge hj
  exact hfull.of_dvd
    (mul_dvd_mul_left 10 (pow_dvd_pow 2 hclock))

/-- A finite pigeonhole lemma for signatures whose equal fibers lie in
one residue class modulo `M`.  The quotient by `M` supplies at most
`H / M + 1` positions in each signature fiber. -/
theorem finset_card_le_image_mul_div_add_one
    {α σ : Type*} [DecidableEq σ]
    (s : Finset α) (signature : α → σ) (state : α → ℕ)
    (H M : ℕ)
    (hstate : ∀ i ∈ s, state i ≤ H)
    (hinj : ∀ i ∈ s, ∀ j ∈ s,
      state i = state j → i = j)
    (hmod : ∀ i ∈ s, ∀ j ∈ s,
      signature i = signature j →
        Nat.ModEq M (state i) (state j)) :
    s.card ≤ (s.image signature).card * (H / M + 1) := by
  calc
    s.card ≤
        ((s.image signature).product
          (Finset.range (H / M + 1))).card := by
      apply Finset.card_le_card_of_injOn
        (fun i => (signature i, state i / M))
      · intro i hi
        refine Finset.mem_product.mpr ⟨?_, ?_⟩
        · exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
        · have hq : state i / M ≤ H / M :=
            Nat.div_le_div_right (hstate i hi)
          exact Finset.mem_range.mpr (Nat.lt_succ_of_le hq)
      · intro i hi j hj hij
        have hsig : signature i = signature j :=
          congrArg Prod.fst hij
        have hquot : state i / M = state j / M :=
          congrArg Prod.snd hij
        have hrem := hmod i hi j hj hsig
        change state i % M = state j % M at hrem
        apply hinj i hi j hj
        calc
          state i = state i % M + M * (state i / M) :=
            (Nat.mod_add_div (state i) M).symm
          _ = state j % M + M * (state j / M) := by
            rw [hrem, hquot]
          _ = state j := Nat.mod_add_div (state j) M
    _ = (s.image signature).card * (H / M + 1) := by
      have hprod := Finset.card_product (s.image signature) (Finset.range (H / M + 1))
      rw [Finset.card_range] at hprod
      exact hprod

/-- Taking an image cannot create more signatures than cuts. -/
theorem lowClockWindowSignatures_card_le_cuts
    (w : List Letter) (x k H : ℕ) :
    (lowClockWindowSignatures w x k H).card ≤
      (lowClockWindowCuts w x k H).card := by
  unfold lowClockWindowSignatures
  exact Finset.card_image_le

/-- The finite multiplicity form of the clock-window estimate. -/
theorem lowClockWindowCuts_card_le_signatures_mul
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x) :
    (lowClockWindowCuts w x k H).card ≤
      (lowClockWindowSignatures w x k H).card *
        (H / (10 * 2 ^ k) + 1) := by
  unfold lowClockWindowSignatures
  apply finset_card_le_image_mul_div_add_one
    (lowClockWindowCuts w x k H) (orbitClockWindowSignature w k)
    (fun i => orbitCutState w x i) H (10 * 2 ^ k)
  · intro i hi
    exact (mem_lowClockWindowCuts.mp hi).2.2
  · intro i hi j hj hij
    have hi' := mem_lowClockWindowCuts.mp hi
    have hj' := mem_lowClockWindowCuts.mp hj
    exact hdistinct hi'.1 hj'.1 hij
  · intro i hi j hj hsig
    have hi' := mem_lowClockWindowCuts.mp hi
    have hj' := mem_lowClockWindowCuts.mp hj
    exact orbitCutState_modEq_of_same_clockWindowSignature hw
      hi'.2.1 hj'.2.1 hsig

/-- The requested lower bound for the number of distinct signatures.
Natural-number division is the finite cardinality form of the quotient. -/
theorem lowClockWindowSignatures_card_lower
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x) :
    (lowClockWindowCuts w x k H).card /
        (H / (10 * 2 ^ k) + 1) ≤
      (lowClockWindowSignatures w x k H).card := by
  apply Nat.div_le_of_le_mul
  exact
    (lowClockWindowCuts_card_le_signatures_mul hw hdistinct).trans_eq
      (Nat.mul_comm _ _)

/-- If the height interval is shorter than one cylinder, equal signatures
force equal states and hence equal cuts. -/
theorem lowClockWindowSignature_injOn_of_lt_cylinder
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x)
    (hH : H < 10 * 2 ^ k) :
    Set.InjOn (orbitClockWindowSignature w k)
      (↑(lowClockWindowCuts w x k H) : Set ℕ) := by
  intro i hi j hj hsig
  have hi' := mem_lowClockWindowCuts.mp hi
  have hj' := mem_lowClockWindowCuts.mp hj
  have hmod :=
    orbitCutState_modEq_of_same_clockWindowSignature hw
      hi'.2.1 hj'.2.1 hsig
  have hstate : orbitCutState w x i = orbitCutState w x j :=
    hmod.eq_of_lt_of_lt
      (lt_of_le_of_lt hi'.2.2 hH)
      (lt_of_le_of_lt hj'.2.2 hH)
  exact hdistinct hi'.1 hj'.1 hstate

/-- In the sub-cylinder height range every low cut has its own signature. -/
theorem lowClockWindowSignatures_card_eq_cuts_of_lt_cylinder
    {w : List Letter} {x k H : ℕ}
    (hw : Successful w x)
    (hdistinct : OneOrbitCutStatesDistinct w x)
    (hH : H < 10 * 2 ^ k) :
    (lowClockWindowSignatures w x k H).card =
      (lowClockWindowCuts w x k H).card := by
  unfold lowClockWindowSignatures
  exact Finset.card_image_iff.mpr
    (lowClockWindowSignature_injOn_of_lt_cylinder
      hw hdistinct hH)

/-- Compose two exact guarded row equations, without evaluating any
candidate starting integer. -/
theorem r16_two_row_equation (a b : Letter) (x : ℕ)
    (ha : Guard a x) (hb : Guard b (step a x)) :
    (2 ^ bitClock a * 2 ^ bitClock b) * step b (step a x) =
      (3 ^ ternaryClock b * 3 ^ ternaryClock a) * x +
        (3 ^ ternaryClock b * offset a + 2 ^ bitClock a * offset b) := by
  calc
    (2 ^ bitClock a * 2 ^ bitClock b) * step b (step a x) =
        2 ^ bitClock a * (2 ^ bitClock b * step b (step a x)) := by
          rw [mul_assoc]
    _ = 2 ^ bitClock a *
          (3 ^ ternaryClock b * step a x + offset b) := by
          rw [step_equation b (step a x) hb]
    _ = 3 ^ ternaryClock b * (2 ^ bitClock a * step a x) +
          2 ^ bitClock a * offset b := by ring
    _ = (3 ^ ternaryClock b * 3 ^ ternaryClock a) * x +
          (3 ^ ternaryClock b * offset a + 2 ^ bitClock a * offset b) := by
          rw [step_equation a x ha]; ring

theorem r16_A_increases {x : ℕ} (hg : Guard Letter.A x) :
    x < step Letter.A x := by
  have h := step_equation Letter.A x hg
  norm_num [bitClock, ternaryClock, offset] at h
  omega

theorem r16_B_decreases {x : ℕ} (hg : Guard Letter.B x) :
    step Letter.B x < x := by
  have hx := guarded_input_lower_bound Letter.B x hg
  have h := step_equation Letter.B x hg
  norm_num [bitClock, ternaryClock, offset] at h
  omega

theorem r16_AB_decreases {x : ℕ}
    (ha : Guard Letter.A x) (hb : Guard Letter.B (step Letter.A x)) :
    step Letter.B (step Letter.A x) < x := by
  have hx := guarded_input_lower_bound Letter.A x ha
  have h := r16_two_row_equation Letter.A Letter.B x ha hb
  generalize step Letter.B (step Letter.A x) = y at h ⊢
  have e1 : (2 : ℕ) ^ bitClock Letter.A * 2 ^ bitClock Letter.B = 134217728 := by
    simp only [bitClock]; norm_num
  have e2 : (3 : ℕ) ^ ternaryClock Letter.B * 3 ^ ternaryClock Letter.A = 129140163 := by
    simp only [ternaryClock]; norm_num
  have e3 : (3 : ℕ) ^ ternaryClock Letter.B * offset Letter.A +
      2 ^ bitClock Letter.A * offset Letter.B = 21611205 := by
    simp only [ternaryClock, bitClock, offset]; norm_num
  rw [e1, e2, e3] at h
  by_contra hc
  have hc' : x ≤ y := Nat.le_of_not_lt hc
  nlinarith

/-- A nonempty closed lap rooted at a minimum starts with AA.
The one-letter case is ruled out explicitly before taking two rows. -/
theorem r16_minimum_starts_AA {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    ∃ v : List Letter, w = Letter.A :: Letter.A :: v := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a v =>
      have hfirst : x ≤ step a x := by
        have h := hmin [a] ⟨v, rfl⟩
        simpa only [walk] using h
      have ha : a = Letter.A := by
        cases a with
        | A => rfl
        | B =>
            exact False.elim
              ((not_lt_of_ge hfirst) (r16_B_decreases hs.2.1))
      subst a
      cases v with
      | nil =>
          have hclose : step Letter.A x = x := hc
          exact False.elim
            ((ne_of_gt (r16_A_increases hs.2.1)) hclose)
      | cons b v =>
          have hsecond : x ≤ step b (step Letter.A x) := by
            have h := hmin [Letter.A, b] ⟨v, rfl⟩
            simpa only [walk] using h
          have hb : b = Letter.A := by
            cases b with
            | A => rfl
            | B =>
                exact False.elim
                  ((not_lt_of_ge hsecond)
                    (r16_AB_decreases hs.2.1 hs.2.2.1))
          subst b
          exact ⟨v, rfl⟩

/-- The last letter at a minimum is B. The two-letter past is contained
in the given lap because its AA prefix has already excluded short laps. -/
theorem r16_minimum_ends_in_two_rows {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    ∃ (v : List Letter) (a : Letter), w = v ++ [a, Letter.B] := by
  obtain ⟨vf, hf⟩ := r16_minimum_starts_AA hw hs hc hmin
  have hlen : 2 ≤ w.length := by
    rw [hf]
    simp only [List.length_cons]
    omega
  obtain ⟨u, b, hu⟩ := strictWord_eq_append_singleton w hw
  have hsu : Successful (u ++ [b]) x := by
    rw [← hu]
    exact hs
  have hlast : Successful [b] (walk u x) := successful_suffix hsu
  have hclose : step b (walk u x) = x := by
    have h := hc
    rw [hu, walk_append] at h
    exact h
  have hbefore : x ≤ walk u x :=
    hmin u ⟨[b], hu.symm⟩
  have hb : b = Letter.B := by
    cases b with
    | A =>
        have hinc := r16_A_increases hlast.2.1
        rw [hclose] at hinc
        exact False.elim ((not_lt_of_ge hbefore) hinc)
    | B => rfl
  subst b
  have hune : u ≠ [] := by
    intro hnil
    have hshort : w.length = 1 := by
      rw [hu, hnil]; rfl
    omega
  obtain ⟨v, a, hv⟩ := strictWord_eq_append_singleton u hune
  refine ⟨v, a, ?_⟩
  rw [hu, hv, List.append_assoc]; rfl

/-- The forward AA cylinder. Scaling the native endpoint congruence
modulo 10 by the binary clock directly gives 10 * 2^22. -/
theorem r16_forward_AA_modEq {x : ℕ}
    (hs : Successful [Letter.A, Letter.A] x) :
    Nat.ModEq 41943040 x 3922729 := by
  have he := r16_two_row_equation Letter.A Letter.A x hs.2.1 hs.2.2.1
  norm_num [bitClock, ternaryClock, offset] at he
  have hn : Native (step Letter.A (step Letter.A x)) :=
    successful_endpoint [Letter.A, Letter.A] x hs
  have hm0 : Nat.ModEq 10 (step Letter.A (step Letter.A x)) 9 := hn
  have hm := Nat.ModEq.mul_left' 4194304 hm0
  change Nat.ModEq 41943040
    (4194304 * step Letter.A (step Letter.A x)) (4194304 * 9) at hm
  rw [he] at hm
  have hr : Nat.ModEq 41943040
      (4194304 * 9) (4782969 * 3922729 + 800415) := by decide
  have hh := Nat.ModEq.add_right_cancel' 800415 (hm.trans hr)
  exact Nat.ModEq.cancel_left_of_coprime (by decide) hh

/-- Backward AB cylinder from the exact chronological row composition. -/
theorem r16_backward_AB_modEq {x y : ℕ}
    (hs : Successful [Letter.A, Letter.B] y)
    (hc : walk [Letter.A, Letter.B] y = x) :
    Nat.ModEq 129140163 x 40095000 := by
  have he := r16_two_row_equation Letter.A Letter.B y hs.2.1 hs.2.2.1
  norm_num [bitClock, ternaryClock, offset] at he
  change step Letter.B (step Letter.A y) = x at hc
  rw [hc] at he
  have hm : Nat.ModEq 129140163 (134217728 * x) 21611205 := by
    rw [he]
    exact Nat.ModEq.modulus_mul_add
  have hr : Nat.ModEq 129140163
      21611205 (134217728 * 40095000) := by decide
  exact Nat.ModEq.cancel_left_of_coprime (by decide) (hm.trans hr)

/-- Backward BB cylinder from the exact chronological row composition. -/
theorem r16_backward_BB_modEq {x y : ℕ}
    (hs : Successful [Letter.B, Letter.B] y)
    (hc : walk [Letter.B, Letter.B] y = x) :
    Nat.ModEq 3486784401 x 869142960 := by
  have he := r16_two_row_equation Letter.B Letter.B y hs.2.1 hs.2.2.1
  norm_num [bitClock, ternaryClock, offset] at he
  change step Letter.B (step Letter.B y) = x at hc
  rw [hc] at he
  have hm : Nat.ModEq 3486784401 (4294967296 * x) 635757255 := by
    rw [he]
    exact Nat.ModEq.modulus_mul_add
  have hr : Nat.ModEq 3486784401
      635757255 (4294967296 * 869142960) := by decide
  exact Nat.ModEq.cancel_left_of_coprime (by decide) (hm.trans hr)

/-- AA future and AB past: the exact least nonnegative CRT residue. -/
theorem r16_crt_AB {x : ℕ}
    (hf : Nat.ModEq 41943040 x 3922729)
    (hb : Nat.ModEq 129140163 x 40095000) :
    x % 5416531022315520 = 919183948503849 := by
  have h1 : Nat.ModEq 41943040 x 919183948503849 :=
    hf.trans (by decide)
  have h2 : Nat.ModEq 129140163 x 919183948503849 :=
    hb.trans (by decide)
  have h : Nat.ModEq (41943040 * 129140163) x 919183948503849 :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (show Nat.Coprime 41943040 129140163 by decide)).mp ⟨h1, h2⟩
  change Nat.ModEq 5416531022315520 x 919183948503849 at h
  exact Nat.mod_eq_of_modEq h (by norm_num)

/-- AA future and BB past: the exact least nonnegative CRT residue. -/
theorem r16_crt_BB {x : ℕ}
    (hf : Nat.ModEq 41943040 x 3922729)
    (hb : Nat.ModEq 3486784401 x 869142960) :
    x % 146246337602519040 = 68391774090681129 := by
  have h1 : Nat.ModEq 41943040 x 68391774090681129 :=
    hf.trans (by decide)
  have h2 : Nat.ModEq 3486784401 x 68391774090681129 :=
    hb.trans (by decide)
  have h : Nat.ModEq (41943040 * 3486784401) x 68391774090681129 :=
    (Nat.modEq_and_modEq_iff_modEq_mul
      (show Nat.Coprime 41943040 3486784401 by decide)).mp ⟨h1, h2⟩
  change Nat.ModEq 146246337602519040 x 68391774090681129 at h
  exact Nat.mod_eq_of_modEq h (by norm_num)

/-- The numerical congruence floor, independent of cycle machinery. -/
theorem r16_two_sided_floor {x : ℕ}
    (hf : Nat.ModEq 41943040 x 3922729)
    (hb : Nat.ModEq 129140163 x 40095000 ∨
          Nat.ModEq 3486784401 x 869142960) :
    919183948503849 ≤ x := by
  rcases hb with hab | hbb
  · calc
      919183948503849 = x % 5416531022315520 := (r16_crt_AB hf hab).symm
      _ ≤ x := Nat.mod_le _ _
  · calc
      919183948503849 ≤ 68391774090681129 := by norm_num
      _ = x % 146246337602519040 := (r16_crt_BB hf hbb).symm
      _ ≤ x := Nat.mod_le _ _

/-- Two-row minimum floor, with prefix minimality.
No assumption of a least-period spelling. -/
theorem strict_cycle_min_ge {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x)
    (hmin : ∀ u : List Letter, List.IsPrefix u w → x ≤ walk u x) :
    919183948503849 ≤ x := by
  obtain ⟨v, hv⟩ := r16_minimum_starts_AA hw hs hc hmin
  have hfpre : List.IsPrefix [Letter.A, Letter.A] w := ⟨v, hv.symm⟩
  have hf := r16_forward_AA_modEq (successful_prefix_of_isPrefix hfpre hs)
  obtain ⟨u, a, hu⟩ := r16_minimum_ends_in_two_rows hw hs hc hmin
  have hsu : Successful (u ++ [a, Letter.B]) x := by
    rw [← hu]
    exact hs
  have hsb : Successful [a, Letter.B] (walk u x) :=
    successful_suffix hsu
  have hcb : walk [a, Letter.B] (walk u x) = x := by
    have h := hc
    rw [hu, walk_append] at h
    exact h
  apply r16_two_sided_floor hf
  cases a with
  | A => exact Or.inl (r16_backward_AB_modEq hsb hcb)
  | B => exact Or.inr (r16_backward_BB_modEq hsb hcb)

noncomputable section




theorem r21_val5_spec (k j : ℕ) (b : ZMod (5 ^ k))
    (hj : j ≤ k) :
    5 ^ j ∣ b.val ↔ j ≤ r21Val5 k b := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  unfold r21Val5
  by_cases hb : b.val = 0
  · simp [hb, hj]
  · rw [if_neg hb]
    exact padicValNat_dvd_iff_le hb

theorem r21_reduce_eq_natCast (t : ℕ) (x : ZMod (5 ^ (t + 1))) :
    r21Reduce t x = (x.val : ZMod 5) := by
  let : NeZero (5 ^ (t + 1) : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩
  calc
    r21Reduce t x =
        r21Reduce t (x.val : ZMod (5 ^ (t + 1))) :=
      congrArg (r21Reduce t) (ZMod.natCast_zmod_val x).symm
    _ = (x.val : ZMod 5) := map_natCast (r21Reduce t) x.val

theorem r21_reduce_zero_iff (t : ℕ) (x : ZMod (5 ^ (t + 1))) :
    r21Reduce t x = 0 ↔ 5 ∣ x.val := by
  rw [r21_reduce_eq_natCast, ZMod.natCast_eq_zero_iff]

/-- The kernel of multiplication by b restricted to the kernel of
reduction modulo 5. -/
abbrev r21Kernel (t : ℕ) (b : ZMod (5 ^ (t + 1))) :=
  {x : ZMod (5 ^ (t + 1)) // r21Reduce t x = 0 ∧ b * x = 0}

/-- The restricted kernel consists of exactly the multiples of
5^(t+1-min(t,v5(b))). The zero multiplier is included. -/
theorem r21_kernel_iff (t : ℕ)
    (b x : ZMod (5 ^ (t + 1))) :
    (r21Reduce t x = 0 ∧ b * x = 0) ↔
      5 ^ (t + 1 - min t (r21Val5 (t + 1) b)) ∣ x.val := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  let : NeZero (5 ^ (t + 1) : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩
  have hcast :
      ((b.val * x.val : ℕ) : ZMod (5 ^ (t + 1))) = b * x := by
    simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
  have hmul : b * x = 0 ↔ 5 ^ (t + 1) ∣ b.val * x.val := by
    rw [← hcast, ZMod.natCast_eq_zero_iff]
  rw [r21_reduce_zero_iff, hmul]
  by_cases hb : b.val = 0
  · rw [r21Val5, if_pos hb, min_eq_left (Nat.le_succ t), hb, zero_mul]
    have ht : t + 1 - t = 1 := by omega
    rw [ht, pow_one]
    simp
  · by_cases hx : x.val = 0
    · simp [hx]
    · have h5 : 5 ∣ x.val ↔ 1 ≤ padicValNat 5 x.val := by
        simpa only [pow_one] using
          (padicValNat_dvd_iff_le (p := 5) (n := 1) hx)
      have hp :
          5 ^ (t + 1) ∣ b.val * x.val ↔
            t + 1 ≤ padicValNat 5 b.val + padicValNat 5 x.val := by
        rw [padicValNat_dvd_iff_le (p := 5) (Nat.mul_ne_zero hb hx),
          padicValNat.mul (p := 5) hb hx]
      have hd :
          5 ^ (t + 1 - min t (padicValNat 5 b.val)) ∣ x.val ↔
            t + 1 - min t (padicValNat 5 b.val) ≤ padicValNat 5 x.val :=
        padicValNat_dvd_iff_le hx
      rw [r21Val5, if_neg hb, h5, hp, hd]
      by_cases hv : padicValNat 5 b.val ≤ t
      · rw [min_eq_right hv]
        omega
      · have hv' : t ≤ padicValNat 5 b.val := by omega
        rw [min_eq_left hv']
        omega

/-- Explicit finite parametrization of the restricted kernel.
The parametrization maps i to 5^(t+1-j)*i, with j=min(t,v5(b)). -/
theorem r21_kernel_card (t : ℕ) (b : ZMod (5 ^ (t + 1))) :
    Nat.card (r21Kernel t b) = 5 ^ min t (r21Val5 (t + 1) b) := by
  classical
  let : NeZero (5 ^ (t + 1) : ℕ) := ⟨pow_ne_zero _ (by norm_num)⟩
  let j : ℕ := min t (r21Val5 (t + 1) b)
  let d : ℕ := 5 ^ (t + 1 - j)
  let e : ℕ := 5 ^ j
  have hj : j ≤ t := min_le_left _ _
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hde : d * e = 5 ^ (t + 1) := by
    change 5 ^ (t + 1 - j) * 5 ^ j = 5 ^ (t + 1)
    rw [← pow_add]
    have hh : t + 1 - j + j = t + 1 := by omega
    rw [hh]
  have hbound (i : Fin e) : d * i.val < 5 ^ (t + 1) := by
    rw [← hde]
    exact mul_lt_mul_of_pos_left i.isLt hd
  let f : Fin e → r21Kernel t b := fun i =>
    ⟨((d * i.val : ℕ) : ZMod (5 ^ (t + 1))),
      (r21_kernel_iff t b _).2 (by
        change d ∣ ((d * i.val : ℕ) : ZMod (5 ^ (t + 1))).val
        rw [ZMod.val_natCast_of_lt (hbound i)]
        exact ⟨i.val, rfl⟩)⟩
  have hval (i : Fin e) : (f i).val.val = d * i.val := by
    change ((d * i.val : ℕ) : ZMod (5 ^ (t + 1))).val = d * i.val
    exact ZMod.val_natCast_of_lt (hbound i)
  have hinj : Function.Injective f := by
    intro i l h
    have hh : (f i).val.val = (f l).val.val :=
      congrArg (fun x : r21Kernel t b => x.val.val) h
    rw [hval i, hval l] at hh
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left hd hh
  have hsurj : Function.Surjective f := by
    intro x
    have hx : d ∣ x.val.val := (r21_kernel_iff t b x.val).1 x.property
    rcases hx with ⟨i, hi⟩
    have hlt : d * i < d * e := by
      rw [hde, ← hi]
      exact ZMod.val_lt x.val
    have hi' : i < e := by
      apply lt_of_not_ge
      intro hge
      exact (not_lt_of_ge (Nat.mul_le_mul_left d hge)) hlt
    refine ⟨⟨i, hi'⟩, Subtype.ext ?_⟩
    change ((d * i : ℕ) : ZMod (5 ^ (t + 1))) = x.val
    rw [← hi, ZMod.natCast_zmod_val]
  change Nat.card (r21Kernel t b) = e
  exact Nat.card_eq_of_equiv_fin (Equiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- Fixed residues of an affine map, within a prescribed class mod 5. -/
abbrev r21AffineFixed (t : ℕ)
    (a c : ZMod (5 ^ (t + 1))) (r : ZMod 5) :=
  {x : ZMod (5 ^ (t + 1)) // r21Reduce t x = r ∧ a * x + c = x}

/-- Translation by one fixed residue identifies the set of fixed
residues in its mod-5 class with the restricted multiplication kernel. -/
def r21FixedEquivKernel (t : ℕ)
    (a c : ZMod (5 ^ (t + 1))) (r : ZMod 5)
    (x₀ : r21AffineFixed t a c r) :
    r21AffineFixed t a c r ≃ r21Kernel t (a - 1) where
  toFun x := ⟨x.val - x₀.val, by
    constructor
    · rw [map_sub, x.property.1, x₀.property.1, sub_self]
    · linear_combination x.property.2 - x₀.property.2⟩
  invFun y := ⟨y.val + x₀.val, by
    constructor
    · rw [map_add, y.property.1, x₀.property.1, zero_add]
    · linear_combination y.property.2 + x₀.property.2⟩
  left_inv x := by
    apply Subtype.ext
    change x.val - x₀.val + x₀.val = x.val
    exact sub_add_cancel _ _
  right_inv y := by
    apply Subtype.ext
    change y.val + x₀.val - x₀.val = y.val
    exact add_sub_cancel_right _ _

/-- General affine return count on a residue class at level 5^(t+1).
The assertion is stronger than the preserving-unit case: no
preservation or unit hypothesis is necessary for the multiplicity. -/
theorem r21_affine_fixed_count (t : ℕ)
    (a c : ZMod (5 ^ (t + 1))) (r : ZMod 5) :
    Nat.card (r21AffineFixed t a c r) = 0 ∨
      Nat.card (r21AffineFixed t a c r) =
        5 ^ min t (r21Val5 (t + 1) (a - 1)) := by
  classical
  by_cases hx : Nonempty (r21AffineFixed t a c r)
  · rcases hx with ⟨x₀⟩
    right
    calc
      Nat.card (r21AffineFixed t a c r) =
          Nat.card (r21Kernel t (a - 1)) :=
        Nat.card_congr (r21FixedEquivKernel t a c r x₀)
      _ = 5 ^ min t (r21Val5 (t + 1) (a - 1)) :=
        r21_kernel_card t (a - 1)
  · let : IsEmpty (r21AffineFixed t a c r) := ⟨fun x => hx ⟨x⟩⟩
    exact Or.inl Nat.card_of_isEmpty




theorem r21_two_mul_invTwo (t : ℕ) :
    (2 : ZMod (5 ^ (t + 1))) * r21InvTwo t = 1 := by
  unfold r21InvTwo
  exact ZMod.coe_mul_inv_eq_one 2
    ((show Nat.Prime 5 by norm_num).coprime_pow_of_not_dvd
      (show ¬ 5 ∣ (2 : ℕ) by norm_num))

theorem r21_two_pow_mul_invTwo (t n : ℕ) :
    (2 : ZMod (5 ^ (t + 1))) ^ n * r21InvTwo t ^ n = 1 := by
  rw [← mul_pow, r21_two_mul_invTwo, one_pow]

theorem r21_reduce_invTwo (t : ℕ) :
    r21Reduce t (r21InvTwo t) = (3 : ZMod 5) := by
  have h : (2 : ZMod 5) * r21Reduce t (r21InvTwo t) = 1 := by
    simpa only [map_mul, map_ofNat, map_one] using
      congrArg (r21Reduce t) (r21_two_mul_invTwo t)
  calc
    r21Reduce t (r21InvTwo t) = (2 : ZMod 5)⁻¹ :=
      (ZMod.inv_eq_of_mul_eq_one 5 2 _ h).symm
    _ = 3 := ZMod.inv_eq_of_mul_eq_one 5 2 3 (by decide)

def r21RowAffine (t : ℕ) (a : Letter) (x : ZMod (5 ^ (t + 1))) :
    ZMod (5 ^ (t + 1)) :=
  r21InvTwo t ^ bitClock a *
    ((3 : ZMod (5 ^ (t + 1))) ^ ternaryClock a * x + (offset a : ZMod (5 ^ (t + 1))))




theorem r21_wordMultiplier_eq_ratio (t : ℕ) (w : List Letter) :
    r21WordMultiplier t w =
      (3 : ZMod (5 ^ (t + 1))) ^ wordTernary w *
        ((2 : ZMod (5 ^ (t + 1))) ^ wordClock w)⁻¹ := by
  have hi := ZMod.inv_eq_of_mul_eq_one (5 ^ (t + 1))
    ((2 : ZMod (5 ^ (t + 1))) ^ wordClock w)
    (r21InvTwo t ^ wordClock w) (r21_two_pow_mul_invTwo t (wordClock w))
  unfold r21WordMultiplier
  rw [hi]
  exact mul_comm _ _

theorem r21_wordMultiplier_isUnit (t : ℕ) (w : List Letter) :
    IsUnit (r21WordMultiplier t w) := by
  have h3 : IsUnit (3 : ZMod (5 ^ (t + 1))) :=
    (ZMod.isUnit_iff_coprime 3 (5 ^ (t + 1))).2
      ((show Nat.Prime 5 by norm_num).coprime_pow_of_not_dvd
        (show ¬ 5 ∣ (3 : ℕ) by norm_num))
  have hi : IsUnit (r21InvTwo t) :=
    ⟨⟨r21InvTwo t, 2, by
        rw [mul_comm, r21_two_mul_invTwo],
      r21_two_mul_invTwo t⟩, rfl⟩
  exact (hi.pow (wordClock w)).mul (h3.pow (wordTernary w))

theorem r21_wordAffine_as_affine (t : ℕ) (w : List Letter)
    (x : ZMod (5 ^ (t + 1))) :
    r21WordAffine t w x =
      r21WordMultiplier t w * x + r21WordIntercept t w := by
  unfold r21WordAffine r21WordMultiplier r21WordIntercept
  ring

theorem r21_wordAffine_nil (t : ℕ) (x : ZMod (5 ^ (t + 1))) :
    r21WordAffine t [] x = x := by
  simp [r21WordAffine, wordClock, wordTernary, wordNumerator]

/-- The numerator recurrence gives composition in chronological order. -/
theorem r21_wordAffine_cons (t : ℕ) (a : Letter) (w : List Letter)
    (x : ZMod (5 ^ (t + 1))) :
    r21WordAffine t (a :: w) x = r21WordAffine t w (r21RowAffine t a x) := by
  simp only [r21WordAffine, r21RowAffine, wordClock, wordTernary, wordNumerator]
  push_cast
  simp only [pow_add]
  calc
    _ = r21InvTwo t ^ wordClock w *
        ((3 : ZMod (5 ^ (t + 1))) ^ wordTernary w *
          (r21InvTwo t ^ bitClock a *
            ((3 : ZMod (5 ^ (t + 1))) ^ ternaryClock a * x +
              (offset a : ZMod (5 ^ (t + 1))))) +
          ((2 : ZMod (5 ^ (t + 1))) ^ bitClock a * r21InvTwo t ^ bitClock a) *
            (wordNumerator w : ZMod (5 ^ (t + 1)))) := by ring
    _ = _ := by rw [r21_two_pow_mul_invTwo, one_mul]

/-- Both literal rows preserve x=4 modulo 5. -/
theorem r21_row_native (t : ℕ) (a : Letter) (x : ZMod (5 ^ (t + 1)))
    (hx : r21Reduce t x = 4) :
    r21Reduce t (r21RowAffine t a x) = 4 := by
  simp only [r21RowAffine, map_mul, map_pow, map_add, map_natCast, map_ofNat,
    r21_reduce_invTwo, hx]
  cases a <;> decide

theorem r21_word_native (t : ℕ) (w : List Letter) (x : ZMod (5 ^ (t + 1)))
    (hx : r21Reduce t x = 4) :
    r21Reduce t (r21WordAffine t w x) = 4 := by
  induction w generalizing x with
  | nil => rwa [r21_wordAffine_nil]
  | cons a w ih =>
      rw [r21_wordAffine_cons]
      exact ih (r21RowAffine t a x) (r21_row_native t a x hx)

/-- The affine reduction agrees with the actual guarded natural row. -/
theorem r21_rowAffine_step (t : ℕ) (a : Letter) (x : ℕ) (hg : Guard a x) :
    r21RowAffine t a (x : ZMod (5 ^ (t + 1))) =
      (step a x : ZMod (5 ^ (t + 1))) := by
  have he := congrArg (fun z : ℕ => (z : ZMod (5 ^ (t + 1))))
    (step_equation a x hg)
  push_cast at he
  unfold r21RowAffine
  rw [← he, ← mul_assoc, mul_comm (r21InvTwo t ^ bitClock a)
    ((2 : ZMod (5 ^ (t + 1))) ^ bitClock a),
    r21_two_pow_mul_invTwo, one_mul]

/-- Agreement with the chronological walk, on Follows. -/
theorem r21_wordAffine_walk (t : ℕ) (w : List Letter) (x : ℕ)
    (hw : Follows w x) :
    r21WordAffine t w (x : ZMod (5 ^ (t + 1))) =
      (walk w x : ZMod (5 ^ (t + 1))) := by
  induction w generalizing x with
  | nil => exact r21_wordAffine_nil t (x : ZMod (5 ^ (t + 1)))
  | cons a w ih =>
      change Guard a x ∧ Follows w (step a x) at hw
      rw [r21_wordAffine_cons, r21_rowAffine_step t a x hw.1]
      exact ih (step a x) hw.2


/-- Exact native return multiplicity. With k=t+1 this is
zero or 5^min(k-1,v5(a-1)), where a is the actual word multiplier. -/
theorem r21_word_native_return_count (t : ℕ) (w : List Letter) :
    Nat.card (r21NativeReturns t w) = 0 ∨
      Nat.card (r21NativeReturns t w) =
        5 ^ min t (r21Val5 (t + 1) (r21WordMultiplier t w - 1)) := by
  simpa only [r21NativeReturns, r21AffineFixed, r21_wordAffine_as_affine] using
    r21_affine_fixed_count t (r21WordMultiplier t w) (r21WordIntercept t w) 4


end

theorem wordNumerator_pos {w : List Letter} (hw : w ≠ []) :
    0 < wordNumerator w := by
  cases w with
  | nil => exact False.elim (hw rfl)
  | cons a w =>
      have ho : 0 < offset a := by
        cases a <;> norm_num [offset]
      have hp : 0 < (3 : ℕ) ^ wordTernary w := by positivity
      have hfirst : 0 < 3 ^ wordTernary w * offset a :=
        Nat.mul_pos hp ho
      change 0 < 3 ^ wordTernary w * offset a +
        2 ^ bitClock a * wordNumerator w
      omega

/-- Exact affine composition on every successful word, including the
empty word. No assumption of a return, a minimum, or distinct states. -/
theorem successful_word_equation {w : List Letter} {x : ℕ}
    (hs : Successful w x) :
    2 ^ wordClock w * walk w x =
      3 ^ wordTernary w * x + wordNumerator w := by
  induction w generalizing x with
  | nil =>
      simp [wordClock, wordTernary, wordNumerator, walk]
  | cons a w ih =>
      have htail := ih (x := step a x) (successful_tail hs)
      have hrow := step_equation a x hs.2.1
      simp only [wordClock, wordTernary, wordNumerator, walk, pow_add]
      calc
        (2 ^ bitClock a * 2 ^ wordClock w) * walk w (step a x) =
            2 ^ bitClock a * (2 ^ wordClock w * walk w (step a x)) := by
              ring
        _ = 2 ^ bitClock a *
              (3 ^ wordTernary w * step a x + wordNumerator w) :=
          congrArg (fun n : ℕ => 2 ^ bitClock a * n) htail
        _ = 3 ^ wordTernary w * (2 ^ bitClock a * step a x) +
              2 ^ bitClock a * wordNumerator w := by ring
        _ = (3 ^ ternaryClock a * 3 ^ wordTernary w) * x +
              (3 ^ wordTernary w * offset a +
                2 ^ bitClock a * wordNumerator w) := by
          rw [hrow]
          ring

/-- The positive cycle denominator and the exact natural-number
fixed-point equation. The subtraction is nontruncated because the
strict slope inequality is proved in the same theorem. -/
theorem strict_cycle_equation_nat {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (3 : ℕ) ^ wordTernary w < 2 ^ wordClock w ∧
      x * (2 ^ wordClock w - 3 ^ wordTernary w) =
        wordNumerator w := by
  have he := successful_word_equation hs
  rw [hc] at he
  have hN := wordNumerator_pos hw
  have hlt : (3 : ℕ) ^ wordTernary w < 2 ^ wordClock w := by
    by_contra hnot
    have hle : (2 : ℕ) ^ wordClock w ≤ 3 ^ wordTernary w :=
      le_of_not_gt hnot
    have hm : (2 : ℕ) ^ wordClock w * x ≤
        3 ^ wordTernary w * x :=
      Nat.mul_le_mul_right x hle
    omega
  have hsplit : (2 : ℕ) ^ wordClock w =
      3 ^ wordTernary w + (2 ^ wordClock w - 3 ^ wordTernary w) := by
    omega
  have hm := congrArg (fun n : ℕ => n * x) hsplit
  change (2 : ℕ) ^ wordClock w * x =
    (3 ^ wordTernary w + (2 ^ wordClock w - 3 ^ wordTernary w)) * x at hm
  rw [add_mul] at hm
  have hprod :
      (2 ^ wordClock w - 3 ^ wordTernary w) * x =
        wordNumerator w := by
    omega
  exact ⟨hlt, (mul_comm x _).trans hprod⟩

/-- Headline theorem: the exact cycle equation over the integers,
together with strict contraction of the homogeneous slope. -/
theorem strict_cycle_equation {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (3 : ℤ) ^ wordTernary w < 2 ^ wordClock w ∧
      (x : ℤ) * ((2 : ℤ) ^ wordClock w - (3 : ℤ) ^ wordTernary w) =
        (wordNumerator w : ℤ) := by
  obtain ⟨hlt, he⟩ := strict_cycle_equation_nat hw hs hc
  have hz := congrArg (fun n : ℕ => (n : ℤ)) he
  refine ⟨?_, ?_⟩
  · exact_mod_cast hlt
  · simpa only [Nat.cast_mul, Nat.cast_sub (le_of_lt hlt),
      Nat.cast_pow, Nat.cast_ofNat] using hz

/-- Arithmetic equivalence used for the reduced denominator.
The positivity hypothesis deliberately excludes the zero denominator. -/
theorem reduced_denominator_eq_one_iff_dvd {D N : ℕ}
    (hD : 0 < D) :
    D / Nat.gcd D N = 1 ↔ D ∣ N := by
  constructor
  · intro h
    have he : Nat.gcd D N * (D / Nat.gcd D N) = D :=
      Nat.mul_div_cancel_left' (Nat.gcd_dvd_left D N)
    rw [h, mul_one] at he
    simpa only [he] using (Nat.gcd_dvd_right D N)
  · intro h
    rw [Nat.gcd_eq_left h]
    exact Nat.div_self hD

/-- The original affine denominator divides the ordered word numerator
at every actual native integer cycle. -/
theorem strict_cycle_denominator_dvd {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (2 ^ wordClock w - 3 ^ wordTernary w) ∣ wordNumerator w := by
  have h := strict_cycle_equation_nat hw hs hc
  exact ⟨x, h.2.symm.trans (mul_comm x _)⟩

/-- The reduced denominator of the rational affine fixed point is one
for every actual native integer cycle. -/
theorem strict_cycle_reduced_denominator {x : ℕ} {w : List Letter}
    (hw : w ≠ []) (hs : Successful w x) (hc : walk w x = x) :
    (2 ^ wordClock w - 3 ^ wordTernary w) /
        Nat.gcd (2 ^ wordClock w - 3 ^ wordTernary w) (wordNumerator w) = 1 := by
  have hlt := (strict_cycle_equation_nat hw hs hc).1
  have hD : 0 < (2 : ℕ) ^ wordClock w - 3 ^ wordTernary w := by
    omega
  exact (reduced_denominator_eq_one_iff_dvd hD).2
    (strict_cycle_denominator_dvd hw hs hc)

/-- The arithmetic test is equivalent to reduced denominator one for
any contracting word, whether or not a cycle is known to exist. -/
theorem word_reduced_denominator_eq_one_iff_dvd (w : List Letter)
    (hlt : (3 : ℕ) ^ wordTernary w < 2 ^ wordClock w) :
    (2 ^ wordClock w - 3 ^ wordTernary w) /
        Nat.gcd (2 ^ wordClock w - 3 ^ wordTernary w) (wordNumerator w) = 1 ↔
      (2 ^ wordClock w - 3 ^ wordTernary w) ∣ wordNumerator w := by
  apply reduced_denominator_eq_one_iff_dvd
  omega


theorem strictPredecessor_pair_unique
    {a b : Letter} {x z y : ℕ}
    (hx : Native x ∧ Guard a x ∧ step a x = y)
    (hz : Native z ∧ Guard b z ∧ step b z = y) :
    a = b ∧ x = z := by
  exact guarded_step_predecessor_unique
    hx.2.1 hz.2.1 (hx.2.2.trans hz.2.2.symm)

theorem strictPredecessor_unique
    {a : Letter} {x z y : ℕ}
    (hx : Native x ∧ Guard a x ∧ step a x = y)
    (hz : Native z ∧ Guard a z ∧ step a z = y) :
    x = z := by
  exact (strictPredecessor_pair_unique hx hz).2

theorem strictPredecessor_iff_existsUnique (a : Letter) (y : ℕ) :
    StrictPredecessor a y ↔
      ∃! x : ℕ, Native x ∧ Guard a x ∧ step a x = y := by
  constructor
  · rintro ⟨x, hx, hg, hxy⟩
    refine ⟨x, ⟨hx, hg, hxy⟩, ?_⟩
    intro z hz
    exact strictPredecessor_unique hz ⟨hx, hg, hxy⟩
  · rintro ⟨x, ⟨hx, hg, hxy⟩, _⟩
    exact ⟨x, hx, hg, hxy⟩

/-- The strict `A`-images form one class modulo `10 * 3^7`. -/
theorem strictPredecessor_A_iff_residue (y : ℕ) :
    StrictPredecessor .A y ↔ y % 21870 = 11799 := by
  constructor
  · rintro ⟨x, hx, ⟨q, hq, hqodd⟩, hxy⟩
    have hs := step_eq_of_quotient .A x q hq
    have hyq : y = 27 * q := by
      calc
        y = step .A x := hxy.symm
        _ = quotientFactor .A * q := hs
        _ = 27 * q := by rfl
    change x % 10 = 9 at hx
    norm_num [bitClock] at hq
    have hqmod : q % 810 = 437 := by omega
    have hqdiv := Nat.mod_add_div q 810
    have hydiv := Nat.mod_add_div y 21870
    omega
  · intro hy
    let n : ℕ := y / 21870
    have hy' : y = 11799 + 21870 * n := by
      have hdiv := Nat.mod_add_div y 21870
      dsimp [n]
      omega
    let x : ℕ := 11049 + 20480 * n
    let q : ℕ := 437 + 810 * n
    have hx : Native x := by
      unfold Native
      dsimp [x]
      omega
    have hq : 81 * x + 7 = 2 ^ bitClock .A * q := by
      norm_num [x, q, bitClock]; omega
    have hqodd : q % 2 = 1 := by
      dsimp [q]
      omega
    have hg : Guard .A x := ⟨q, hq, hqodd⟩
    refine ⟨x, hx, hg, ?_⟩
    rw [step_eq_of_quotient .A x q hq]
    change 27 * q = y
    rw [hy']
    dsimp [q]
    omega

/-- The strict `B`-images form one class modulo `10 * 3^10`. -/
theorem strictPredecessor_B_iff_residue (y : ℕ) :
    StrictPredecessor .B y ↔ y % 590490 = 729 := by
  constructor
  · rintro ⟨x, hx, ⟨q, hq, hqodd⟩, hxy⟩
    have hs := step_eq_of_quotient .B x q hq
    have hyq : y = 729 * q := by
      calc
        y = step .B x := hxy.symm
        _ = quotientFactor .B * q := hs
        _ = 729 * q := by rfl
    change x % 10 = 9 at hx
    norm_num [bitClock] at hq
    have hqmod : q % 810 = 1 := by omega
    have hqdiv := Nat.mod_add_div q 810
    have hydiv := Nat.mod_add_div y 590490
    omega
  · intro hy
    let n : ℕ := y / 590490
    have hy' : y = 729 + 590490 * n := by
      have hdiv := Nat.mod_add_div y 590490
      dsimp [n]
      omega
    let x : ℕ := 809 + 655360 * n
    let q : ℕ := 1 + 810 * n
    have hx : Native x := by
      unfold Native
      dsimp [x]
      omega
    have hq : 81 * x + 7 = 2 ^ bitClock .B * q := by
      norm_num [x, q, bitClock]; omega
    have hqodd : q % 2 = 1 := by
      dsimp [q]
      omega
    have hg : Guard .B x := ⟨q, hq, hqodd⟩
    refine ⟨x, hx, hg, ?_⟩
    rw [step_eq_of_quotient .B x q hq]
    change 729 * q = y
    rw [hy']
    dsimp [q]
    omega

/-- Equivalent `A` criterion split into the native and ternary coordinates. -/
theorem strictPredecessor_A_iff_native_ternary (y : ℕ) :
    StrictPredecessor .A y ↔ Native y ∧ y % 2187 = 864 := by
  rw [strictPredecessor_A_iff_residue]
  unfold Native
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h10, h3⟩
    omega

/-- Equivalent `B` criterion split into the native and ternary coordinates. -/
theorem strictPredecessor_B_iff_native_ternary (y : ℕ) :
    StrictPredecessor .B y ↔ Native y ∧ y % 59049 = 729 := by
  rw [strictPredecessor_B_iff_residue]
  unfold Native
  constructor
  · intro h
    constructor <;> omega
  · rintro ⟨h10, h3⟩
    omega



theorem oneStepBackwardPeriod_eq :
    oneStepBackwardPeriod = 10 * 3 ^ 10 := by
  norm_num [oneStepBackwardPeriod]




theorem aBackwardResidues_card : aBackwardResidues.card = 27 := by
  simp [aBackwardResidues]

theorem a_residue_iff_period_mem (y : ℕ) :
    y % 21870 = 11799 ↔
      y % oneStepBackwardPeriod ∈ aBackwardResidues := by
  unfold oneStepBackwardPeriod
  constructor
  · intro hy
    let i : ℕ := (y / 21870) % 27
    have hi : i < 27 := by
      dsimp [i]
      exact Nat.mod_lt _ (by norm_num)
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    change 11799 + 21870 * i = y % 590490
    have h1 := Nat.mod_add_div y 21870
    have h2 := Nat.mod_add_div (y / 21870) 27
    have h3 := Nat.mod_add_div y 590490
    dsimp [i]
    omega
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨i, hi, heq⟩
    have hi' : i < 27 := Finset.mem_range.mp hi
    change 11799 + 21870 * i = y % 590490 at heq
    have h1 := Nat.mod_add_div y 21870
    have h2 := Nat.mod_add_div y 590490
    omega


theorem oneStepBackwardResidues_card :
    oneStepBackwardResidues.card = 28 := by
  have hnot : 729 ∉ aBackwardResidues := by
    intro h
    rcases Finset.mem_map.mp h with ⟨i, hi, heq⟩
    have hi' : i < 27 := Finset.mem_range.mp hi
    change 11799 + 21870 * i = 729 at heq
    omega
  calc
    oneStepBackwardResidues.card = aBackwardResidues.card + 1 := by
      unfold oneStepBackwardResidues
      exact Finset.card_insert_of_notMem hnot
    _ = 28 := by rw [aBackwardResidues_card]

theorem hasStrictPredecessor_iff_periodResidue (y : ℕ) :
    HasStrictPredecessor y ↔
      y % oneStepBackwardPeriod ∈ oneStepBackwardResidues := by
  constructor
  · rintro ⟨a, ha⟩
    simp only [oneStepBackwardResidues, Finset.mem_insert]
    cases a with
    | A =>
        exact Or.inr
          ((a_residue_iff_period_mem y).mp
            ((strictPredecessor_A_iff_residue y).mp ha))
    | B =>
        apply Or.inl
        simpa [oneStepBackwardPeriod] using
          ((strictPredecessor_B_iff_residue y).mp ha)
  · intro h
    have h' :
        y % oneStepBackwardPeriod = 729 ∨
          y % oneStepBackwardPeriod ∈ aBackwardResidues := by
      simpa only [oneStepBackwardResidues, Finset.mem_insert] using h
    rcases h' with hB | hA
    · refine ⟨.B, (strictPredecessor_B_iff_residue y).mpr ?_⟩
      simpa [oneStepBackwardPeriod] using hB
    · refine ⟨.A, (strictPredecessor_A_iff_residue y).mpr ?_⟩
      exact (a_residue_iff_period_mem y).mpr hA

theorem oneStepBackwardResidues_lt
    {r : ℕ} (hr : r ∈ oneStepBackwardResidues) :
    r < oneStepBackwardPeriod := by
  have hr' : r = 729 ∨ r ∈ aBackwardResidues := by
    simpa only [oneStepBackwardResidues, Finset.mem_insert] using hr
  rcases hr' with hrB | hrA
  · subst r
    norm_num [oneStepBackwardPeriod]
  · rcases Finset.mem_map.mp hrA with ⟨i, hi, heq⟩
    have hi' : i < 27 := Finset.mem_range.mp hi
    change 11799 + 21870 * i = r at heq
    unfold oneStepBackwardPeriod
    omega


theorem oneStepBackwardWindow_eq_residues :
    oneStepBackwardWindow = oneStepBackwardResidues := by
  apply Finset.ext
  intro y
  simp only [oneStepBackwardWindow, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hylt, hy⟩
    simpa [Nat.mod_eq_of_lt hylt] using hy
  · intro hy
    have hylt := oneStepBackwardResidues_lt hy
    refine ⟨hylt, ?_⟩
    simpa [Nat.mod_eq_of_lt hylt] using hy

theorem mem_oneStepBackwardWindow_iff {y : ℕ} :
    y ∈ oneStepBackwardWindow ↔
      y < oneStepBackwardPeriod ∧ HasStrictPredecessor y := by
  simp only [oneStepBackwardWindow, Finset.mem_filter, Finset.mem_range,
    hasStrictPredecessor_iff_periodResidue]

theorem oneStepBackwardWindow_card :
    oneStepBackwardWindow.card = 28 := by
  rw [oneStepBackwardWindow_eq_residues, oneStepBackwardResidues_card]




theorem backwardNativeResidues_spec {y : ℕ} :
    y ∈ backwardNativeResidues ↔
      y < oneStepBackwardPeriod ∧ Native y := by
  constructor
  · intro hy
    rcases Finset.mem_map.mp hy with ⟨i, hi, heq⟩
    have hi' : i < 59049 := Finset.mem_range.mp hi
    change 9 + 10 * i = y at heq
    constructor
    · unfold oneStepBackwardPeriod
      omega
    · unfold Native
      omega
  · rintro ⟨hylt, hyNative⟩
    let i : ℕ := y / 10
    have hi : i < 59049 := by
      dsimp [i]
      unfold oneStepBackwardPeriod at hylt
      omega
    apply Finset.mem_map.mpr
    refine ⟨i, Finset.mem_range.mpr hi, ?_⟩
    change 9 + 10 * i = y
    have hdiv := Nat.mod_add_div y 10
    dsimp [i]
    unfold Native at hyNative
    omega

theorem backwardNativeResidues_card :
    backwardNativeResidues.card = 59049 := by
  simp [backwardNativeResidues]

/-- Exact relative one-step density: `28 / 59049` inside the native section. -/
theorem oneStepBackward_density_counts :
    oneStepBackwardWindow.card = 28 ∧
      backwardNativeResidues.card = 59049 := by
  exact ⟨oneStepBackwardWindow_card, backwardNativeResidues_card⟩

theorem oneStepBackward_relative_density :
    oneStepBackwardWindow.card * 59049 =
      28 * backwardNativeResidues.card := by
  rw [oneStepBackwardWindow_card, backwardNativeResidues_card]

theorem repeated_word_clock_le
    {y y' H : ℕ} {u : List Letter}
    (hy : Successful u y) (hy' : Successful u y')
    (hne : y ≠ y') (hH : y ≤ H) (hH' : y' ≤ H) :
    10 * 2 ^ wordClock u ≤ H := by
  by_contra hle
  have hlt : H < 10 * 2 ^ wordClock u := Nat.lt_of_not_ge hle
  apply hne
  exact (successful_cylinder_modEq hy hy').eq_of_lt_of_lt
    (lt_of_le_of_lt hH hlt) (lt_of_le_of_lt hH' hlt)





/-- Exact reconstruction from the low part and high quotient. -/
theorem binarySplit_reconstruct (h x : ℕ) :
    binaryLowPart h x +
      (2 : ℤ) ^ h * binaryHighPart h x = (x : ℤ) := by
  dsimp [binaryLowPart, binaryHighPart]
  exact_mod_cast (Nat.mod_add_div x (2 ^ h))

theorem binaryLowPart_nonneg (h x : ℕ) :
    0 ≤ binaryLowPart h x := by
  dsimp [binaryLowPart]
  exact_mod_cast (Nat.zero_le (x % 2 ^ h))

theorem binaryLowPart_lt (h x : ℕ) :
    binaryLowPart h x < (2 : ℤ) ^ h := by
  dsimp [binaryLowPart]
  exact_mod_cast (Nat.mod_lt x (by positivity))

/-- One-step carry identity. The low-part discrepancy is exactly the
split size times the signed difference of the high-quotient contributions. -/
theorem binaryCarry_identity
    (k p h y y' c : ℕ)
    (hrow : 2 ^ k * y' = 3 ^ p * y + c) :
    (3 : ℤ) ^ p * binaryLowPart h y + (c : ℤ) =
      (2 : ℤ) ^ k * binaryLowPart h y' +
        (2 : ℤ) ^ h * binaryCarry k p h y y' := by
  have hy := binarySplit_reconstruct h y
  have hy' := binarySplit_reconstruct h y'
  have hrowZ :
      (2 : ℤ) ^ k * (y' : ℤ) =
        (3 : ℤ) ^ p * (y : ℤ) + (c : ℤ) := by
    exact_mod_cast hrow
  rw [← hy, ← hy'] at hrowZ
  dsimp [binaryCarry]
  linear_combination -hrowZ

/-- Bounded-carry invariant at an arbitrary split. The only scale
hypothesis is that the row offset is smaller than the split size. -/
theorem binaryCarry_bounds
    (k p h y y' c : ℕ)
    (hc : c < 2 ^ h)
    (hrow : 2 ^ k * y' = 3 ^ p * y + c) :
    -(2 : ℤ) ^ k < binaryCarry k p h y y' ∧
      binaryCarry k p h y y' < (3 : ℤ) ^ p + 1 := by
  have hHpos : 0 < (2 : ℤ) ^ h := by positivity
  have hApos : 0 < (2 : ℤ) ^ k := by positivity
  have hMpos : 0 < (3 : ℤ) ^ p := by positivity
  have hcZ : (c : ℤ) < (2 : ℤ) ^ h := by
    exact_mod_cast hc
  have hcNonneg : (0 : ℤ) ≤ (c : ℤ) := by positivity
  have hAloLt :
      (2 : ℤ) ^ k * binaryLowPart h y' <
        (2 : ℤ) ^ k * (2 : ℤ) ^ h :=
    mul_lt_mul_of_pos_left (binaryLowPart_lt h y') hApos
  have hMloLt :
      (3 : ℤ) ^ p * binaryLowPart h y <
        (3 : ℤ) ^ p * (2 : ℤ) ^ h :=
    mul_lt_mul_of_pos_left (binaryLowPart_lt h y) hMpos
  have hAloNonneg :
      0 ≤ (2 : ℤ) ^ k * binaryLowPart h y' :=
    mul_nonneg (le_of_lt hApos) (binaryLowPart_nonneg h y')
  have hMloNonneg :
      0 ≤ (3 : ℤ) ^ p * binaryLowPart h y :=
    mul_nonneg (le_of_lt hMpos) (binaryLowPart_nonneg h y)
  have hid := binaryCarry_identity k p h y y' c hrow
  constructor
  · by_contra hbad
    have hle : binaryCarry k p h y y' ≤ -(2 : ℤ) ^ k := by omega
    have hmul := mul_le_mul_of_nonneg_left hle hHpos.le
    nlinarith only [hid, hAloLt, hMloNonneg, hcNonneg, hmul]
  · by_contra hbad
    have hle : (3 : ℤ) ^ p + 1 ≤ binaryCarry k p h y y' := by omega
    have hmul := mul_le_mul_of_nonneg_left hle hHpos.le
    nlinarith only [hid, hMloLt, hAloNonneg, hcZ, hmul]

/-- Uniform integer carry interval for any row whose clocks satisfy
k ≤ 16, p ≤ 10, and whose offset fits below the split. -/
theorem binaryCarry_uniform_bounds
    (k p h y y' c : ℕ)
    (hk : k ≤ 16)
    (hp : p ≤ 10)
    (hc : c < 2 ^ h)
    (hrow : 2 ^ k * y' = 3 ^ p * y + c) :
    -(65535 : ℤ) ≤ binaryCarry k p h y y' ∧
      binaryCarry k p h y y' ≤ 59049 := by
  have h2n : 2 ^ k ≤ 65536 := by
    calc
      2 ^ k ≤ 2 ^ 16 := by gcongr; norm_num
      _ = 65536 := by norm_num
  have h3n : 3 ^ p ≤ 59049 := by
    calc
      3 ^ p ≤ 3 ^ 10 := by gcongr; norm_num
      _ = 59049 := by norm_num
  have h2z : (2 : ℤ) ^ k ≤ 65536 := by
    exact_mod_cast h2n
  have h3z : (3 : ℤ) ^ p ≤ 59049 := by
    exact_mod_cast h3n
  rcases binaryCarry_bounds k p h y y' c hc hrow with
    ⟨hlo, hhi⟩
  constructor <;> omega

/-- Every guarded strict row has a uniformly bounded binary carry at
every split of depth at least 13. In applications to the 16-bit
moving window, the split depth is at least 16. -/
theorem strictBinaryCarry_uniform_bounds
    (a : Letter) (x h : ℕ)
    (hg : Guard a x)
    (hh : 13 ≤ h) :
    -(65535 : ℤ) ≤
        binaryCarry (bitClock a) (ternaryClock a) h x (step a x) ∧
      binaryCarry (bitClock a) (ternaryClock a) h x (step a x) ≤
        59049 := by
  have hk : bitClock a ≤ 16 := by
    cases a <;> norm_num [bitClock]
  have hp : ternaryClock a ≤ 10 := by
    cases a <;> norm_num [ternaryClock]
  have hc : offset a < 2 ^ h := by
    have hc0 : offset a < 2 ^ 13 := by
      cases a <;> norm_num [offset]
    have hpow : 2 ^ 13 ≤ 2 ^ h := by
      gcongr; norm_num
    omega
  exact binaryCarry_uniform_bounds
    (bitClock a) (ternaryClock a) h x (step a x) (offset a)
    hk hp hc (step_equation a x hg)


/-- Local charge lemma for moving binary splits. The two zero windows
force the high-limb discrepancy to vanish. The offset is smaller
than the ternary multiplier, as it is for both strict letters. -/
theorem binaryZeroWindows_clean
    (k p h h' y y' c : ℕ)
    (hh : 16 ≤ h) (hh' : 16 ≤ h')
    (hclockLo : h ≤ k + h')
    (hclockHi : k + h' ≤ h + 16)
    (hM : (3 : ℕ) ^ p ≤ 2 ^ 16)
    (hc : c < 3 ^ p)
    (hw : binaryZeroWindow h y)
    (hw' : binaryZeroWindow h' y')
    (hrow : 2 ^ k * y' = 3 ^ p * y + c) :
    binaryCleanRow k p h h' y y' := by
  unfold binaryZeroWindow at hw hw'
  have hv : binaryLowPart h y < (2 : ℤ) ^ (h - 16) := by
    dsimp [binaryLowPart]
    exact_mod_cast hw
  have hv' : binaryLowPart h' y' < (2 : ℤ) ^ (h' - 16) := by
    dsimp [binaryLowPart]
    exact_mod_cast hw'
  have hMZ : (3 : ℤ) ^ p ≤ (2 : ℤ) ^ 16 := by
    exact_mod_cast hM
  have hcZ : (c : ℤ) < (3 : ℤ) ^ p := by
    exact_mod_cast hc
  have hHpos : 0 < (2 : ℤ) ^ h := by positivity
  have hMpos : 0 < (3 : ℤ) ^ p := by positivity
  have hApos : 0 < (2 : ℤ) ^ k := by positivity
  have hBnonneg : 0 ≤ (2 : ℤ) ^ (h - 16) := by positivity
  have hcNonneg : 0 ≤ (c : ℤ) := by positivity
  have hvSucc : binaryLowPart h y + 1 ≤ (2 : ℤ) ^ (h - 16) := by
    omega
  have hinput :
      (3 : ℤ) ^ p * binaryLowPart h y + (c : ℤ) < (2 : ℤ) ^ h := by
    calc
      _ < (3 : ℤ) ^ p * (binaryLowPart h y + 1) := by
        rw [mul_add, mul_one]
        omega
      _ ≤ (3 : ℤ) ^ p * (2 : ℤ) ^ (h - 16) :=
        mul_le_mul_of_nonneg_left hvSucc hMpos.le
      _ ≤ (2 : ℤ) ^ 16 * (2 : ℤ) ^ (h - 16) :=
        mul_le_mul_of_nonneg_right hMZ hBnonneg
      _ = (2 : ℤ) ^ h := by
        rw [← pow_add, show 16 + (h - 16) = h by omega]
  have he : k + (h' - 16) ≤ h := by omega
  have hpowN : (2 : ℕ) ^ (k + (h' - 16)) ≤ 2 ^ h := by
    gcongr; norm_num
  have hpowZ : (2 : ℤ) ^ (k + (h' - 16)) ≤ (2 : ℤ) ^ h := by
    exact_mod_cast hpowN
  have houtput :
      (2 : ℤ) ^ k * binaryLowPart h' y' < (2 : ℤ) ^ h := by
    calc
      _ < (2 : ℤ) ^ k * (2 : ℤ) ^ (h' - 16) :=
        mul_lt_mul_of_pos_left hv' hApos
      _ = (2 : ℤ) ^ (k + (h' - 16)) := (pow_add _ _ _).symm
      _ ≤ (2 : ℤ) ^ h := hpowZ
  have hinputNonneg :
      0 ≤ (3 : ℤ) ^ p * binaryLowPart h y + (c : ℤ) :=
    add_nonneg (mul_nonneg hMpos.le (binaryLowPart_nonneg h y)) hcNonneg
  have houtputNonneg :
      0 ≤ (2 : ℤ) ^ k * binaryLowPart h' y' :=
    mul_nonneg hApos.le (binaryLowPart_nonneg h' y')
  have hfactor :
      (2 : ℤ) ^ h * (2 : ℤ) ^ (k + h' - h) =
        (2 : ℤ) ^ k * (2 : ℤ) ^ h' := by
    calc
      _ = (2 : ℤ) ^ (h + (k + h' - h)) := (pow_add _ _ _).symm
      _ = (2 : ℤ) ^ (k + h') := by
        rw [show h + (k + h' - h) = k + h' by omega]
      _ = _ := pow_add _ _ _
  have hy := binarySplit_reconstruct h y
  have hy' := binarySplit_reconstruct h' y'
  have hrowZ :
      (2 : ℤ) ^ k * (y' : ℤ) =
        (3 : ℤ) ^ p * (y : ℤ) + (c : ℤ) := by
    exact_mod_cast hrow
  rw [← hy, ← hy'] at hrowZ
  let d : ℤ :=
    (2 : ℤ) ^ (k + h' - h) * binaryHighPart h' y' -
      (3 : ℤ) ^ p * binaryHighPart h y
  have hres :
      (2 : ℤ) ^ h * d =
        (3 : ℤ) ^ p * binaryLowPart h y + (c : ℤ) -
          (2 : ℤ) ^ k * binaryLowPart h' y' := by
    dsimp [d]
    rw [mul_sub, ← mul_assoc, hfactor]
    linear_combination hrowZ
  have hd : d = 0 := by
    by_contra hne
    by_cases hneg : d < 0
    · have hdle : d ≤ -1 := by omega
      have hmul := mul_le_mul_of_nonneg_left hdle hHpos.le
      nlinarith only [hres, hmul, houtput, hinputNonneg]
    · have hdge : 1 ≤ d := by omega
      have hmul := mul_le_mul_of_nonneg_left hdge hHpos.le
      nlinarith only [hres, hmul, hinput, houtputNonneg]
  unfold binaryCleanRow
  dsimp [d] at hd
  omega

/-- Strict-row specialization, allowing the two split depths to differ. -/
theorem strictBinaryClean_of_zeroWindows
    (a : Letter) (x h h' : ℕ)
    (hg : Guard a x)
    (hh : 16 ≤ h) (hh' : 16 ≤ h')
    (hclockLo : h ≤ bitClock a + h')
    (hclockHi : bitClock a + h' ≤ h + 16)
    (hw : binaryZeroWindow h x)
    (hw' : binaryZeroWindow h' (step a x)) :
    binaryCleanRow (bitClock a) (ternaryClock a) h h' x (step a x) := by
  have hM : (3 : ℕ) ^ ternaryClock a ≤ 2 ^ 16 := by
    cases a <;> norm_num [ternaryClock]
  have hc : offset a < 3 ^ ternaryClock a := by
    cases a <;> norm_num [offset, ternaryClock]
  exact binaryZeroWindows_clean
    (bitClock a) (ternaryClock a) h h' x (step a x) (offset a)
    hh hh' hclockLo hclockHi hM hc hw hw' (step_equation a x hg)


/-- At fixed upper-limb width, the split depth is monotone in the state. -/
theorem binaryTopSplit_le_of_le {r h h' x y : ℕ}
    (hx : binaryTopSplit r h x) (hy : binaryTopSplit r h' y)
    (hxy : x ≤ y) :
    h ≤ h' := by
  rcases hx with ⟨hxl, _⟩
  rcases hy with ⟨_, hyu⟩
  by_contra hbad
  have he : h' + r + 1 ≤ h + r := by omega
  have hp : (2 : ℕ) ^ (h' + r + 1) ≤ 2 ^ (h + r) := by
    gcongr; norm_num
  omega

/-- A factor less than two can increase the split depth by at most one. -/
theorem binaryTopSplit_le_of_lt_double {r h h' x y : ℕ}
    (hx : binaryTopSplit r h x) (hy : binaryTopSplit r h' y)
    (hxy : x < 2 * y) :
    h ≤ h' + 1 := by
  rcases hx with ⟨hxl, _⟩
  rcases hy with ⟨_, hyu⟩
  by_contra hbad
  have he : h' + r + 1 + 1 ≤ h + r := by omega
  have hp : (2 : ℕ) ^ (h' + r + 1 + 1) ≤ 2 ^ (h + r) := by
    gcongr; norm_num
  rw [pow_succ] at hp
  omega

/-- The actual moving top splits of a strict row have an effective
binary clock between eleven and sixteen, before natural subtraction. -/
theorem strictBinaryTopSplit_clock_bounds
    (a : Letter) (x r h h' : ℕ)
    (hg : Guard a x)
    (hx : binaryTopSplit r h x)
    (hy : binaryTopSplit r h' (step a x)) :
    h + 11 ≤ bitClock a + h' ∧ bitClock a + h' ≤ h + 16 := by
  have hx0 := guarded_input_lower_bound a x hg
  have he := step_equation a x hg
  have hratio : x < 2 * step a x ∧ step a x < 2 * x := by
    cases a <;> norm_num [bitClock, ternaryClock, offset] at he <;>
      constructor <;> omega
  have hnear := binaryTopSplit_le_of_lt_double hx hy hratio.1
  have hnear' := binaryTopSplit_le_of_lt_double hy hx hratio.2
  cases a with
  | A =>
      have hmono := binaryTopSplit_le_of_le hx hy
        (le_of_lt (r16_A_increases hg))
      simp only [bitClock]
      omega
  | B =>
      have hmono := binaryTopSplit_le_of_le hy hx
        (le_of_lt (r16_B_decreases hg))
      simp only [bitClock]
      omega

/-- Local charge at a fixed moving scale below the most significant
bit. Both sixteen-bit zero windows imply a clean strict row. -/
theorem strictBinaryClean_of_topZeroWindows
    (a : Letter) (x r h h' : ℕ)
    (hg : Guard a x)
    (hx : binaryTopSplit r h x)
    (hy : binaryTopSplit r h' (step a x))
    (hh : 16 ≤ h) (hh' : 16 ≤ h')
    (hw : binaryZeroWindow h x)
    (hw' : binaryZeroWindow h' (step a x)) :
    binaryCleanRow (bitClock a) (ternaryClock a) h h' x (step a x) := by
  have hc := strictBinaryTopSplit_clock_bounds a x r h h' hg hx hy
  exact strictBinaryClean_of_zeroWindows a x h h' hg hh hh'
    (by omega) hc.2 hw hw'

/-- Contrapositive charging form: every dirty row touches a nonzero
sixteen-bit window on at least one of its two incident cuts. -/
theorem strictBinaryDirty_has_nonzeroWindow
    (a : Letter) (x r h h' : ℕ)
    (hg : Guard a x)
    (hx : binaryTopSplit r h x)
    (hy : binaryTopSplit r h' (step a x))
    (hh : 16 ≤ h) (hh' : 16 ≤ h')
    (hd : ¬ binaryCleanRow (bitClock a) (ternaryClock a)
      h h' x (step a x)) :
    ¬ binaryZeroWindow h x ∨ ¬ binaryZeroWindow h' (step a x) := by
  by_cases hz : binaryZeroWindow h x
  · right
    intro hz'
    exact hd (strictBinaryClean_of_topZeroWindows a x r h h'
      hg hx hy hh hh' hz hz')
  · exact Or.inl hz

noncomputable section






/-- Upper-limb size bounds, directly from the defining top-split inequalities. -/
theorem binaryTopSplit_quotient_bounds {r h x : ℕ}
    (ht : binaryTopSplit r h x) :
    (2 : ℕ) ^ r ≤ x / 2 ^ h ∧ x / 2 ^ h < 2 ^ (r + 1) := by
  have hp : 0 < (2 : ℕ) ^ h := by positivity
  constructor
  · apply (Nat.le_div_iff_mul_le hp).2
    calc
      (2 : ℕ) ^ r * 2 ^ h = 2 ^ (h + r) := by
        rw [← pow_add, Nat.add_comm r h]
      _ ≤ x := ht.1
  · apply (Nat.div_lt_iff_lt_mul hp).2
    calc
      x < (2 : ℕ) ^ (h + r + 1) := ht.2
      _ = 2 ^ (r + 1) * 2 ^ h := by
        rw [← pow_add, show h + r + 1 = r + 1 + h by omega]

theorem binaryTopSplit_highPart_pos {r h x : ℕ}
    (ht : binaryTopSplit r h x) :
    0 < binaryHighPart h x := by
  have hp : 0 < (2 : ℕ) ^ r := by positivity
  have hq := lt_of_lt_of_le hp (binaryTopSplit_quotient_bounds ht).1
  unfold binaryHighPart
  exact_mod_cast hq

/-- Multiplication of arbitrary homogeneous binary/ternary rows.
No divisibility, boundedness, or guard hypothesis is needed here. -/
theorem binaryHomogeneousRun_transport
    (u : ℕ → ℤ) (e p : ℕ → ℕ) (n : ℕ)
    (hr : ∀ i < n,
      (2 : ℤ) ^ e i * u (i + 1) = (3 : ℤ) ^ p i * u i) :
    (2 : ℤ) ^ (∑ i ∈ Finset.range n, e i) * u n =
      (3 : ℤ) ^ (∑ i ∈ Finset.range n, p i) * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hprev := ih (fun i hi => hr i (by omega))
      have hlast := hr n (by omega)
      simp only [Finset.sum_range_succ, pow_add]
      calc
        _ = (2 : ℤ) ^ (∑ i ∈ Finset.range n, e i) *
            ((2 : ℤ) ^ e n * u (n + 1)) := by ring
        _ = (2 : ℤ) ^ (∑ i ∈ Finset.range n, e i) *
            ((3 : ℤ) ^ p n * u n) := by rw [hlast]
        _ = (3 : ℤ) ^ p n *
            ((2 : ℤ) ^ (∑ i ∈ Finset.range n, e i) * u n) := by ring
        _ = (3 : ℤ) ^ p n *
            ((3 : ℤ) ^ (∑ i ∈ Finset.range n, p i) * u 0) := by
              rw [hprev]
        _ = _ := by ring



theorem binaryCleanRun_transport
    (x : ℕ → ℕ) (a : ℕ → Letter) (h : ℕ → ℕ) (s n : ℕ)
    (hc : ∀ i < n, binaryCleanAt x a h (s + i)) :
    (2 : ℤ) ^ binaryCleanIntervalClock a h s n *
        binaryHighPart (h (s + n)) (x (s + n)) =
      (3 : ℤ) ^ binaryCleanIntervalTernary a s n *
        binaryHighPart (h s) (x s) := by
  have heq := binaryHomogeneousRun_transport
    (fun i => binaryHighPart (h (s + i)) (x (s + i)))
    (fun i => binaryMovingClock (a (s + i))
      (h (s + i)) (h (s + i + 1)))
    (fun i => ternaryClock (a (s + i))) n (by
      intro i hi
      have hr := hc i hi
      simpa only [binaryCleanAt, binaryCleanRow, binaryMovingClock,
        Nat.add_assoc] using hr)
  simpa only [binaryCleanIntervalClock, binaryCleanIntervalTernary,
    Nat.add_zero] using heq

/-- The exact accumulated clock is at least eleven times the row count. -/
theorem strictBinaryIntervalClock_lower
    {t r : ℕ} {x : ℕ → ℕ} {a : ℕ → Letter} {h : ℕ → ℕ}
    (hp : binaryStrictPath t x a)
    (ht : ∀ i ≤ t, binaryTopSplit r (h i) (x i))
    (s n : ℕ) (hsn : s + n ≤ t) :
    11 * n ≤ binaryCleanIntervalClock a h s n := by
  unfold binaryCleanIntervalClock
  calc
    11 * n = ∑ _i ∈ Finset.range n, (11 : ℕ) := by
      simp [Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hstep := hp (s + i) (by omega)
      have hy : binaryTopSplit r (h (s + i + 1))
          (step (a (s + i)) (x (s + i))) := by
        rw [← hstep.2]
        exact ht (s + i + 1) (by omega)
      have hb := strictBinaryTopSplit_clock_bounds
        (a (s + i)) (x (s + i)) r (h (s + i)) (h (s + i + 1))
        hstep.1 (ht (s + i) (by omega)) hy
      unfold binaryMovingClock
      omega

/-- Oddness of the ternary factor gives divisibility by the entire
accumulated binary clock, and hence by 2^(11*n). -/
theorem strictBinaryCleanRun_divisibility
    {t r : ℕ} {x : ℕ → ℕ} {a : ℕ → Letter} {h : ℕ → ℕ}
    (hp : binaryStrictPath t x a)
    (ht : ∀ i ≤ t, binaryTopSplit r (h i) (x i))
    (s n : ℕ) (hsn : s + n ≤ t)
    (hc : ∀ i < n, binaryCleanAt x a h (s + i)) :
    (2 : ℤ) ^ binaryCleanIntervalClock a h s n ∣
        binaryHighPart (h s) (x s) ∧
      (2 : ℤ) ^ (11 * n) ∣ binaryHighPart (h s) (x s) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hu := binaryTopSplit_highPart_pos (ht s (by omega))
  have hv := binaryTopSplit_highPart_pos (ht (s + n) hsn)
  have heq := binaryCleanRun_transport x a h s n hc
  have hval := valuation_of_transport (ne_of_gt hu) (ne_of_gt hv) heq
  have hclock := strictBinaryIntervalClock_lower hp ht s n hsn
  constructor
  · exact (padicValInt_dvd_iff (p := 2)
      (binaryCleanIntervalClock a h s n)
      (binaryHighPart (h s) (x s))).mpr (Or.inr (by omega))
  · exact (padicValInt_dvd_iff (p := 2) (11 * n)
      (binaryHighPart (h s) (x s))).mpr (Or.inr (by omega))

/-- A clean interval at scale r has at most floor(r/11) rows.
With one-based upper width R=r+1 this is J_2(R)=floor((R-1)/11). -/
theorem strictBinaryCleanRun_length_le
    {t r : ℕ} {x : ℕ → ℕ} {a : ℕ → Letter} {h : ℕ → ℕ}
    (hp : binaryStrictPath t x a)
    (ht : ∀ i ≤ t, binaryTopSplit r (h i) (x i))
    (s n : ℕ) (hsn : s + n ≤ t)
    (hc : ∀ i < n, binaryCleanAt x a h (s + i)) :
    n ≤ binaryCleanRunCap r := by
  have hs := ht s (by omega)
  have hd := (strictBinaryCleanRun_divisibility hp ht s n hsn hc).2
  have hlo := pow_two_le_of_dvd_pos (binaryTopSplit_highPart_pos hs) hd
  unfold binaryHighPart at hlo
  have hloN : (2 : ℕ) ^ (11 * n) ≤ x s / 2 ^ h s := by
    exact_mod_cast hlo
  have hhi := (binaryTopSplit_quotient_bounds hs).2
  have hn : 11 * n ≤ r := by
    by_contra hbad
    have he : r + 1 ≤ 11 * n := by omega
    have hpow : (2 : ℕ) ^ (r + 1) ≤ 2 ^ (11 * n) :=
      Nat.pow_le_pow_of_le (by norm_num) he
    omega
  unfold binaryCleanRunCap
  omega


theorem binaryIndicator_true {P : Prop} (h : P) :
    binaryIndicator P = 1 := by
  classical
  simp [binaryIndicator, h]

theorem binaryIndicator_false {P : Prop} (h : ¬ P) :
    binaryIndicator P = 0 := by
  classical
  simp [binaryIndicator, h]


/-- Any interval which is not entirely clean contains a dirty row. -/
theorem binaryDirty_block_one (P : ℕ → Prop) (s m : ℕ)
    (hn : ¬ (∀ i < m, P (s + i))) :
    1 ≤ ∑ i ∈ Finset.range m, binaryIndicator (¬ P (s + i)) := by
  classical
  by_contra hbad
  apply hn
  intro i hi
  by_contra hni
  have hval := binaryIndicator_true hni
  have hle : binaryIndicator (¬ P (s + i)) ≤
      ∑ j ∈ Finset.range m, binaryIndicator (¬ P (s + j)) :=
    Finset.single_le_sum (f := fun j => binaryIndicator (¬ P (s + j)))
      (fun j _ => Nat.zero_le (binaryIndicator (¬ P (s + j))))
      (Finset.mem_range.mpr hi)
  omega

/-- Disjoint consecutive blocks each contributing one dirty row. -/
theorem binaryDirty_blocks_lower (P : ℕ → Prop) (m q : ℕ)
    (hb : ∀ j < q,
      1 ≤ ∑ i ∈ Finset.range m, binaryIndicator (¬ P (j * m + i))) :
    q ≤ ∑ i ∈ Finset.range (q * m), binaryIndicator (¬ P i) := by
  induction q with
  | zero => simp
  | succ q ih =>
      have hprev := ih (fun j hj => hb j (by omega))
      have hlast := hb q (by omega)
      rw [Nat.succ_mul, Finset.sum_range_add]
      omega

/-- The exact finite-path floor bound at each valid scale. -/
theorem strictBinaryDirtyCount_lower
    {t r : ℕ} {x : ℕ → ℕ} {a : ℕ → Letter} {h : ℕ → ℕ}
    (hp : binaryStrictPath t x a)
    (ht : ∀ i ≤ t, binaryTopSplit r (h i) (x i)) :
    t / (binaryCleanRunCap r + 1) ≤ binaryDirtyCount t x a h := by
  classical
  let m := binaryCleanRunCap r + 1
  let q := t / m
  have hqm : q * m ≤ t := Nat.div_mul_le_self t m
  have hb : ∀ j < q, 1 ≤ ∑ i ∈ Finset.range m,
      binaryIndicator (¬ binaryCleanAt x a h (j * m + i)) := by
    intro j hj
    apply binaryDirty_block_one
    intro hc
    have hsn : j * m + m ≤ t := by
      calc
        j * m + m = (j + 1) * m := (Nat.succ_mul j m).symm
        _ ≤ q * m := Nat.mul_le_mul_right m (by omega)
        _ ≤ t := hqm
    have hlen := strictBinaryCleanRun_length_le hp ht
      (j * m) m hsn hc
    dsimp [m] at hlen
    omega
  have hblocks := binaryDirty_blocks_lower (binaryCleanAt x a h) m q hb
  have hsub : Finset.range (q * m) ⊆ Finset.range t := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hqm)
  change q ≤ binaryDirtyCount t x a h
  unfold binaryDirtyCount
  exact hblocks.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Nat.zero_le _))


theorem binaryDigitAt_shift (x s j : ℕ) :
    binaryDigitAt (x / 2 ^ s) j = binaryDigitAt x (s + j) := by
  unfold binaryDigitAt
  rw [Nat.div_div_eq_div_mul, ← pow_add]

theorem binaryDigitWeight_step (x : ℕ) :
    binaryDigitWeight x = x % 2 + binaryDigitWeight (x / 2) := by
  by_cases hx : x = 0
  · subst x
    simp [binaryDigitWeight]
  · unfold binaryDigitWeight
    simp only [Nat.digits_eq_cons_digits_div (by norm_num : 1 < 2) hx,
      List.sum_cons]

theorem binaryDigitSum_shift_one (N x : ℕ) :
    (∑ j ∈ Finset.range N, binaryDigitAt x (j + 1)) =
      ∑ j ∈ Finset.range N, binaryDigitAt (x / 2) j := by
  apply Finset.sum_congr rfl
  intro j _
  simpa only [pow_one, Nat.add_comm 1 j] using
    (binaryDigitAt_shift x 1 j).symm

/-- Padded low binary digit sums never exceed the actual digit weight. -/
theorem binaryDigitSum_le_weight (N x : ℕ) :
    (∑ j ∈ Finset.range N, binaryDigitAt x j) ≤ binaryDigitWeight x := by
  induction N generalizing x with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ', binaryDigitSum_shift_one,
        binaryDigitWeight_step x]
      have h0 : binaryDigitAt x 0 = x % 2 := by simp [binaryDigitAt]
      rw [h0]
      have htail := ih (x / 2)
      omega

/-- If the first N binary digits are zero, the remainder modulo 2^N is zero. -/
theorem binaryDigitSum_zero_mod (N x : ℕ)
    (hz : (∑ j ∈ Finset.range N, binaryDigitAt x j) = 0) :
    x % 2 ^ N = 0 := by
  induction N generalizing x with
  | zero => exact Nat.mod_one x
  | succ N ih =>
      rw [Finset.sum_range_succ', binaryDigitSum_shift_one] at hz
      have hbit : binaryDigitAt x 0 = 0 := by omega
      have h0 : x % 2 = 0 := by simpa [binaryDigitAt] using hbit
      have ht : (∑ j ∈ Finset.range N, binaryDigitAt (x / 2) j) = 0 := by
        omega
      have hm := ih (x / 2) ht
      rcases (Nat.dvd_of_mod_eq_zero hm) with ⟨z, hq⟩
      have hx := Nat.mod_add_div x 2
      rw [h0, zero_add] at hx
      apply Nat.dvd_iff_mod_eq_zero.mp
      refine ⟨z, ?_⟩
      calc
        x = 2 * (x / 2) := hx.symm
        _ = 2 * (2 ^ N * z) := by rw [hq]
        _ = 2 ^ (N + 1) * z := by rw [pow_succ]; ring

/-- A zero digit sum in the sixteen positions below the split implies
the original low-part zero-window condition. -/
theorem binaryZeroWindow_of_digitSum_zero (h x : ℕ)
    (hh : 16 ≤ h)
    (hz : (∑ j ∈ Finset.range 16, binaryDigitAt x (h - 16 + j)) = 0) :
    binaryZeroWindow h x := by
  let l := h - 16
  have hsum : (∑ j ∈ Finset.range 16, binaryDigitAt (x / 2 ^ l) j) =
      (∑ j ∈ Finset.range 16, binaryDigitAt x (l + j)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact binaryDigitAt_shift x l j
  have hz' : (∑ j ∈ Finset.range 16, binaryDigitAt (x / 2 ^ l) j) = 0 :=
    hsum.trans hz
  have hm := binaryDigitSum_zero_mod 16 (x / 2 ^ l) hz'
  rcases (Nat.dvd_of_mod_eq_zero hm) with ⟨q, hq⟩
  have hx := Nat.mod_add_div x (2 ^ l)
  have hlh : l + 16 = h := by dsimp [l]; omega
  rw [hq, ← mul_assoc, ← pow_add, hlh] at hx
  have hl : x % 2 ^ l < 2 ^ l := Nat.mod_lt _ (by positivity)
  have hp : (2 : ℕ) ^ l ≤ 2 ^ h :=
    Nat.pow_le_pow_of_le (by norm_num) (by omega)
  have hqr : x / 2 ^ h = q ∧ x % 2 ^ h = x % 2 ^ l :=
    (Nat.div_mod_unique (by positivity : 0 < (2 : ℕ) ^ h)).2
      ⟨hx, lt_of_lt_of_le hl hp⟩
  unfold binaryZeroWindow
  rw [hqr.2]
  exact hl

/-- A nonzero window is charged to its actual binary digit sum. -/
theorem binaryWindowIndicator_le_digitSum (h x : ℕ) (hh : 16 ≤ h) :
    binaryIndicator (¬ binaryZeroWindow h x) ≤
      ∑ j ∈ Finset.range 16, binaryDigitAt x (h - 16 + j) := by
  by_cases hz : binaryZeroWindow h x
  · rw [binaryIndicator_false (show ¬ ¬ binaryZeroWindow h x from
      fun hn => hn hz)]
    exact Nat.zero_le _
  · rw [binaryIndicator_true hz]
    by_contra hbad
    have hsum : (∑ j ∈ Finset.range 16,
        binaryDigitAt x (h - 16 + j)) = 0 := by omega
    exact hz (binaryZeroWindow_of_digitSum_zero h x hh hsum)

/-- The top exponent of a state is independent of the chosen scale. -/
theorem binaryTopSplit_exponent_eq {r r' h h' x : ℕ}
    (ht : binaryTopSplit r h x) (ht' : binaryTopSplit r' h' x) :
    h + r = h' + r' := by
  rcases ht with ⟨hl, hu⟩
  rcases ht' with ⟨hl', hu'⟩
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · have he : h + r + 1 ≤ h' + r' := by omega
    have hp : (2 : ℕ) ^ (h + r + 1) ≤ 2 ^ (h' + r') :=
      Nat.pow_le_pow_of_le (by norm_num) he
    omega
  · have he : h' + r' + 1 ≤ h + r := by omega
    have hp : (2 : ℕ) ^ (h' + r' + 1) ≤ 2 ^ (h + r) :=
      Nat.pow_le_pow_of_le (by norm_num) he
    omega

/-- For one cut and one fixed position within the sixteen-bit windows,
different valid scales charge different binary positions. -/
theorem binaryWindowPositionSum_le_weight (x R j : ℕ) (h : ℕ → ℕ)
    (ht : ∀ r < R, binaryTopSplit r (h r) x)
    (hh : ∀ r < R, 16 ≤ h r) :
    (∑ r ∈ Finset.range R, binaryDigitAt x (h r - 16 + j)) ≤
      binaryDigitWeight x := by
  let f : ℕ → ℕ := fun r => h r - 16 + j
  have hinj : Set.InjOn f (↑(Finset.range R) : Set ℕ) := by
    intro r hr s hs he
    have hr' : r < R := Finset.mem_range.mp (show r ∈ Finset.range R from hr)
    have hs' : s < R := Finset.mem_range.mp (show s ∈ Finset.range R from hs)
    have heq := binaryTopSplit_exponent_eq (ht r hr') (ht s hs')
    have hrd := hh r hr'
    have hsd := hh s hs'
    dsimp [f] at he
    omega
  let N := (∑ r ∈ Finset.range R, f r) + 1
  have hsub : (Finset.range R).image f ⊆ Finset.range N := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨r, hr, rfl⟩
    apply Finset.mem_range.mpr
    have hle : f r ≤ ∑ s ∈ Finset.range R, f s :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hr
    dsimp [N]
    omega
  change (∑ r ∈ Finset.range R, binaryDigitAt x (f r)) ≤ binaryDigitWeight x
  calc
    _ = ∑ k ∈ (Finset.range R).image f, binaryDigitAt x k :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑ k ∈ Finset.range N, binaryDigitAt x k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := binaryDigitSum_le_weight N x

/-- A single cut contributes at most sixteen window incidences per
nonzero binary digit, over all valid moving scales. -/
theorem binaryWindowIncidences_le_weight (x R : ℕ) (h : ℕ → ℕ)
    (ht : ∀ r < R, binaryTopSplit r (h r) x)
    (hh : ∀ r < R, 16 ≤ h r) :
    (∑ r ∈ Finset.range R, binaryIndicator (¬ binaryZeroWindow (h r) x)) ≤
      16 * binaryDigitWeight x := by
  calc
    _ ≤ ∑ r ∈ Finset.range R, ∑ j ∈ Finset.range 16,
        binaryDigitAt x (h r - 16 + j) := by
      apply Finset.sum_le_sum
      intro r hr
      exact binaryWindowIndicator_le_digitSum (h r) x (hh r (Finset.mem_range.mp hr))
    _ = ∑ j ∈ Finset.range 16, ∑ r ∈ Finset.range R,
        binaryDigitAt x (h r - 16 + j) := Finset.sum_comm
    _ ≤ ∑ _j ∈ Finset.range 16, binaryDigitWeight x := by
      apply Finset.sum_le_sum
      intro j _
      exact binaryWindowPositionSum_le_weight x R j h ht hh
    _ = _ := by simp

/-- One dirty row is charged to at least one of its incident windows. -/
theorem strictBinaryDirtyIndicator_le_windows
    {t r : ℕ} {x : ℕ → ℕ} {a : ℕ → Letter} {h : ℕ → ℕ}
    (hp : binaryStrictPath t x a)
    (ht : ∀ i ≤ t, binaryTopSplit r (h i) (x i))
    (hh : ∀ i ≤ t, 16 ≤ h i)
    (i : ℕ) (hi : i < t) :
    binaryIndicator (¬ binaryCleanAt x a h i) ≤
      binaryIndicator (¬ binaryZeroWindow (h i) (x i)) +
      binaryIndicator (¬ binaryZeroWindow (h (i + 1)) (x (i + 1))) := by
  classical
  by_cases hc : binaryCleanAt x a h i
  · rw [binaryIndicator_false (show ¬ ¬ binaryCleanAt x a h i from
      fun hn => hn hc)]
    exact Nat.zero_le _
  · rw [binaryIndicator_true hc]
    have hstep := hp i hi
    have hy : binaryTopSplit r (h (i + 1)) (step (a i) (x i)) := by
      rw [← hstep.2]
      exact ht (i + 1) (by omega)
    have hd : ¬ binaryCleanRow (bitClock (a i)) (ternaryClock (a i))
        (h i) (h (i + 1)) (x i) (step (a i) (x i)) := by
      rw [← hstep.2]
      exact hc
    have hor := strictBinaryDirty_has_nonzeroWindow
      (a i) (x i) r (h i) (h (i + 1)) hstep.1
      (ht i (by omega)) hy (hh i (by omega)) (hh (i + 1) (by omega)) hd
    rw [← hstep.2] at hor
    rcases hor with hz | hz
    · rw [binaryIndicator_true hz]
      omega
    · rw [binaryIndicator_true hz]
      omega

/-- Finite-path charging: each cut is incident to at most two rows, and
each nonzero digit to at most sixteen moving windows at that cut.
Here H r i is the split at scale r and cut i. -/
theorem strictBinaryFinitePath_dirty_charge
    (t R : ℕ) (x : ℕ → ℕ) (a : ℕ → Letter) (H : ℕ → ℕ → ℕ)
    (hp : binaryStrictPath t x a)
    (ht : ∀ r < R, ∀ i ≤ t, binaryTopSplit r (H r i) (x i))
    (hh : ∀ r < R, ∀ i ≤ t, 16 ≤ H r i) :
    (∑ r ∈ Finset.range R, binaryDirtyCount t x a (H r)) ≤
      32 * ∑ i ∈ Finset.range (t + 1), binaryDigitWeight (x i) := by
  let W : ℕ → ℕ → ℕ := fun r i =>
    binaryIndicator (¬ binaryZeroWindow (H r i) (x i))
  have hcut (i : ℕ) (hi : i ≤ t) :
      (∑ r ∈ Finset.range R, W r i) ≤ 16 * binaryDigitWeight (x i) :=
    binaryWindowIncidences_le_weight (x i) R (fun r => H r i)
      (fun r hr => ht r hr i hi) (fun r hr => hh r hr i hi)
  have hleft :
      (∑ i ∈ Finset.range t, 16 * binaryDigitWeight (x i)) ≤
        ∑ i ∈ Finset.range (t + 1), 16 * binaryDigitWeight (x i) := by
    rw [Finset.sum_range_succ]
    omega
  have hright :
      (∑ i ∈ Finset.range t, 16 * binaryDigitWeight (x (i + 1))) ≤
        ∑ i ∈ Finset.range (t + 1), 16 * binaryDigitWeight (x i) := by
    rw [Finset.sum_range_succ']
    omega
  have hfull :
      (∑ i ∈ Finset.range (t + 1), 16 * binaryDigitWeight (x i)) =
        16 * ∑ i ∈ Finset.range (t + 1), binaryDigitWeight (x i) := by
    rw [Finset.mul_sum]
  calc
    _ ≤ ∑ r ∈ Finset.range R, ∑ i ∈ Finset.range t,
        (W r i + W r (i + 1)) := by
      apply Finset.sum_le_sum
      intro r hr
      have hr' := Finset.mem_range.mp hr
      unfold binaryDirtyCount
      apply Finset.sum_le_sum
      intro i hi
      exact strictBinaryDirtyIndicator_le_windows hp (ht r hr') (hh r hr')
        i (Finset.mem_range.mp hi)
    _ = ∑ i ∈ Finset.range t, ∑ r ∈ Finset.range R,
        (W r i + W r (i + 1)) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range t,
        ((∑ r ∈ Finset.range R, W r i) +
          (∑ r ∈ Finset.range R, W r (i + 1))) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ Finset.range t,
        (16 * binaryDigitWeight (x i) +
          16 * binaryDigitWeight (x (i + 1))) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := Finset.mem_range.mp hi
      exact Nat.add_le_add (hcut i (by omega)) (hcut (i + 1) (by omega))
    _ = (∑ i ∈ Finset.range t, 16 * binaryDigitWeight (x i)) +
        (∑ i ∈ Finset.range t, 16 * binaryDigitWeight (x (i + 1))) :=
      Finset.sum_add_distrib
    _ ≤ _ := by omega

/-- The exact finite-path binary charging inequality in integral form.
Scale r has upper width r+1; the sum is over R valid scales. -/
theorem strictBinaryFinitePath_charging
    (t R : ℕ) (x : ℕ → ℕ) (a : ℕ → Letter) (H : ℕ → ℕ → ℕ)
    (hp : binaryStrictPath t x a)
    (ht : ∀ r < R, ∀ i ≤ t, binaryTopSplit r (H r i) (x i))
    (hh : ∀ r < R, ∀ i ≤ t, 16 ≤ H r i) :
    (∑ r ∈ Finset.range R, t / (binaryCleanRunCap r + 1)) ≤
      32 * ∑ i ∈ Finset.range (t + 1), binaryDigitWeight (x i) := by
  have hlo : (∑ r ∈ Finset.range R, t / (binaryCleanRunCap r + 1)) ≤
      ∑ r ∈ Finset.range R, binaryDirtyCount t x a (H r) := by
    apply Finset.sum_le_sum
    intro r hr
    exact strictBinaryDirtyCount_lower hp (ht r (Finset.mem_range.mp hr))
  exact hlo.trans (strictBinaryFinitePath_dirty_charge t R x a H hp ht hh)


end



theorem word_ternary_append (u v : List Letter) :
    wordTernary (u ++ v) = wordTernary u + wordTernary v := by
  induction u with
  | nil => simp [wordTernary]
  | cons a u ih =>
      simp only [List.cons_append, wordTernary, ih, Nat.add_assoc]

theorem word_numerator_append (u v : List Letter) :
    wordNumerator (u ++ v) =
      3 ^ wordTernary v * wordNumerator u +
        2 ^ wordClock u * wordNumerator v := by
  induction u with
  | nil => simp [wordNumerator, wordClock]
  | cons a u ih =>
      simp only [List.cons_append, wordNumerator, wordClock,
        word_ternary_append, ih, pow_add]
      ring

def weightedBlockNumerator (A B : ℕ) : List ℕ → ℕ
  | [] => 0
  | n :: ns => B ^ ns.length * n + A * weightedBlockNumerator A B ns

theorem blocks_ternary (bs : List (List Letter)) (V : ℕ)
    (h : ∀ b ∈ bs, wordTernary b = V) :
    wordTernary bs.flatten = V * bs.length := by
  induction bs with
  | nil => simp [wordTernary]
  | cons b bs ih =>
      have hb : wordTernary b = V := h b (by simp)
      have ht : wordTernary bs.flatten = V * bs.length :=
        ih (fun c hc => h c (by simp [hc]))
      rw [List.flatten_cons, word_ternary_append, hb, ht]
      simp only [List.length_cons, Nat.mul_succ]
      exact Nat.add_comm _ _

theorem block_numerator_formula (bs : List (List Letter)) (U V : ℕ)
    (h : ∀ b ∈ bs, wordClock b = U ∧ wordTernary b = V) :
    wordNumerator bs.flatten =
      weightedBlockNumerator (2 ^ U) (3 ^ V) (bs.map wordNumerator) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      have hb := h b (by simp)
      have ht : ∀ c ∈ bs, wordClock c = U ∧ wordTernary c = V :=
        fun c hc => h c (by simp [hc])
      have htailT : wordTernary bs.flatten = V * bs.length :=
        blocks_ternary bs V (fun c hc => (ht c hc).2)
      have hpow : 3 ^ (V * bs.length) = (3 ^ V) ^ bs.length := by
        rw [pow_mul]
      rw [List.flatten_cons, word_numerator_append]
      rw [htailT, hb.1, ih ht]
      simp only [List.map_cons, List.length_map, weightedBlockNumerator]
      rw [hpow]

theorem first_term_factor (a : Letter) (w : List Letter) :
    3 ^ wordTernary w * offset a =
      7 * 3 ^ (wordTernary (a :: w) - 4) := by
  cases a with
  | A =>
      change 3 ^ wordTernary w * 189 =
        7 * 3 ^ (7 + wordTernary w - 4)
      have he : 7 + wordTernary w - 4 = 3 + wordTernary w := by omega
      rw [he, pow_add]
      norm_num; ring
  | B =>
      change 3 ^ wordTernary w * 5103 =
        7 * 3 ^ (10 + wordTernary w - 4)
      have he : 10 + wordTernary w - 4 = 6 + wordTernary w := by omega
      rw [he, pow_add]
      norm_num; ring

theorem word_numerator_odd (a : Letter) (w : List Letter) :
    wordNumerator (a :: w) % 2 = 1 := by
  have hp : ∀ n : ℕ, 3 ^ n % 2 = 1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        rw [pow_succ, Nat.mul_mod, ih]
  have hfirst : (3 ^ wordTernary w * offset a) % 2 = 1 := by
    rw [Nat.mul_mod, hp]
    cases a <;> norm_num [offset]
  have hsecond : (2 ^ bitClock a * wordNumerator w) % 2 = 0 := by
    rw [Nat.mul_mod]
    cases a <;> norm_num [bitClock]
  change
    (3 ^ wordTernary w * offset a +
      2 ^ bitClock a * wordNumerator w) % 2 = 1
  rw [Nat.add_mod, hfirst, hsecond]

theorem exact_two_of_odd_factor (k : ℕ) (q : ℤ)
    (hq : q % 2 = 1) : ExactTwo ((2 : ℤ) ^ k * q) k := by
  constructor
  · exact ⟨q, rfl⟩
  · rintro ⟨j, hj⟩
    rw [pow_succ] at hj
    have hp : (2 : ℤ) ^ k ≠ 0 := by positivity
    have he : q = 2 * j := by
      apply mul_left_cancel₀ hp
      calc
        (2 : ℤ) ^ k * q = ((2 : ℤ) ^ k * 2) * j := hj
        _ = (2 : ℤ) ^ k * (2 * j) := by ring
    omega

theorem exact_two_shift (k l : ℕ) (z : ℤ)
    (h : ExactTwo z l) : ExactTwo ((2 : ℤ) ^ k * z) (k + l) := by
  rcases h.1 with ⟨q, hq⟩
  have ho : q % 2 = 1 := by
    by_contra hn
    apply h.2
    refine ⟨q / 2, ?_⟩
    have he : q = 2 * (q / 2) := by omega
    calc
      z = (2 : ℤ) ^ l * q := hq
      _ = (2 : ℤ) ^ l * (2 * (q / 2)) := by rw [← he]
      _ = (2 : ℤ) ^ (l + 1) * (q / 2) := by rw [pow_succ]; ring
  rw [hq, ← mul_assoc, ← pow_add]
  exact exact_two_of_odd_factor (k + l) q ho

theorem distinct_head_intercept_exact (u v : List Letter)
    (hk : wordClock (.A :: u) = wordClock (.B :: v))
    (hp : wordTernary (.A :: u) = wordTernary (.B :: v)) :
    ExactTwo
      (((wordNumerator (.B :: v) : ℕ) : ℤ) -
        ((wordNumerator (.A :: u) : ℕ) : ℤ)) 11 := by
  have hne : u ≠ [] := by
    intro he
    subst u
    simp [wordClock, bitClock] at hk; omega
  obtain ⟨a, w, rfl⟩ := List.exists_cons_of_ne_nil hne
  have ho := word_numerator_odd a w
  have hf := first_term_factor Letter.A (a :: w)
  have hg := first_term_factor Letter.B v
  rw [hp] at hf
  have hfirst :
      3 ^ wordTernary v * offset .B =
        3 ^ wordTernary (a :: w) * offset .A := by
    exact hg.trans hf.symm
  have hfirstZ :
      (3 : ℤ) ^ wordTernary v * (offset .B : ℤ) =
        (3 : ℤ) ^ wordTernary (a :: w) * (offset .A : ℤ) := by
    exact_mod_cast hfirst
  have he :
      ((wordNumerator (.B :: v) : ℕ) : ℤ) -
        ((wordNumerator (.A :: a :: w) : ℕ) : ℤ) =
        (2 : ℤ) ^ 11 *
          (32 * ((wordNumerator v : ℕ) : ℤ) -
            ((wordNumerator (a :: w) : ℕ) : ℤ)) := by
    simp only [wordNumerator]
    push_cast
    rw [hfirstZ]
    norm_num [bitClock]
    ring
  have hoZ :
      ((wordNumerator (a :: w) : ℕ) : ℤ) % 2 = 1 := by
    exact_mod_cast ho
  have hqodd :
      (32 * ((wordNumerator v : ℕ) : ℤ) -
        ((wordNumerator (a :: w) : ℕ) : ℤ)) % 2 = 1 := by
    omega
  rw [he]
  exact exact_two_of_odd_factor 11 _ hqodd

theorem exact_two_neg (z : ℤ) (k : ℕ) (h : ExactTwo z k) :
    ExactTwo (-z) k := by
  constructor
  · exact dvd_neg.mpr h.1
  · intro hd
    exact h.2 (dvd_neg.mp hd)

def commonPrefixClock : List Letter → List Letter → ℕ
  | a :: u, b :: v =>
      if a = b then bitClock a + commonPrefixClock u v else 0
  | _, _ => 0

theorem literal_block_intercept_exact (u v : List Letter)
    (hk : wordClock u = wordClock v)
    (hp : wordTernary u = wordTernary v)
    (hne : u ≠ v) :
    ExactTwo
      (((wordNumerator v : ℕ) : ℤ) -
        ((wordNumerator u : ℕ) : ℤ))
      (commonPrefixClock u v + 11) := by
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => exact False.elim (hne rfl)
      | cons b v =>
          cases b <;> simp [wordClock, bitClock] at hk <;> omega
  | cons a u ih =>
      cases v with
      | nil =>
          cases a <;> simp [wordClock, bitClock] at hk
      | cons b v =>
          by_cases hab : a = b
          · subst b
            have hk' : wordClock u = wordClock v := by
              simp only [wordClock] at hk
              omega
            have hp' : wordTernary u = wordTernary v := by
              simp only [wordTernary] at hp
              omega
            have hn : u ≠ v := by
              intro h
              apply hne
              exact congrArg (List.cons a) h
            have hs := exact_two_shift (bitClock a)
              (commonPrefixClock u v + 11)
              (((wordNumerator v : ℕ) : ℤ) -
                ((wordNumerator u : ℕ) : ℤ))
              (ih v hk' hp' hn)
            have he :
                ((wordNumerator (a :: v) : ℕ) : ℤ) -
                  ((wordNumerator (a :: u) : ℕ) : ℤ) =
                (2 : ℤ) ^ bitClock a *
                  (((wordNumerator v : ℕ) : ℤ) -
                    ((wordNumerator u : ℕ) : ℤ)) := by
              simp only [wordNumerator]
              push_cast
              rw [hp']
              ring
            rw [he]
            simpa [commonPrefixClock, Nat.add_assoc] using hs
          · cases a <;> cases b
            · exact False.elim (hab rfl)
            · simpa [commonPrefixClock] using
                distinct_head_intercept_exact u v hk hp
            · have ht := exact_two_neg _ _
                (distinct_head_intercept_exact v u hk.symm hp.symm)
              rw [neg_sub] at ht
              simpa [commonPrefixClock] using ht
            · exact False.elim (hab rfl)

theorem literal_block_intercept_injective (u v : List Letter)
    (hk : wordClock u = wordClock v)
    (hp : wordTernary u = wordTernary v)
    (hn : ((wordNumerator u : ℕ) : ℤ) =
      ((wordNumerator v : ℕ) : ℤ)) : u = v := by
  by_contra hneq
  have he := literal_block_intercept_exact u v hk hp hneq
  rw [hn, sub_self] at he
  exact he.2 (dvd_zero _)



/-- Exact affine spacing at every prefix of a common successful word.
    The prefix is supplied as an explicit suffix decomposition. -/
theorem repeated_word_spacing_lattice
    {u v : List Letter} {y y' : ℕ}
    (hy : Successful u y) (hy' : Successful u y')
    (hprefix : ∃ s : List Letter, u = v ++ s) :
    (2 : ℤ) ^ wordClock v *
        ((walk v y : ℤ) - (walk v y' : ℤ)) =
      (3 : ℤ) ^ wordTernary v * ((y : ℤ) - (y' : ℤ)) ∧
    ((10 * 2 ^ (wordClock u - wordClock v) : ℕ) : ℤ) ∣
      ((walk v y : ℤ) - (walk v y' : ℤ)) := by
  rcases hprefix with ⟨s, rfl⟩
  have hv : Successful v y := successful_prefix hy
  have hv' : Successful v y' := successful_prefix hy'
  have h1 :
      (2 : ℤ) ^ wordClock v * (walk v y : ℤ) =
        (3 : ℤ) ^ wordTernary v * (y : ℤ) +
          (wordNumerator v : ℤ) := by
    exact_mod_cast successful_word_equation hv
  have h2 :
      (2 : ℤ) ^ wordClock v * (walk v y' : ℤ) =
        (3 : ℤ) ^ wordTernary v * (y' : ℤ) +
          (wordNumerator v : ℤ) := by
    exact_mod_cast successful_word_equation hv'
  have hEq :
      (2 : ℤ) ^ wordClock v *
          ((walk v y : ℤ) - (walk v y' : ℤ)) =
        (3 : ℤ) ^ wordTernary v * ((y : ℤ) - (y' : ℤ)) := by
    calc
      (2 : ℤ) ^ wordClock v *
          ((walk v y : ℤ) - (walk v y' : ℤ)) =
        (2 : ℤ) ^ wordClock v * (walk v y : ℤ) -
          (2 : ℤ) ^ wordClock v * (walk v y' : ℤ) := by ring
      _ = ((3 : ℤ) ^ wordTernary v * (y : ℤ) +
            (wordNumerator v : ℤ)) -
          ((3 : ℤ) ^ wordTernary v * (y' : ℤ) +
            (wordNumerator v : ℤ)) := by rw [h1, h2]
      _ = (3 : ℤ) ^ wordTernary v * ((y : ℤ) - (y' : ℤ)) := by ring
  have hclock :
      wordClock (v ++ s) = wordClock v + wordClock s :=
    wordClock_append v s
  have hpowclock :
      (2 : ℤ) ^ wordClock (v ++ s) =
        (2 : ℤ) ^ wordClock v * (2 : ℤ) ^ wordClock s := by
    rw [hclock, pow_add]
  have hstart :
      ((10 * 2 ^ wordClock (v ++ s) : ℕ) : ℤ) ∣
        (y : ℤ) - (y' : ℤ) := by
    exact (successful_cylinder_modEq hy hy').symm.dvd
  rcases hstart with ⟨q, hq⟩
  have hq' :
      (y : ℤ) - (y' : ℤ) =
        (10 : ℤ) * (2 : ℤ) ^ wordClock (v ++ s) * q := by
    rw [hq]
    push_cast
    ring
  have hprod :
      (2 : ℤ) ^ wordClock v *
          ((walk v y : ℤ) - (walk v y' : ℤ)) =
        (2 : ℤ) ^ wordClock v *
          ((10 : ℤ) * (2 : ℤ) ^ wordClock s *
            ((3 : ℤ) ^ wordTernary v * q)) := by
    calc
      (2 : ℤ) ^ wordClock v *
          ((walk v y : ℤ) - (walk v y' : ℤ)) =
        (3 : ℤ) ^ wordTernary v * ((y : ℤ) - (y' : ℤ)) := hEq
      _ = (3 : ℤ) ^ wordTernary v *
            ((10 : ℤ) * (2 : ℤ) ^ wordClock (v ++ s) * q) := by
          rw [hq']
      _ = (2 : ℤ) ^ wordClock v *
            ((10 : ℤ) * (2 : ℤ) ^ wordClock s *
              ((3 : ℤ) ^ wordTernary v * q)) := by
          rw [hpowclock]
          ring
  have hcancel :
      (walk v y : ℤ) - (walk v y' : ℤ) =
        (10 : ℤ) * (2 : ℤ) ^ wordClock s *
          ((3 : ℤ) ^ wordTernary v * q) := by
    exact mul_left_cancel₀
      (pow_ne_zero _ (by norm_num : (2 : ℤ) ≠ 0)) hprod
  have hdvd :
      (10 : ℤ) * (2 : ℤ) ^ wordClock s ∣
        ((walk v y : ℤ) - (walk v y' : ℤ)) := by
    refine ⟨(3 : ℤ) ^ wordTernary v * q, ?_⟩
    exact hcancel
  have hrem :
      wordClock (v ++ s) - wordClock v = wordClock s := by
    rw [hclock]
    omega
  have hcast :
      ((10 * 2 ^ (wordClock (v ++ s) - wordClock v) : ℕ) : ℤ) =
        (10 : ℤ) * (2 : ℤ) ^ wordClock s := by
    rw [hrem]
    norm_cast
  refine ⟨hEq, ?_⟩
  rw [hcast]
  exact hdvd


end StrictBoundedRuns

open StrictBoundedRuns in
theorem solution
    {u v : List Letter} {y y' : ℕ}
    (hy : Successful u y) (hy' : Successful u y')
    (hprefix : ∃ s : List Letter, u = v ++ s) :
    (2 : ℤ) ^ wordClock v *
        ((walk v y : ℤ) - (walk v y' : ℤ)) =
      (3 : ℤ) ^ wordTernary v * ((y : ℤ) - (y' : ℤ)) ∧
    ((10 * 2 ^ (wordClock u - wordClock v) : ℕ) : ℤ) ∣
      ((walk v y : ℤ) - (walk v y' : ℤ)) := by
  exact StrictBoundedRuns.repeated_word_spacing_lattice hy hy' hprefix

end
