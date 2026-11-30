-- Prove2me | Definitions.hex_85.hex_08.Def_EvenCycleListing723_RAM_Plumb3
-- name    : EvenCycleListing723_RAM_Plumb3
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:18:19.447628+00:00
-- url     : https://prove2.me/theorems/85088044-b45c-4ae7-b5f9-4e9a5cd0ef96
-- title:
--   Word-RAM plumbing III: correctness of the copy loop
-- statement:
--   Step lemmas for the word RAM and the proof that the copy loop moves $N$ words from stride-$S$ cells to cells $-1,\dots,-N$ in $8N+3$ steps.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_53.hex_b5.Def_EvenCycleListing723_RAM_Plumb2

set_option autoImplicit false

namespace ECL
open EndStatement


section steps
variable {W : ℕ} {Q : List Instr} {t pc : ℕ} {m : ℤ → BitVec W}
theorem ex_one {i : ℤ} (h : Q.getD pc .reject = .one i) :
    exec Q (t+1) pc m = exec Q t (pc+1) (fun x => if x = i then 1 else m x) := by
  simp only [exec, h]
theorem ex_add {i j k : ℤ} (h : Q.getD pc .reject = .add i j k) :
    exec Q (t+1) pc m = exec Q t (pc+1) (fun x => if x = i then m j + m k else m x) := by
  simp only [exec, h]
theorem ex_sub {i j k : ℤ} (h : Q.getD pc .reject = .sub i j k) :
    exec Q (t+1) pc m = exec Q t (pc+1) (fun x => if x = i then m j - m k else m x) := by
  simp only [exec, h]
theorem ex_load {i j : ℤ} (h : Q.getD pc .reject = .load i j) :
    exec Q (t+1) pc m = exec Q t (pc+1) (fun x => if x = i then m (m j).toInt else m x) := by
  simp only [exec, h]
theorem ex_store {i j : ℤ} (h : Q.getD pc .reject = .store i j) :
    exec Q (t+1) pc m = exec Q t (pc+1) (fun x => if x = (m i).toInt then m j else m x) := by
  simp only [exec, h]
theorem ex_bltz_t {i : ℤ} {l : ℕ} (h : Q.getD pc .reject = .bltz i l) (hn : (m i).toInt < 0) :
    exec Q (t+1) pc m = exec Q t l m := by
  simp only [exec, h, if_pos hn]
theorem ex_bltz_f {i : ℤ} {l : ℕ} (h : Q.getD pc .reject = .bltz i l) (hn : ¬ (m i).toInt < 0) :
    exec Q (t+1) pc m = exec Q t (pc+1) m := by
  simp only [exec, h, if_neg hn]
theorem ex_accept (h : Q.getD pc .reject = .accept) :
    exec Q (t+1) pc m = some (true, m) := by
  simp only [exec, h]
end steps

section steps2
variable {W : ℕ} {Q : List Instr} {t pc : ℕ} {m : ℤ → BitVec W}
theorem sx_upd {i : ℤ} {v : BitVec W} :
    (fun x => if x = i then v else m x) i = v ∧ ∀ x, x ≠ i → (fun x => if x = i then v else m x) x = m x :=
  ⟨by simp, fun x hx => by simp [hx]⟩
end steps2

section copy
variable {W : ℕ} (P : List Instr)

local notation "PF" => P ++ copyCode P.length

theorem at_copy (i : ℕ) (hi : i < 15) :
    (PF).getD (P.length + i) .reject = (copyCode P.length)[i]'(by simp [copyCode]; omega) :=
  getD_copy' P i hi

/-- Loop invariant of the copy loop. -/
structure CopyInv (m mj : ℤ → BitVec W) (B N S j : ℕ) : Prop where
  r2 : mj 2 = wd W S
  r3 : mj 3 = wd W 1
  r5 : mj 5 = wd W (-1)
  r6 : mj 6 = wd W (B + S * j)
  r7 : mj 7 = wd W ((N : ℤ) - j)
  r8 : mj 8 = wd W (-1 - j)
  hi : ∀ a : ℤ, 10 ≤ a → mj a = m a
  done : ∀ i : ℕ, i < j → mj (-((i : ℤ) + 1)) = m (B + S * i)

theorem copy_loop (m : ℤ → BitVec W) (B N S : ℕ) (hB : 10 ≤ B)
    (hR : ∀ v : ℤ, -((N : ℤ) + 2) ≤ v → v ≤ B + S * N + N + 1 → InR W v) :
    ∀ r j (mj : ℤ → BitVec W), j + r = N → CopyInv m mj B N S j →
      ∃ mf, exec (PF) (8 * r + 3) (P.length + 6) mj = some (true, mf) ∧
        ∀ i : ℕ, i < N → mf (-((i : ℤ) + 1)) = m (B + S * i) := by
  have hSN : 0 ≤ (S : ℤ) * N := by positivity
  intro r
  induction r with
  | zero =>
    intro j mj hj I
    have e6 : (PF).getD (P.length + 6) .reject = .sub 9 7 3 := by rw [getD_copy]; rfl
    have e7 : (PF).getD (P.length + 7) .reject = .bltz 9 (P.length + 14) := by rw [getD_copy]; rfl
    have e14 : (PF).getD (P.length + 14) .reject = .accept := by rw [getD_copy]; rfl
    refine ⟨fun x => if x = 9 then mj 7 - mj 3 else mj x, ?_, ?_⟩
    · rw [show 8 * 0 + 3 = ((0 + 1) + 1) + 1 by rfl, ex_sub e6]
      rw [show P.length + 6 + 1 = P.length + 7 by omega, ex_bltz_t e7, ex_accept e14]
      simp only [I.r7, I.r3, wd_sub, ite_true]
      rw [toInt_wd (hR _ (by omega) (by omega))]
      omega
    · intro i hi
      simp only
      rw [if_neg (by omega)]
      exact I.done i (by omega)
  | succ r ih =>
    intro j mj hj I
    have e6 : (PF).getD (P.length + 6) .reject = .sub 9 7 3 := by rw [getD_copy]; rfl
    have e7 : (PF).getD (P.length + 7) .reject = .bltz 9 (P.length + 14) := by rw [getD_copy]; rfl
    have e8 : (PF).getD (P.length + 8) .reject = .load 9 6 := by rw [getD_copy]; rfl
    have e9 : (PF).getD (P.length + 9) .reject = .store 8 9 := by rw [getD_copy]; rfl
    have e10 : (PF).getD (P.length + 10) .reject = .add 6 6 2 := by rw [getD_copy]; rfl
    have e11 : (PF).getD (P.length + 11) .reject = .sub 8 8 3 := by rw [getD_copy]; rfl
    have e12 : (PF).getD (P.length + 12) .reject = .sub 7 7 3 := by rw [getD_copy]; rfl
    have e13 : (PF).getD (P.length + 13) .reject = .bltz 5 (P.length + 6) := by rw [getD_copy]; rfl
    have hN : (N : ℤ) - j = r + 1 := by omega
    have hSj : (S : ℤ) * j ≤ S * N := by exact_mod_cast Nat.mul_le_mul_left S (by omega)
    have hSj0 : 0 ≤ (S : ℤ) * j := by positivity
    have h6 : (mj 6).toInt = (B : ℤ) + S * j := by
      rw [I.r6]; exact toInt_wd (hR _ (by omega) (by omega))
    have h8 : (mj 8).toInt = -1 - (j : ℤ) := by rw [I.r8]; exact toInt_wd (hR _ (by omega) (by omega))
    rw [show 8 * (r + 1) + 3 = (8 * r + 3) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by ring]
    rw [ex_sub e6, show P.length + 6 + 1 = P.length + 7 by omega]
    set m1 := (fun x => if x = (9:ℤ) then mj 7 - mj 3 else mj x) with hm1
    obtain ⟨a1, b1⟩ := @sx_upd W mj 9 (mj 7 - mj 3)
    rw [← hm1] at a1 b1
    have h19 : (m1 9).toInt = (r : ℤ) := by
      rw [a1, I.r7, I.r3, wd_sub, toInt_wd (hR _ (by omega) (by omega))]; omega
    rw [ex_bltz_f e7 (by rw [h19]; omega), show P.length + 7 + 1 = P.length + 8 by omega, ex_load e8,
      show P.length + 8 + 1 = P.length + 9 by omega]
    set m2 := (fun x => if x = (9:ℤ) then m1 (m1 6).toInt else m1 x) with hm2
    obtain ⟨a2, b2⟩ := @sx_upd W m1 9 (m1 (m1 6).toInt)
    rw [← hm2] at a2 b2
    have h29 : m2 9 = m (B + S * j) := by
      rw [a2, b1 6 (by omega), h6, b1 _ (by omega)]; exact I.hi _ (by omega)
    have h28 : (m2 8).toInt = -1 - (j : ℤ) := by rw [b2 8 (by omega), b1 8 (by omega), h8]
    rw [ex_store e9, show P.length + 9 + 1 = P.length + 10 by omega, h28]
    set m3 := (fun x => if x = (-1 - (j:ℤ)) then m2 9 else m2 x) with hm3
    obtain ⟨a3, b3⟩ := @sx_upd W m2 (-1 - (j:ℤ)) (m2 9)
    rw [← hm3] at a3 b3
    rw [ex_add e10, show P.length + 10 + 1 = P.length + 11 by omega]
    set m4 := (fun x => if x = (6:ℤ) then m3 6 + m3 2 else m3 x) with hm4
    obtain ⟨a4, b4⟩ := @sx_upd W m3 6 (m3 6 + m3 2)
    rw [← hm4] at a4 b4
    rw [ex_sub e11, show P.length + 11 + 1 = P.length + 12 by omega]
    set m5 := (fun x => if x = (8:ℤ) then m4 8 - m4 3 else m4 x) with hm5
    obtain ⟨a5, b5⟩ := @sx_upd W m4 8 (m4 8 - m4 3)
    rw [← hm5] at a5 b5
    rw [ex_sub e12, show P.length + 12 + 1 = P.length + 13 by omega]
    set m6 := (fun x => if x = (7:ℤ) then m5 7 - m5 3 else m5 x) with hm6
    obtain ⟨a6, b6⟩ := @sx_upd W m5 7 (m5 7 - m5 3)
    rw [← hm6] at a6 b6
    have r5 : m6 5 = wd W (-1) := by
      rw [b6 5 (by omega), b5 5 (by omega), b4 5 (by omega), b3 5 (by omega), b2 5 (by omega),
        b1 5 (by omega), I.r5]
    rw [ex_bltz_t e13 (by rw [r5, toInt_wd (hR _ (by omega) (by omega))]; omega)]
    apply ih (j + 1) _ (by omega)
    have m3_3 : m3 3 = wd W 1 := by
      rw [b3 3 (by omega), b2 3 (by omega), b1 3 (by omega), I.r3]
    have m3_2 : m3 2 = wd W S := by
      rw [b3 2 (by omega), b2 2 (by omega), b1 2 (by omega), I.r2]
    constructor
    · rw [b6 2 (by omega), b5 2 (by omega), b4 2 (by omega), m3_2]
    · rw [b6 3 (by omega), b5 3 (by omega), b4 3 (by omega), m3_3]
    · exact r5
    · rw [b6 6 (by omega), b5 6 (by omega), a4, m3_2, b3 6 (by omega), b2 6 (by omega),
        b1 6 (by omega), I.r6, wd_add]; push_cast; ring_nf
    · rw [a6, b5 7 (by omega), b4 7 (by omega), b3 7 (by omega), b2 7 (by omega), b1 7 (by omega),
        b5 3 (by omega), b4 3 (by omega), m3_3, I.r7, wd_sub]; push_cast; ring_nf
    · rw [b6 8 (by omega), a5, b4 8 (by omega), b4 3 (by omega), m3_3, b3 8 (by omega), b2 8 (by omega),
        b1 8 (by omega), I.r8, wd_sub]; push_cast; ring_nf
    · intro a ha
      rw [b6 a (by omega), b5 a (by omega), b4 a (by omega), b3 a (by omega), b2 a (by omega),
        b1 a (by omega)]
      exact I.hi a ha
    · intro i hi
      rw [b6 _ (by omega), b5 _ (by omega), b4 _ (by omega)]
      by_cases hij : i = j
      · subst hij
        rw [show -((i:ℤ) + 1) = -1 - i by ring, a3, h29]
      · rw [b3 _ (by omega), b2 _ (by omega), b1 _ (by omega)]
        exact I.done i (by omega)

end copy
end ECL


