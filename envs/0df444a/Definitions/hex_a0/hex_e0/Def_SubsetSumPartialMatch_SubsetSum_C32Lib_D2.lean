-- Prove2me | Definitions.hex_a0.hex_e0.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_D2
-- name    : SubsetSumPartialMatch_SubsetSum_C32Lib_D2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:06:28.229058+00:00
-- url     : https://prove2.me/theorems/a0e033b0-98e2-48ec-8d7f-c5953f44a544
-- title:
--   C32 library D2: prologue and the program bodies of the two edge listers
-- statement:
--   Supporting library for Corollary 3.2 (uniform edge listing). It contains the prologue block, which computes the padded length $N=2c\,d$, the padding $h$ and the base constants. It also contains the bodies of the left lister $A_L$ and the right lister $A_R$, with Hoare specifications describing their output arrays and costs.
-- source:
--   Subset Sum via Partial Match, Corollary 3.2 and its proof, pp. 17-18 (balanced construction of Theorem 3.1)

import Mathlib
import Definitions.hex_61.hex_8f.Def_SubsetSumPartialMatch_SubsetSum_C32Lib_D


/-!
# C32 part R: the setup prologue (n, d, N, h and constants)
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum

def preB (c β B : ℕ) : Block :=
  I (.const 21 0) ;; Block.straight (rd 2 0 21) ;; I (.const 9 1) ;; I (.const 12 (c : ℤ)) ;;
    I (.const 11 ((2 * c : ℕ) : ℤ)) ;; I (.const 13 (β : ℤ)) ;; I (.const 15 (B : ℤ)) ;; I (.const 8 0) ;;
    I (.const 26 2) ;; I (.add 4 2 11) ;; I (.sub 4 4 9) ;; I (.div 4 4 11) ;; I (.mul 1 11 4) ;;
    I (.sub 3 1 2) ;; I (.div 3 3 26)

def preRegs : List ℕ := [1, 2, 3, 4, 8, 9, 11, 12, 13, 15, 21, 26, 62, 63]

def preCost : ℕ := 1 + (5 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))))

theorem rq_preB {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (c β B n : ℕ) (hc : 1 ≤ c) (hn : 1 ≤ n) (hNn : n ≤ 2 * c * dd c n)
    (hΓ : 2 * c * dd c n + n + 4 * c + β + B + 100 ≤ Γ)
    (m : Mem) (h0 : m (ad 0 0) = n) :
    RQ W (preB c β B) m (fun m' => m' 2 = n ∧ m' 9 = 1 ∧ m' 12 = c ∧ m' 11 = ((2 * c : ℕ) : ℤ) ∧
      m' 13 = β ∧ m' 15 = B ∧ m' 8 = 0 ∧ m' 26 = 2 ∧ m' 4 = dd c n ∧ m' 1 = ((2 * c * dd c n : ℕ) : ℤ) ∧
      m' 3 = hh c n ∧ Fr preRegs [] m m') preCost := by
  have hb : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W := hwl
  have hkd : 2 * c * dd c n ≤ Γ := by omega
  refine RQ.seq (rq_const (v := 0) (d := 21) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m1 ⟨e1, o1⟩ => ?_
  have g21 : m1 21 = ((0 : ℕ) : ℤ) := by simpa using e1
  refine RQ.seq (rq_rd (by norm_num) (by norm_num) (by norm_num) hW8 g21 (hb _ (by simp [ad]; omega)))
    fun m2 ⟨e2, o2⟩ => ?_
  refine RQ.seq (rq_const (v := 1) (d := 9) (by norm_num) (by simpa using wl_small (c := 1) hW8 (by norm_num)))
    fun m3 ⟨e3, o3⟩ => ?_
  refine RQ.seq (rq_const (v := (c : ℤ)) (d := 12) (by norm_num) (hb _ (by simp; omega))) fun m4 ⟨e4, o4⟩ => ?_
  refine RQ.seq (rq_const (v := ((2 * c : ℕ) : ℤ)) (d := 11) (by norm_num) (hb _ (by simp; omega)))
    fun m5 ⟨e5, o5⟩ => ?_
  refine RQ.seq (rq_const (v := (β : ℤ)) (d := 13) (by norm_num) (hb _ (by simp; omega))) fun m6 ⟨e6, o6⟩ => ?_
  refine RQ.seq (rq_const (v := (B : ℤ)) (d := 15) (by norm_num) (hb _ (by simp; omega))) fun m7 ⟨e7, o7⟩ => ?_
  refine RQ.seq (rq_const (v := 0) (d := 8) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m8 ⟨e8, o8⟩ => ?_
  refine RQ.seq (rq_const (v := 2) (d := 26) (by norm_num) (by simpa using wl_small (c := 2) hW8 (by norm_num)))
    fun m9 ⟨e9, o9⟩ => ?_
  have q2 : m9 2 = n := by
    simp only [o9 2 (by norm_num), o8 2 (by norm_num), o7 2 (by norm_num), o6 2 (by norm_num),
      o5 2 (by norm_num), o4 2 (by norm_num), o3 2 (by norm_num), e2]
    rw [o1 _ (ad_ne_reg (by norm_num)), h0]
  have q11 : m9 11 = ((2 * c : ℕ) : ℤ) := by
    simp only [o9 11 (by norm_num), o8 11 (by norm_num), o7 11 (by norm_num), o6 11 (by norm_num), e5]
  have q9 : m9 9 = 1 := by
    simp only [o9 9 (by norm_num), o8 9 (by norm_num), o7 9 (by norm_num), o6 9 (by norm_num),
      o5 9 (by norm_num), o4 9 (by norm_num), e3]
  have q26 : m9 26 = 2 := e9
  refine RQ.seq (rq_add (d := 4) (a := 2) (b := 11) (by norm_num) (by norm_num) (by norm_num) ?_)
    fun m10 ⟨e10, o10⟩ => ?_
  · apply hb; rw [q2, q11, ← Nat.cast_add, Int.natAbs_natCast]; omega
  refine RQ.seq (rq_sub (d := 4) (a := 4) (b := 9) (by norm_num) (by norm_num) (by norm_num) ?_)
    fun m11 ⟨e11, o11⟩ => ?_
  · apply hb; rw [e10, q2, q11, o10 9 (by norm_num), q9]; push_cast; omega
  have g4 : m11 4 = ((n + 2 * c - 1 : ℕ) : ℤ) := by
    rw [e11, e10, q2, q11, o10 9 (by norm_num), q9]; push_cast; omega
  refine RQ.seq (rq_div (d := 4) (a := 4) (b := 11) (by norm_num) (by norm_num) (by norm_num))
    fun m12 ⟨e12, o12⟩ => ?_
  have g4' : m12 4 = dd c n := by
    rw [e12, g4, o11 11 (by norm_num), o10 11 (by norm_num), q11, dd]; push_cast; rfl
  have g11 : m12 11 = ((2 * c : ℕ) : ℤ) := by
    rw [o12 11 (by norm_num), o11 11 (by norm_num), o10 11 (by norm_num), q11]
  refine RQ.seq (rq_mul (d := 1) (a := 11) (b := 4) (by norm_num) (by norm_num) (by norm_num) ?_)
    fun m13 ⟨e13, o13⟩ => ?_
  · apply hb; rw [g11, g4', ← Nat.cast_mul, Int.natAbs_natCast]; omega
  have g1 : m13 1 = ((2 * c * dd c n : ℕ) : ℤ) := by rw [e13, g11, g4']; push_cast; ring
  have g2 : m13 2 = n := by
    rw [o13 2 (by norm_num), o12 2 (by norm_num), o11 2 (by norm_num), o10 2 (by norm_num), q2]
  refine RQ.seq (rq_sub (d := 3) (a := 1) (b := 2) (by norm_num) (by norm_num) (by norm_num) ?_)
    fun m14 ⟨e14, o14⟩ => ?_
  · apply hb; rw [g1, g2, ← Nat.cast_sub hNn, Int.natAbs_natCast]; omega
  have g3 : m14 3 = ((2 * c * dd c n - n : ℕ) : ℤ) := by rw [e14, g1, g2, ← Nat.cast_sub hNn]
  refine RQ.mono (rq_div (d := 3) (a := 3) (b := 26) (by norm_num) (by norm_num) (by norm_num))
    (fun m15 ⟨e15, o15⟩ => ?_) le_rfl
  have g26 : m14 26 = 2 := by
    rw [o14 26 (by norm_num), o13 26 (by norm_num), o12 26 (by norm_num), o11 26 (by norm_num),
      o10 26 (by norm_num), q26]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [o15 2 (by norm_num), o14 2 (by norm_num), g2]
  · rw [o15 9 (by norm_num), o14 9 (by norm_num), o13 9 (by norm_num), o12 9 (by norm_num),
      o11 9 (by norm_num), o10 9 (by norm_num), q9]
  · simp only [o15 12 (by norm_num), o14 12 (by norm_num), o13 12 (by norm_num), o12 12 (by norm_num),
      o11 12 (by norm_num), o10 12 (by norm_num), o9 12 (by norm_num), o8 12 (by norm_num),
      o7 12 (by norm_num), o6 12 (by norm_num), o5 12 (by norm_num), e4]
  · rw [o15 11 (by norm_num), o14 11 (by norm_num), o13 11 (by norm_num), g11]
  · simp only [o15 13 (by norm_num), o14 13 (by norm_num), o13 13 (by norm_num), o12 13 (by norm_num),
      o11 13 (by norm_num), o10 13 (by norm_num), o9 13 (by norm_num), o8 13 (by norm_num),
      o7 13 (by norm_num), e6]
  · simp only [o15 15 (by norm_num), o14 15 (by norm_num), o13 15 (by norm_num), o12 15 (by norm_num),
      o11 15 (by norm_num), o10 15 (by norm_num), o9 15 (by norm_num), o8 15 (by norm_num), e7]
  · simp only [o15 8 (by norm_num), o14 8 (by norm_num), o13 8 (by norm_num), o12 8 (by norm_num),
      o11 8 (by norm_num), o10 8 (by norm_num), o9 8 (by norm_num), e8]
  · rw [o15 26 (by norm_num), g26]
  · rw [o15 4 (by norm_num), o14 4 (by norm_num), o13 4 (by norm_num), g4']
  · rw [o15 1 (by norm_num), o14 1 (by norm_num), g1]
  · rw [e15, g3, g26, hh]; push_cast; rfl
  · refine (only1_fr (by simp [preRegs]) o1).trans ((only3_fr_reg (by simp [preRegs]) (by simp [preRegs])
      (by simp [preRegs]) o2).trans ?_)
    refine (only1_fr (by simp [preRegs]) o3).trans ((only1_fr (by simp [preRegs]) o4).trans
      ((only1_fr (by simp [preRegs]) o5).trans ((only1_fr (by simp [preRegs]) o6).trans
      ((only1_fr (by simp [preRegs]) o7).trans ((only1_fr (by simp [preRegs]) o8).trans
      ((only1_fr (by simp [preRegs]) o9).trans ((only1_fr (by simp [preRegs]) o10).trans
      ((only1_fr (by simp [preRegs]) o11).trans ((only1_fr (by simp [preRegs]) o12).trans
      ((only1_fr (by simp [preRegs]) o13).trans ((only1_fr (by simp [preRegs]) o14).trans
      (only1_fr (by simp [preRegs]) o15))))))))))))


/-! ## The left program's body -/

def bodyAL (c B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) : Block :=
  preB c 2 B ;; powB 5 15 4 ;; powB 7 26 1 ;; powB 6 26 4 ;; I (.sub 6 6 9) ;; I (.sub 20 7 6) ;;
    digB 0 ;; tblB (tblCells (2 ^ (2 * c)) B rowOf) ;; loopL (2 * c)

def costAL (c B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (n D Lmax : ℕ) : ℕ :=
  preCost + (powCost (dd c n) + (powCost (2 * c * dd c n) + (powCost (dd c n) + (1 + (1 +
    (digCost (2 * c * dd c n) + (tblCost (2 ^ (2 * c)) B rowOf +
    ((2 * c * dd c n).choose (dd c n) * (bodyLCost (2 * c) (2 * c * dd c n) (dd c n) D Lmax + 2) + 1))))))))

def digL (c n : ℕ) (inp : ℕ → ℤ) (p : ℕ) : ℕ := (digF n (hh c n) 0 inp p).toNat

theorem rq_bodyAL {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (c B n D Lmax : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (inp : ℕ → ℤ)
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hNn : n ≤ 2 * c * dd c n) (hd : 1 ≤ dd c n) (hB1 : 1 ≤ B)
    (hinp : ∀ p, 0 ≤ inp (p + 1) ∧ inp (p + 1) ≤ 1)
    (hrB : ∀ c, (rowOf c).length < B) (hDl : ∀ c, (rowOf c).length ≤ D)
    (hrq : ∀ c, ∀ q ∈ rowOf c, q.1 ≤ Γ ∧ q.2.natAbs ≤ Γ)
    (hΓ1 : 2 * c * dd c n + n + 4 * c + 2 + B + 100 ≤ Γ)
    (hΓ2 : 64 + 16 * (2 * c * dd c n + n + hh c n + 2) ≤ Γ)
    (hΓ3 : 64 + 16 * (2 ^ (2 * c) * B) + 16 ≤ Γ)
    (hBd : B ^ dd c n ≤ Γ) (hG : 4 * 2 ^ (2 * c * dd c n) + 8 ≤ Γ)
    (hN : 16 * (2 * c * dd c n) + 300 ≤ Γ) (hβk : 2 ^ (2 * c) ≤ Γ)
    (hL : ∀ R : ℕ → Bool, ∀ b ≤ dd c n,
      (prodL (fun b => rowOf (codeOf (2 * c) 2 (posOf (2 * c) R (2 * c * dd c n)) (digL c n inp) b)) B b).length
        ≤ Lmax)
    (hb1 : 16 * (Lmax + Lmax + D + 2 ^ (2 * c) * B) + 300 ≤ Γ)
    (hb2 : ∀ R : ℕ → Bool, ∀ b < dd c n, B ^ (b + 1) ≤ Γ ∧
      ∀ p ∈ prodL (fun b => rowOf (codeOf (2 * c) 2 (posOf (2 * c) R (2 * c * dd c n)) (digL c n inp) b)) B b,
      ∀ q ∈ rowOf (codeOf (2 * c) 2 (posOf (2 * c) R (2 * c * dd c n)) (digL c n inp) b),
        ((q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧
        (p.2 * q.2).natAbs ≤ Γ)
    (hMx : B ^ dd c n * 2 ^ (2 * c * dd c n) ≤ Γ)
    (hbO : 16 * (((popList (2 * c * dd c n) (dd c n)).flatMap
      (outL (2 * c) 2 B (2 * c * dd c n) (dd c n) (B ^ dd c n) rowOf (digL c n inp))).length + 2 * Lmax) + 300 ≤ Γ)
    (hq : ∀ R : ℕ → Bool, ∀ x < 2 ^ (2 * c * dd c n),
      ∀ p ∈ prodL (fun b => rowOf (codeOf (2 * c) 2 (posOf (2 * c) R (2 * c * dd c n)) (digL c n inp) b)) B (dd c n),
      (p.1 + ((B ^ dd c n * x : ℕ) : ℤ)).natAbs ≤ Γ)
    (m : Mem) (h0 : m (ad 0 0) = n) (hIn : ∀ p, p < n → m (ad 0 (p + 1)) = inp (p + 1)) :
    RQ W (bodyAL c B rowOf) m (fun m' => OutRep m' ((popList (2 * c * dd c n) (dd c n)).flatMap
      (outL (2 * c) 2 B (2 * c * dd c n) (dd c n) (B ^ dd c n) rowOf (digL c n inp))))
      (costAL c B rowOf n D Lmax) := by
  set d := dd c n with hd'
  set N := 2 * c * d with hN'
  set h := hh c n with hh'
  have hdN : d ≤ N := by rw [hN']; nlinarith
  have h2d : 2 ^ d ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) hdN
  have hNΓ : N ≤ 2 ^ N := Nat.lt_two_pow_self.le
  refine RQ.seq (rq_preB hW8 hwl c 2 B n hc hn hNn (by omega) m h0) fun m1 ⟨a2, a9, a12, a11, a13, a15, a8, a26,
    a4, a1, a3, F1⟩ => ?_
  refine RQ.seq (rq_powB hW8 hwl 5 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) B d hB1 hBd (by omega) m1 a15 a4 a9)
    fun m2 ⟨b5, F2, b9⟩ => ?_
  have r2 : ∀ a, a < 64 → a ∉ [5, 19] → m2 a = m1 a := fun a ha hn => fr_reg' F2 ha hn
  refine RQ.seq (rq_powB hW8 hwl 7 26 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 N (by norm_num) (by omega) (by omega) m2
    (by rw [r2 26 (by norm_num) (by simp), a26]; rfl) (by rw [r2 1 (by norm_num) (by simp), a1]) b9)
    fun m3 ⟨c7, F3, c9⟩ => ?_
  have r3 : ∀ a, a < 64 → a ∉ [5, 19, 7] → m3 a = m1 a := fun a ha hn => by
    rw [fr_reg' F3 ha (by simp at hn ⊢; omega), r2 a ha (by simp at hn ⊢; omega)]
  refine RQ.seq (rq_powB hW8 hwl 6 26 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 d (by norm_num) (by omega) (by omega) m3
    (by rw [r3 26 (by norm_num) (by simp), a26]; rfl) (by rw [r3 4 (by norm_num) (by simp), a4]) c9)
    fun m4 ⟨d6, F4, d9⟩ => ?_
  refine RQ.seq (rq_sub (d := 6) (a := 6) (b := 9) (by norm_num) (by norm_num) (by norm_num) ?_)
    fun m5 ⟨e6, o5⟩ => ?_
  · apply hwl
    have h1d := Nat.one_le_two_pow (n := d)
    rw [d6, d9, show ((2 ^ d : ℕ) : ℤ) - 1 = ((2 ^ d - 1 : ℕ) : ℤ) by push_cast [h1d]; ring,
      Int.natAbs_natCast]; omega
  have g6 : m5 6 = ((2 ^ d - 1 : ℕ) : ℤ) := by
    rw [e6, d6, d9]; have := Nat.one_le_two_pow (n := d); push_cast [this]; ring
  have g7 : m5 7 = ((2 ^ N : ℕ) : ℤ) := by
    rw [o5 7 (by norm_num), fr_reg' F4 (by norm_num) (by simp), c7]
  refine RQ.seq (rq_sub (d := 20) (a := 7) (b := 6) (by norm_num) (by norm_num) (by norm_num) ?_)
    fun m6 ⟨e20, o6⟩ => ?_
  · apply hwl; rw [g7, g6]; omega
  have r6 : ∀ a, a < 64 → a ∉ [5, 19, 7, 6, 20] → m6 a = m1 a := fun a ha hn => by
    simp at hn
    rw [o6 a (by omega), o5 a (by omega), fr_reg' F4 ha (by simp; omega), r3 a ha (by simp; omega)]
  refine RQ.seq (rq_digB hW8 hwl 0 (by norm_num) n h N (by omega) inp m6
    (by rw [r6 1 (by norm_num) (by simp), a1]) (by rw [r6 2 (by norm_num) (by simp), a2])
    (by rw [r6 3 (by norm_num) (by simp), a3])
    (by rw [o6 9 (by norm_num), o5 9 (by norm_num), d9])
    (fun p hp => by
      rw [o6 _ (ad_ne_reg (by norm_num)), o5 _ (ad_ne_reg (by norm_num)),
        F4.arr (by norm_num) (by simp) _ (by simp), F3.arr (by norm_num) (by simp) _ (by simp),
        F2.arr (by norm_num) (by simp) _ (by simp), F1.arr (by norm_num) (by simp) _ (by simp [preRegs]),
        hIn p hp])) fun m7 ⟨hD7, F7, g9⟩ => ?_
  refine RQ.seq (rq_tables hW8 hwl (2 ^ (2 * c)) B rowOf hrB hΓ3 hrq m7) fun m8 ⟨hT8, F8⟩ => ?_
  have r8 : ∀ a, a < 64 → a ∉ [5, 19, 7, 6, 20, 21, 22, 23, 25, 62, 63] → m8 a = m1 a := fun a ha hn => by
    simp at hn
    rw [fr_reg' F8 ha (by simp; omega), fr_reg' F7 ha (by simp [digRegs]; omega), r6 a ha (by simp; omega)]
  have hdig : ∀ p, digL c n inp p < 2 := by
    intro p; unfold digL digF
    split_ifs
    · have := hinp p; omega
    · simp
    · simp
  have hP : PersL N d (B ^ d) (2 * c) 2 B (digL c n inp) rowOf m8 := by
    refine ⟨by rw [r8 1 (by norm_num) (by simp), a1], by rw [r8 4 (by norm_num) (by simp), a4],
      ?_, ?_, by rw [fr_reg' F8 (by norm_num) (by simp), g9], by rw [r8 11 (by norm_num) (by simp), a11],
      by rw [r8 13 (by norm_num) (by simp), a13], by rw [r8 15 (by norm_num) (by simp), a15], ?_, hT8⟩
    · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]),
        o6 5 (by norm_num), o5 5 (by norm_num), fr_reg' F4 (by norm_num) (by simp),
        fr_reg' F3 (by norm_num) (by simp), b5]
    · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]),
        o6 7 (by norm_num), g7]
    · intro p hp
      rw [F8.arr (by norm_num) (by simp) _ (by simp), hD7 p hp, digL]
      have : 0 ≤ digF n h 0 inp p := by
        unfold digF; split_ifs
        · exact (hinp p).1
        · exact le_rfl
        · exact le_rfl
      rw [Int.toNat_of_nonneg this]
  refine (rq_loopL hW8 hwl (2 * c) 2 B N d D Lmax (B ^ d) rowOf (digL c n inp) hd (by norm_num) hB1
    le_rfl hN hβk (by omega) hdig hDl hL hb1 (by omega) hb2 hMx hG hbO hq m8 ?_).mono
    (fun m' h' => h'.2) le_rfl
  refine ⟨2 ^ d - 1, ?_, pc_mersenne d, ?_, hP, ?_⟩
  · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]),
      o6 6 (by norm_num), g6]
  · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]), e20, g7, g6]
  · have hnil : (List.range (min (2 ^ d - 1) (2 ^ N))).filter (fun z => pc z = d) = [] := by
      rw [List.filter_eq_nil_iff]
      intro z hz
      rw [List.mem_range] at hz
      have hz' : z < 2 ^ d := by omega
      simp only [decide_eq_true_eq]
      intro hpz
      have := pc_eq_iff d z hz' hpz
      omega
    rw [hnil, List.flatMap_nil]
    refine ⟨?_, fun u hu => absurd hu (by simp)⟩
    rw [r8 8 (by norm_num) (by simp), a8]; rfl

end SubsetSumPartialMatch.SubsetSum.C32


/-!
# C32 part S: the right program's body
-/

namespace SubsetSumPartialMatch.SubsetSum.C32
open SubsetSumPartialMatch.SubsetSum
open SubsetSumPartialMatch.SubsetSum.BalanceStack (removals)

def bodyAR (c B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) : Block :=
  preB c 3 B ;; powB 5 15 4 ;; I (.const 24 1) ;; I (.const 6 0) ;; digB 2 ;;
    tblB (tblCells (3 ^ (2 * c)) B rowOf) ;; perS (2 * c) DR

def costAR (c B : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (n D Lmax : ℕ) : ℕ :=
  preCost + (powCost (dd c n) + (1 + (1 + (digCost (2 * c * dd c n) + (tblCost (3 ^ (2 * c)) B rowOf +
    perCost (2 * c) (drCost (2 * c)) (2 * c * dd c n) (dd c n) D Lmax)))))

def digR (c n : ℕ) (inp : ℕ → ℤ) (p : ℕ) : ℕ := (digF n (hh c n) 2 inp p).toNat

theorem rq_bodyAR {W Γ : ℕ} (hW8 : 8 ≤ W) (hwl : ∀ v : ℤ, v.natAbs ≤ Γ → wordLen v ≤ W)
    (c B n D Lmax : ℕ) (rowOf : ℕ → List (ℕ × ℤ)) (inp : ℕ → ℤ)
    (hc : 1 ≤ c) (hn : 1 ≤ n) (hNn : n ≤ 2 * c * dd c n) (hB1 : 1 ≤ B)
    (hinp : ∀ p, 0 ≤ inp (p + 1) ∧ inp (p + 1) ≤ 2)
    (hrB : ∀ c, (rowOf c).length < B) (hDl : ∀ c, (rowOf c).length ≤ D)
    (hrq : ∀ c, ∀ q ∈ rowOf c, q.1 ≤ Γ ∧ q.2.natAbs ≤ Γ)
    (hΓ1 : 2 * c * dd c n + n + 4 * c + 3 + B + 100 ≤ Γ)
    (hΓ2 : 64 + 16 * (2 * c * dd c n + n + hh c n + 2) ≤ Γ)
    (hΓ3 : 64 + 16 * (3 ^ (2 * c) * B) + 16 ≤ Γ)
    (hBd : B ^ dd c n ≤ Γ) (hP : 2 ^ (2 * c * dd c n) ≤ Γ) (hk2 : 2 * c * (2 * c) + 4 ≤ Γ)
    (hN : 16 * (2 * c * dd c n) + 300 ≤ Γ) (hβk : 3 ^ (2 * c) ≤ Γ)
    (hL : ∀ b ≤ dd c n, (prodL (fun b => rowOf (codeOf (2 * c) 3
      (posOf (2 * c) (removals (2 * c) (wOf (digR c n inp))) (2 * c * dd c n)) (digR c n inp) b)) B b).length ≤ Lmax)
    (hb1 : 16 * (Lmax + Lmax + D + 3 ^ (2 * c) * B) + 300 ≤ Γ)
    (hb2 : ∀ b < dd c n, B ^ (b + 1) ≤ Γ ∧
      ∀ p ∈ prodL (fun b => rowOf (codeOf (2 * c) 3
        (posOf (2 * c) (removals (2 * c) (wOf (digR c n inp))) (2 * c * dd c n)) (digR c n inp) b)) B b,
      ∀ q ∈ rowOf (codeOf (2 * c) 3
        (posOf (2 * c) (removals (2 * c) (wOf (digR c n inp))) (2 * c * dd c n)) (digR c n inp) b),
        ((q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧ (p.1 + (q.1 : ℤ) * ((B ^ b : ℕ) : ℤ)).natAbs ≤ Γ ∧
        (p.2 * q.2).natAbs ≤ Γ)
    (hMx : B ^ dd c n * 2 ^ (2 * c * dd c n) ≤ Γ) (hbO : 16 * (2 * Lmax) + 300 ≤ Γ)
    (hq : ∀ x < 2 ^ (2 * c * dd c n),
      ∀ p ∈ prodL (fun b => rowOf (codeOf (2 * c) 3
        (posOf (2 * c) (removals (2 * c) (wOf (digR c n inp))) (2 * c * dd c n)) (digR c n inp) b)) B (dd c n),
      (p.1 + ((B ^ dd c n * x : ℕ) : ℤ)).natAbs ≤ Γ)
    (m : Mem) (h0 : m (ad 0 0) = n) (hIn : ∀ p, p < n → m (ad 0 (p + 1)) = inp (p + 1)) :
    RQ W (bodyAR c B rowOf) m (fun m' => OutRep m' (outW
      ((B ^ dd c n * accR (removals (2 * c) (wOf (digR c n inp))) (2 * c * dd c n) : ℕ) : ℤ)
      (prodL (fun b => rowOf (codeOf (2 * c) 3
        (posOf (2 * c) (removals (2 * c) (wOf (digR c n inp))) (2 * c * dd c n)) (digR c n inp) b)) B (dd c n))))
      (costAR c B rowOf n D Lmax) := by
  set d := dd c n with hd'
  set N := 2 * c * d with hN'
  set h := hh c n with hh'
  have hdN : d ≤ N := by rw [hN']; nlinarith
  refine RQ.seq (rq_preB hW8 hwl c 3 B n hc hn hNn (by omega) m h0) fun m1 ⟨a2, a9, a12, a11, a13, a15, a8, a26,
    a4, a1, a3, F1⟩ => ?_
  refine RQ.seq (rq_powB hW8 hwl 5 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) B d hB1 hBd (by omega) m1 a15 a4 a9)
    fun m2 ⟨b5, F2, b9⟩ => ?_
  refine RQ.seq (rq_const (v := 1) (d := 24) (by norm_num) (by simpa using wl_small (c := 1) hW8 (by norm_num)))
    fun m3 ⟨e24, o3⟩ => ?_
  refine RQ.seq (rq_const (v := 0) (d := 6) (by norm_num) (by simpa using wl_small (c := 0) hW8 (by norm_num)))
    fun m4 ⟨e6, o4⟩ => ?_
  have r4 : ∀ a, a < 64 → a ∉ [5, 19, 24, 6] → m4 a = m1 a := fun a ha hn => by
    simp at hn
    rw [o4 a (by omega), o3 a (by omega), fr_reg' F2 ha (by simp; omega)]
  refine RQ.seq (rq_digB hW8 hwl 2 (by norm_num) n h N (by omega) inp m4
    (by rw [r4 1 (by norm_num) (by simp), a1]) (by rw [r4 2 (by norm_num) (by simp), a2])
    (by rw [r4 3 (by norm_num) (by simp), a3])
    (by rw [o4 9 (by norm_num), o3 9 (by norm_num), b9])
    (fun p hp => by
      rw [o4 _ (ad_ne_reg (by norm_num)), o3 _ (ad_ne_reg (by norm_num)),
        F2.arr (by norm_num) (by simp) _ (by simp), F1.arr (by norm_num) (by simp) _ (by simp [preRegs]),
        hIn p hp])) fun m7 ⟨hD7, F7, g9⟩ => ?_
  refine RQ.seq (rq_tables hW8 hwl (3 ^ (2 * c)) B rowOf hrB hΓ3 hrq m7) fun m8 ⟨hT8, F8⟩ => ?_
  have r8 : ∀ a, a < 64 → a ∉ [5, 19, 24, 6, 21, 22, 23, 25, 62, 63] → m8 a = m1 a := fun a ha hn => by
    simp at hn
    rw [fr_reg' F8 ha (by simp; omega), fr_reg' F7 ha (by simp [digRegs]; omega), r4 a ha (by simp; omega)]
  have hnn : ∀ p, 0 ≤ digF n h 2 inp p := by
    intro p; unfold digF; split_ifs
    · exact (hinp p).1
    · exact le_rfl
    · norm_num
  have hdig3 : ∀ p, digR c n inp p < 3 := by
    intro p; unfold digR digF
    split_ifs
    · have := hinp p; omega
    · simp
    · simp
  refine (rq_perSR hW8 hwl (2 * c) c 3 B N d D Lmax rfl rowOf (digR c n inp) hdig3 (by omega) hk2 hP
    (by norm_num) hB1 le_rfl hN hβk (by omega) hdig3 hDl hL hb1 (by omega) hb2 (B ^ d) [] hMx (by simpa using hbO)
    hq m8 (by rw [r8 1 (by norm_num) (by simp), a1]) (by rw [r8 4 (by norm_num) (by simp), a4]) ?_
    (by rw [fr_reg' F8 (by norm_num) (by simp), g9]) (by rw [r8 11 (by norm_num) (by simp), a11])
    (by rw [r8 12 (by norm_num) (by simp), a12]) (by rw [r8 13 (by norm_num) (by simp), a13])
    (by rw [r8 15 (by norm_num) (by simp), a15]) ?_ hT8 ?_ ?_ ?_).mono (fun m' h' => by simpa using h'.1) le_rfl
  · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]),
      o4 5 (by norm_num), o3 5 (by norm_num), b5]
  · intro p hp
    rw [F8.arr (by norm_num) (by simp) _ (by simp), hD7 p hp, digR, Int.toNat_of_nonneg (hnn p)]
  · exact ⟨by rw [r8 8 (by norm_num) (by simp), a8]; rfl, fun u hu => absurd hu (by simp)⟩
  · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]),
      o4 24 (by norm_num), e24]
  · rw [fr_reg' F8 (by norm_num) (by simp), fr_reg' F7 (by norm_num) (by simp [digRegs]), e6]

end SubsetSumPartialMatch.SubsetSum.C32


