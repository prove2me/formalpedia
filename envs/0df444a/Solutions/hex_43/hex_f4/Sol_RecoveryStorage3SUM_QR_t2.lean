-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:06:21.09605+00:00
-- url     : https://prove2.me/submissions/4fd5d876-7a42-4d74-8ac4-18c71f4fe79d

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_t2.QR2

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Param
  RecoveryStorage3SUM.FN RS3_RR RecoveryStorage3SUM.QR
open RecoveryStorage3SUM.Variant (lg iroot rootP)

theorem iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [zero_pow hv.ne'])

theorem rootP_le (n u v k : ℕ) (hv : 0 < v) (hu : u ≤ k * v) : rootP n u v ≤ (n + 1) ^ k := by
  have h1 := iroot_pow_le (n ^ u) v hv
  have h2 : n ^ u ≤ ((n + 1) ^ k) ^ v := by
    rw [← pow_mul]
    calc n ^ u ≤ (n + 1) ^ u := Nat.pow_le_pow_left (Nat.le_succ n) u
      _ ≤ (n + 1) ^ (k * v) := Nat.pow_le_pow_right (Nat.succ_pos n) hu
  exact (Nat.pow_le_pow_iff_left hv.ne').mp (h1.trans h2)

theorem len_sub (l l' : List ℤ) (hn : l.Nodup) (hs : ∀ a ∈ l, a ∈ l') : l.length ≤ l'.length := by
  rw [← List.toFinset_card_of_nodup hn]
  exact (Finset.card_le_card (fun a ha => by simp at ha ⊢; exact hs a ha)).trans
    (List.toFinset_card_le l')

theorem w_eq (X : QCtx) : X.w = X.S.b * (Nat.log 2 (X.n + 2) + 1) := rfl

theorem M_bounds (cJ cK q H : ℕ) :
    let M := (cJ + 1) * (cK + 1) * (q + 1) * (H + 1)
    1 ≤ M ∧ cJ ≤ M ∧ cK ≤ M ∧ q ≤ M ∧ H ≤ M ∧ cJ * cK ≤ M ∧ cJ * cK * q ≤ M := by
  intro M
  have key : ∀ x y : ℕ, 1 ≤ y → x ≤ x * y := fun x y hy => Nat.le_mul_of_pos_right x hy
  have m3 : (cJ + 1) * (cK + 1) * (q + 1) ≤ M := key _ _ (by omega)
  have m2 : (cJ + 1) * (cK + 1) ≤ M := le_trans (key _ _ (by omega)) m3
  have m1 : cJ + 1 ≤ M := le_trans (key _ _ (by omega)) m2
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · exact le_trans (by have := Nat.le_mul_of_pos_left (cK + 1) (show 0 < cJ + 1 by omega); omega) m2
  · exact le_trans (by
      have := Nat.le_mul_of_pos_left (q + 1) (show 0 < (cJ + 1) * (cK + 1) by positivity)
      omega) m3
  · have := Nat.le_mul_of_pos_left (H + 1)
      (show 0 < (cJ + 1) * (cK + 1) * (q + 1) by positivity)
    show H ≤ (cJ + 1) * (cK + 1) * (q + 1) * (H + 1); omega
  · exact le_trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) m2
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
      (Nat.le_succ _)) m3

theorem arithY (A M kp J K L T Rp cs as bs Mx n cJ cK q H : ℕ) (hA1 : 1 ≤ A) (hM1 : 1 ≤ M)
    (hcJ : cJ ≤ M) (hcK : cK ≤ M) (hq : q ≤ M) (hH : H ≤ M) (hcJK : cJ * cK ≤ M)
    (hcJKq : cJ * cK * q ≤ M) (hJ : J ≤ cJ * A) (hK : K ≤ cK * A) (hL : L ≤ 6 * A ^ 3)
    (hT : T ≤ A) (hRp : Rp ≤ A ^ 5) (hcs : cs ≤ q * A) (has : as ≤ A) (hbs : bs ≤ A)
    (hMx : Mx ≤ H * A ^ kp) (hn : n ≤ A) :
    4 + as + bs + cs + (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) + 32 * (J * K * L + cs + J) +
      J + K + L + T + 2 * Rp + n + K * L + 200 ≤ 1024 * (M ^ 2 * A ^ (kp + 6)) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = M ^ 2 * A ^ (kp + 6) := ⟨_, rfl⟩
  rw [← hY]
  have hAp : ∀ j, j ≤ kp + 6 → A ^ j ≤ A ^ (kp + 6) := fun j hj => Nat.pow_le_pow_right hA1 hj
  have hMM : M ≤ M ^ 2 := by nlinarith
  have hMY : ∀ j, j ≤ kp + 6 → M * A ^ j ≤ Y := by
    intro j hj
    rw [hY]
    exact Nat.mul_le_mul hMM (hAp j hj)
  have hA6 : A ≤ A ^ 6 := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ 6 := Nat.pow_le_pow_right hA1 (by norm_num)
  have h6 : 1 ≤ A ^ 6 := Nat.one_le_pow _ _ hA1
  have hMA6 : 1 ≤ M * A ^ 6 := Nat.mul_le_mul hM1 h6
  have hub : 5 + J * (2 + cs * K * L) ≤ 13 * (M * A ^ 6) := by
    have e1 : J * (2 + cs * K * L) ≤ (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) := by
      gcongr
    have e2 : (cJ * A) * (2 + (q * A) * (cK * A) * (6 * A ^ 3)) =
        2 * (cJ * A) + 6 * ((cJ * cK * q) * A ^ 6) := by ring
    have e3 : cJ * A ≤ M * A ^ 6 := Nat.mul_le_mul hcJ hA6
    have e4 : (cJ * cK * q) * A ^ 6 ≤ M * A ^ 6 := Nat.mul_le_mul_right _ hcJKq
    omega
  have hkp1 : 1 ≤ M * A ^ kp := Nat.mul_le_mul hM1 (Nat.one_le_pow _ _ hA1)
  have hmx : 4 * Mx + 1 ≤ 5 * (M * A ^ kp) := by
    have := Nat.mul_le_mul_right (A ^ kp) hH
    omega
  have hP1 : (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ 65 * Y := by
    calc (5 + J * (2 + cs * K * L)) * (4 * Mx + 1) ≤ (13 * (M * A ^ 6)) * (5 * (M * A ^ kp)) :=
          Nat.mul_le_mul hub hmx
      _ = 65 * Y := by rw [hY]; ring
  have hJKL : J * K * L ≤ 6 * Y := by
    calc J * K * L ≤ (cJ * A) * (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * ((cJ * cK) * A ^ 5) := by ring
      _ ≤ 6 * (M * A ^ 5) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 5 (by omega)
  have hKL : K * L ≤ 6 * Y := by
    calc K * L ≤ (cK * A) * (6 * A ^ 3) := by gcongr
      _ = 6 * (cK * A ^ 4) := by ring
      _ ≤ 6 * (M * A ^ 4) := by gcongr
      _ ≤ 6 * Y := by gcongr; exact hMY 4 (by omega)
  have hY1 : ∀ x, x ≤ M → x * A ≤ Y := fun x hx => by
    calc x * A ≤ M * A ^ 1 := by rw [pow_one]; gcongr
      _ ≤ Y := hMY 1 (by omega)
  have hA' : A ≤ Y := by have := hY1 1 hM1; omega
  have hcsY : cs ≤ Y := hcs.trans (hY1 q hq)
  have hJY : J ≤ Y := hJ.trans (hY1 cJ hcJ)
  have hKY : K ≤ Y := hK.trans (hY1 cK hcK)
  have hLY : L ≤ 6 * Y := hL.trans (by
    gcongr
    calc A ^ 3 ≤ M * A ^ 3 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 3 (by omega))
  have hRpY : Rp ≤ Y := hRp.trans (by
    calc A ^ 5 ≤ M * A ^ 5 := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ Y := hMY 5 (by omega))
  have hY0 : 1 ≤ Y := le_trans hA1 hA'
  omega

theorem exp_bound (b l kp bQ bF lH lq cJ cK : ℕ) (hl : 1 ≤ l)
    (hb : 16 * (bQ + bF + kp + lH + lq + cJ + cK + 8) ≤ b) :
    10 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) + l * (kp + 6) + 4 ≤ b * l ∧ 16 ≤ b * l := by
  set β := bQ + bF + kp + lH + lq + cJ + cK + 8
  have h1 : kp + 6 ≤ β := by omega
  have h2 : 14 + 2 * (cJ + cK + (lq + 1) + (lH + 1)) ≤ 15 * β := by omega
  have h3 : 16 * β * l ≤ b * l := Nat.mul_le_mul_right _ hb
  have h4 : l * (kp + 6) ≤ β * l := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h1
  have h5 : 15 * β ≤ 15 * β * l := Nat.le_mul_of_pos_right _ hl
  refine ⟨by nlinarith, by nlinarith⟩

/-- The poly part of all addresses and read values is `< 2^(w-3)`. -/
theorem poly_bound (X : QCtx) (hS : X.S.OK) :
    4 + X.as'.length + X.bs'.length + X.cs.length + X.ub * (4 * X.Mx + 1) +
      32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ + X.KK + X.LL + X.TT + 2 * X.Rp +
      X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 3) ∧ 16 ≤ X.w := by
  obtain ⟨hc0, hac0, -, -, -, -, -, -, hb⟩ := hS
  have hc : 0 < X.cfg.c := hc0
  have hac : 2 * X.cfg.a ≤ X.cfg.c := hac0
  have hn : X.as.length = X.n := X.hleg.as_length
  set l := Nat.log 2 (X.n + 2) + 1 with hl
  obtain ⟨A, hA⟩ : ∃ A, A = 2 ^ l := ⟨_, rfl⟩
  have hnA : X.n + 2 ≤ A := hA ▸ (Nat.lt_pow_succ_log_self (by norm_num) _).le
  have hlA : l ≤ A := hA ▸ (Nat.lt_two_pow_self).le
  have hl1 : 1 ≤ l := by omega
  have hA1 : 1 ≤ A := by omega
  have hlg : lg X.as.length = l := by rw [hn]; rfl
  have hJ : X.JJ ≤ X.cfg.cJ * A := by
    show X.cfg.cJ * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hK : X.KK ≤ X.cfg.cK * A := by
    show X.cfg.cK * lg X.as.length ≤ _; rw [hlg]; exact Nat.mul_le_mul_left _ hlA
  have hr1 : ∀ u v, 0 < v → u ≤ v → max 1 (rootP X.as.length u v) ≤ A := by
    intro u v hv huv
    have := rootP_le X.as.length u v 1 hv (by omega)
    have h' : (X.as.length + 1) ^ 1 ≤ A := by rw [pow_one, hn]; omega
    omega
  have hL : X.LL ≤ 6 * A ^ 3 := by
    show 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) *
      lg X.as.length ^ 2) ≤ _
    rw [hlg]
    have h1 := hr1 (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c) (by omega) (by omega)
    have h2 : l ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left hlA 2
    calc 6 * (max 1 (rootP X.as.length (X.cfg.c - 2 * X.cfg.a) (2 * X.cfg.c)) * l ^ 2)
        ≤ 6 * (A * A ^ 2) := by gcongr
      _ = 6 * A ^ 3 := by ring
  have hT : X.TT ≤ A := hr1 (2 * X.cfg.a) X.cfg.c hc hac
  have hRp : X.Rp ≤ A ^ 5 := by
    show rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * lg X.as.length ^ 3 ≤ _
    rw [hlg]
    have h1 := rootP_le X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) 2 (by omega)
      (by omega)
    have h1' : (X.as.length + 1) ^ 2 ≤ A ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : l ^ 3 ≤ A ^ 3 := Nat.pow_le_pow_left hlA 3
    calc rootP X.as.length (3 * X.cfg.c + 2 * X.cfg.a) (2 * X.cfg.c) * l ^ 3
        ≤ A ^ 2 * A ^ 3 := Nat.mul_le_mul (h1.trans h1') h2
      _ = A ^ 5 := by ring
  have hcs : X.cs.length ≤ X.S.q * A :=
    X.hq.cs_length.trans (Nat.mul_le_mul_left _ (by omega))
  have has : X.as'.length ≤ A := by
    have := len_sub X.as' X.as X.hq.as'_nodup X.hq.as'_subset; omega
  have hbs : X.bs'.length ≤ A := by
    have := len_sub X.bs' X.bs X.hq.bs'_nodup X.hq.bs'_subset
    have := X.hleg.bs_length; omega
  have hMx : X.Mx ≤ X.S.H * A ^ X.S.kp := by
    show X.S.H * (X.n + 2) ^ X.S.kp ≤ _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnA _)
  obtain ⟨hM1, hcJ, hcK, hq, hH, hcJK, hcJKq⟩ := M_bounds X.cfg.cJ X.cfg.cK X.S.q X.S.H
  have hsum := arithY A _ X.S.kp X.JJ X.KK X.LL X.TT X.Rp X.cs.length X.as'.length
    X.bs'.length X.Mx X.n X.cfg.cJ X.cfg.cK X.S.q X.S.H hA1 hM1 hcJ hcK hq hH hcJK hcJKq hJ hK hL
    hT hRp hcs has hbs hMx (by omega)
  have hub : X.ub = 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) := rfl
  rw [← hub] at hsum
  set lq := Nat.log 2 (X.S.q + 1)
  set lH := Nat.log 2 X.S.H
  have hMp : (X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1) ≤
      2 ^ (X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)) := by
    rw [pow_add, pow_add, pow_add]
    have e1 : X.cfg.cJ + 1 ≤ 2 ^ X.cfg.cJ := Nat.lt_two_pow_self
    have e2 : X.cfg.cK + 1 ≤ 2 ^ X.cfg.cK := Nat.lt_two_pow_self
    have e3 : X.S.q + 1 ≤ 2 ^ (lq + 1) := (Nat.lt_pow_succ_log_self (by norm_num) _).le
    have e4 : X.S.H + 1 ≤ 2 ^ (lH + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    gcongr
  set γ := X.cfg.cJ + X.cfg.cK + (lq + 1) + (lH + 1)
  have hYp : 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
      A ^ (X.S.kp + 6)) ≤ 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by
    have : ((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 ≤ (2 ^ γ) ^ 2 :=
      Nat.pow_le_pow_left hMp 2
    have e1 : A ^ (X.S.kp + 6) = 2 ^ (l * (X.S.kp + 6)) := by rw [hA, ← pow_mul]
    have e2 : (2 ^ γ) ^ 2 = 2 ^ (2 * γ) := by rw [← pow_mul, mul_comm]
    calc 1024 * (((X.cfg.cJ + 1) * (X.cfg.cK + 1) * (X.S.q + 1) * (X.S.H + 1)) ^ 2 *
          A ^ (X.S.kp + 6)) ≤ 1024 * ((2 ^ γ) ^ 2 * A ^ (X.S.kp + 6)) := by gcongr
      _ = 2 ^ 10 * 2 ^ (2 * γ) * 2 ^ (l * (X.S.kp + 6)) := by rw [e1, e2]; ring
      _ = 2 ^ (10 + 2 * γ + l * (X.S.kp + 6)) := by rw [← pow_add, ← pow_add]
  obtain ⟨hexp, hw16⟩ := exp_bound X.S.b l X.S.kp X.S.G.bQ X.S.G.bF lH lq X.cfg.cJ X.cfg.cK hl1 hb
  have hw : X.w = X.S.b * l := rfl
  refine ⟨lt_of_le_of_lt (hsum.trans hYp) ?_, by rw [hw]; exact hw16⟩
  exact Nat.pow_lt_pow_right (by norm_num) (by rw [hw]; omega)

/-- The stored words fit: `W < 2^(w-2)`. -/
theorem W_bound (X : QCtx) (hw : 4 ≤ X.w) : X.W < 2 ^ (X.w - 2) := by
  have h1 : X.W * X.w < 2 ^ X.w := by
    have := X.hsto.1
    have h2 := (X.mP 0).isLt
    unfold QCtx.W QCtx.ws; rw [← this]; exact h2
  have h3 : 2 ^ X.w = 2 ^ (X.w - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  by_contra h
  push Not at h
  have : 2 ^ (X.w - 2) * 4 ≤ X.W * X.w := Nat.mul_le_mul h hw
  omega

/-- Everything we address or read is `< 2^(w-1)`. -/
theorem big_bound (X : QCtx) (hS : X.S.OK) :
    X.gb + X.ub * (4 * X.Mx + 1) + 32 * (X.JJ * X.KK * X.LL + X.cs.length + X.JJ) + X.JJ +
      X.KK + X.LL + X.TT + 2 * X.Rp + X.n + X.KK * X.LL + 200 < 2 ^ (X.w - 1) ∧ 16 ≤ X.w := by
  obtain ⟨h1, hw⟩ := poly_bound X hS
  have h2 := W_bound X (by omega)
  have e1 : 2 ^ (X.w - 2) = 2 ^ (X.w - 3) * 2 := by
    rw [← pow_succ]; congr 1; omega
  have e2 : 2 ^ (X.w - 1) = 2 ^ (X.w - 2) * 2 := by
    rw [← pow_succ]; congr 1; omega
  refine ⟨?_, hw⟩
  unfold QCtx.gb
  omega

/-! ### The query memory -/

theorem storedWords_eq (X : QCtx) (hw : 0 < X.w) :
    storedWords X.w (storedLength X.mP) = X.W := by
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  rw [hL]; unfold storedWords
  apply Nat.div_eq_of_lt_le
  · rw [Nat.mul_comm]; omega
  · rw [Nat.succ_mul]; omega

theorem z0e (X : QCtx) (k : ℕ) : X.Z0.e k = (X.m0 (k : ℤ)).toInt := rfl

theorem z0e_stored (X : QCtx) (hw : 0 < X.w) (a : ℕ) (ha : a < X.W) :
    X.Z0.e (a + 1) = (iv X.w (X.ws.getD a 0)).toInt := by
  rw [z0e]
  congr 1
  have hW := storedWords_eq X hw
  have hL : storedLength X.mP = X.W * X.w := X.hsto.1
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_pos (by rw [hW]; omega)]
  have ht : ((a : ℤ) + 1).toNat - 1 = a := by omega
  have h2 : X.mP ((a : ℤ) + 1) = iv X.w (X.ws.getD a 0) := X.hsto.2 a ha
  rw [ht, h2]
  have hlt : (BitVec.ofInt X.w (X.ws.getD a 0)).toNat < 2 ^ (storedLength X.mP - a * X.w) := by
    refine lt_of_lt_of_le (BitVec.isLt _) (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hL]
    have : (a + 1) * X.w ≤ X.W * X.w := Nat.mul_le_mul_right _ ha
    rw [Nat.succ_mul] at this
    omega
  rw [Nat.mod_eq_of_lt hlt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem z0e_query (X : QCtx) (hw : 0 < X.w) (j : ℕ) :
    X.Z0.e (X.W + 1 + j) = (iv X.w (X.qi.getD j 0)).toInt := by
  rw [z0e]
  congr 1
  have hW := storedWords_eq X hw
  unfold QCtx.m0 queryMemory
  push_cast
  rw [if_neg (by omega), if_neg (by omega), if_neg (by rw [hW]; omega), hW]
  have ht : ((X.W : ℤ) + 1 + j).toNat - 1 - X.W = j := by omega
  rw [ht]

theorem qi_length (X : QCtx) : X.qi.length = 3 + X.as'.length + X.bs'.length + X.cs.length := by
  simp [QCtx.qi, queryInput]; ring

theorem z0e_fresh (X : QCtx) (hw : 0 < X.w) (k : ℕ) (hk : X.gb ≤ k) : X.Z0.e k = 0 := by
  have : k = X.W + 1 + (k - X.W - 1) := by unfold QCtx.gb at hk; omega
  rw [this, z0e_query X hw]
  have hq := qi_length X
  rw [List.getD_eq_default _ _ (by unfold QCtx.gb at hk; omega)]
  simp

theorem toInt_small {w : ℕ} (hw : 0 < w) {x : ℤ} (h : |x| < 2 ^ (w - 1)) : (iv w x).toInt = x :=
  toInt_iv' hw (by linarith [neg_abs_le x]) (lt_of_le_of_lt (le_abs_self x) h)

end RS3_QT_t2.QR2

namespace RS3_QT_t2.QB

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

theorem rootP_le_sq (n u v : ℕ) (hv : 0 < v) (huv : u ≤ 2 * v) :
    RecoveryStorage3SUM.Variant.rootP n u v ≤ (n + 2) ^ 2 := by
  unfold RecoveryStorage3SUM.Variant.rootP RecoveryStorage3SUM.Variant.iroot
  set r := Nat.findGreatest (fun r => r ^ v ≤ n ^ u) (n ^ u)
  have hr : r ^ v ≤ n ^ u :=
    Nat.findGreatest_spec (P := fun r => r ^ v ≤ n ^ u) (m := 0) (Nat.zero_le _)
      (by simp [Nat.pos_iff_ne_zero.mp hv])
  by_contra h
  push Not at h
  have h1 : ((n + 2) ^ 2) ^ v < r ^ v := Nat.pow_lt_pow_left h (by omega)
  have h2 : n ^ u ≤ (n + 2) ^ (2 * v) :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) huv)
  rw [← pow_mul] at h1
  omega

theorem p_mem (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) (j : Fin X.JJ) :
    Nat.Prime (runs j).1 ∧ X.Rp ≤ (runs j).1 ∧ (runs j).1 < 2 * X.Rp := by
  have hwf := X.hwf
  rw [hst] at hwf
  have h := hwf.2.2.2.2.1 j
  simp only [RecoveryStorage3SUM.Param.passingAttemptsP, Finset.mem_filter,
    RecoveryStorage3SUM.Param.attemptSpaceP, Finset.mem_product,
    RecoveryStorage3SUM.Param.primeSpaceP, Finset.mem_Ico] at h
  exact ⟨h.1.1.2, h.1.1.1.1, h.1.1.1.2⟩

/-- All the width facts used by the bucket phase. -/
theorem bounds (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (j : ℕ) (hj : j < X.JJ)
    (p : ℕ) (hp : p < 2 * X.Rp) (hW : 7 + X.n ≤ X.W) :
    (∀ m ≤ 3 * (p + X.n) + 2, X.cell (X.gRun j) m < 2 ^ (X.w - 1)) ∧
    X.Mx < 2 ^ (X.w - 1) ∧ Win X.w j ∧ 8 + X.n ≤ X.gb ∧ 8 ≤ X.w ∧ X.gRun j < X.ub := by
  obtain ⟨hc, hac, -, -, -, -, -, -, hb⟩ := hS
  subst hXS
  have hn : X.as.length = X.n := X.hleg.as_length
  set n := X.n with hn_def
  set L := Nat.log 2 (n + 2) + 1 with hL
  set E := 2 ^ L with hE
  have hEn : n + 2 < E := Nat.lt_pow_succ_log_self (by norm_num) _
  have hE2 : 2 ≤ E := by omega
  have hE1 : 1 ≤ E := by omega
  have hLE : L < E := Nat.lt_two_pow_self
  have hL1 : 1 ≤ L := by omega
  have hlgX : RecoveryStorage3SUM.Variant.lg X.as.length = L := by
    rw [hn]; rfl
  have hw : 2 ^ X.w = E ^ X.S.b := by
    show 2 ^ (X.S.b * L) = _
    rw [mul_comm, pow_mul]
  have hwL : X.w = X.S.b * L := rfl
  clear_value E L
  set γ := X.S.cfg.cJ + X.S.cfg.cK + Nat.log 2 (X.S.q + 1) + Nat.log 2 X.S.H + X.S.kp + 20 with hγ
  set T := E ^ γ with hT
  have hpow : ∀ a, a ≤ γ → E ^ a ≤ T := fun a ha => Nat.pow_le_pow_right hE1 ha
  have hc2 : ∀ c : ℕ, c < E ^ c := fun c =>
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hE2 c)
  -- individual bounds
  have hJJ : X.JJ ≤ T := by
    show X.S.cfg.cJ * RecoveryStorage3SUM.Variant.lg X.as.length ≤ T
    rw [hlgX]
    calc X.S.cfg.cJ * L ≤ E ^ X.S.cfg.cJ * E ^ 1 :=
          Nat.mul_le_mul (hc2 _).le (by simpa using hLE.le)
      _ = E ^ (X.S.cfg.cJ + 1) := by rw [pow_add]
      _ ≤ T := hpow _ (by omega)
  have hKK : X.KK ≤ T := by
    show X.S.cfg.cK * RecoveryStorage3SUM.Variant.lg X.as.length ≤ T
    rw [hlgX]
    calc X.S.cfg.cK * L ≤ E ^ X.S.cfg.cK * E ^ 1 :=
          Nat.mul_le_mul (hc2 _).le (by simpa using hLE.le)
      _ = E ^ (X.S.cfg.cK + 1) := by rw [pow_add]
      _ ≤ T := hpow _ (by omega)
  have hsq : (n + 2) ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hEn.le 2
  have hLL : X.LL ≤ T := by
    show 6 * (max 1 (RecoveryStorage3SUM.Variant.rootP X.as.length (X.S.cfg.c - 2 * X.S.cfg.a)
      (2 * X.S.cfg.c)) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 2) ≤ T
    rw [hlgX, hn]
    have hr := rootP_le_sq n (X.S.cfg.c - 2 * X.S.cfg.a) (2 * X.S.cfg.c) (by omega) (by omega)
    have hm : max 1 (RecoveryStorage3SUM.Variant.rootP n (X.S.cfg.c - 2 * X.S.cfg.a)
        (2 * X.S.cfg.c)) ≤ E ^ 2 := by
      apply max_le _ (hr.trans hsq); exact Nat.one_le_pow _ _ (by omega)
    have h6 : 6 ≤ E ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hE2 3)
    have hL2 : L ^ 2 ≤ E ^ 2 := Nat.pow_le_pow_left hLE.le 2
    calc 6 * (max 1 _ * L ^ 2) ≤ E ^ 3 * (E ^ 2 * E ^ 2) :=
          Nat.mul_le_mul h6 (Nat.mul_le_mul hm hL2)
      _ = E ^ 7 := by rw [← pow_add, ← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hRp : X.Rp ≤ E ^ 5 := by
    show RecoveryStorage3SUM.Variant.rootP X.as.length (3 * X.S.cfg.c + 2 * X.S.cfg.a)
      (2 * X.S.cfg.c) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 3 ≤ E ^ 5
    rw [hlgX, hn]
    have hr := rootP_le_sq n (3 * X.S.cfg.c + 2 * X.S.cfg.a) (2 * X.S.cfg.c) (by omega) (by omega)
    calc _ ≤ E ^ 2 * E ^ 3 := Nat.mul_le_mul (hr.trans hsq) (Nat.pow_le_pow_left hLE.le 3)
      _ = E ^ 5 := by rw [← pow_add]
  have hpT : p ≤ T := by
    have : 2 * E ^ 5 ≤ E ^ 6 := by rw [pow_succ]; rw [mul_comm]; exact Nat.mul_le_mul_left _ hE2
    exact le_trans (by omega) (le_trans this (hpow _ (by omega)))
  have hnT : n + 2 ≤ T := le_trans hEn.le (by simpa using hpow 1 (by omega))
  have hq : X.S.q + 1 < E ^ (Nat.log 2 (X.S.q + 1) + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_left hE2 _)
  have hcs : X.cs.length ≤ T := by
    have h1 := X.hq.cs_length
    calc X.cs.length ≤ X.S.q * n := h1
      _ ≤ E ^ (Nat.log 2 (X.S.q + 1) + 1) * E ^ 1 :=
          Nat.mul_le_mul (by omega) (by simp; omega)
      _ = E ^ (Nat.log 2 (X.S.q + 1) + 2) := by rw [← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hH : X.S.H < E ^ (Nat.log 2 X.S.H + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_left hE2 _)
  have hMx : X.Mx ≤ T := by
    show X.S.H * (n + 2) ^ X.S.kp ≤ T
    calc X.S.H * (n + 2) ^ X.S.kp ≤ E ^ (Nat.log 2 X.S.H + 1) * E ^ X.S.kp :=
          Nat.mul_le_mul hH.le (Nat.pow_le_pow_left hEn.le _)
      _ = E ^ (Nat.log 2 X.S.H + 1 + X.S.kp) := by rw [← pow_add]
      _ ≤ T := hpow _ (by omega)
  have hA' : X.as'.length ≤ n := by
    rw [← List.toFinset_card_of_nodup X.hq.as'_nodup, ← hn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.as'_subset x hx
  have hB' : X.bs'.length ≤ n := by
    have hbn : X.bs.length = n := X.hleg.bs_length
    rw [← List.toFinset_card_of_nodup X.hq.bs'_nodup, ← hbn]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.bs'_subset x hx
  -- the big power
  have hT1 : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hbig : 1024 * T ^ 5 ≤ 2 ^ X.w := by
    have hb' : γ * 5 + 10 ≤ X.S.b := by
      unfold b0 at hb; omega
    rw [hw]
    calc 1024 * T ^ 5 ≤ E ^ 10 * T ^ 5 :=
          Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left hE2 10))
      _ = E ^ (γ * 5 + 10) := by rw [pow_add, pow_mul, mul_comm]
      _ ≤ E ^ X.S.b := Nat.pow_le_pow_right hE1 hb'
  have hw8 : 8 ≤ X.w := by
    rw [hwL]
    have : 8 ≤ X.S.b := by unfold b0 at hb; omega
    exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
  have hwpow : 2 ^ X.w = 2 * 2 ^ (X.w - 1) := by
    rw [← pow_succ']; congr 1; omega
  -- W from the stored header
  have hWw : X.W * X.w < 2 ^ X.w := by
    have h0 := X.hsto.1
    have := (X.mP 0).isLt
    show X.ws.length * X.w < _
    unfold QCtx.ws; rw [← h0]; exact this
  have hW8 : 8 * X.W < 2 ^ X.w := lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hw8) hWw
  -- ub
  have hub : X.ub ≤ 8 * T ^ 4 := by
    show 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL) ≤ 8 * T ^ 4
    have h1 : X.cs.length * X.KK * X.LL ≤ T ^ 3 := by
      calc X.cs.length * X.KK * X.LL ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul hcs hKK) hLL
        _ = T ^ 3 := by ring
    have h2 : X.JJ * (2 + X.cs.length * X.KK * X.LL) ≤ T * (2 + T ^ 3) :=
      Nat.mul_le_mul hJJ (by omega)
    have h3 : T ≤ T ^ 4 := Nat.le_self_pow (by norm_num) _
    have h4 : 1 ≤ T ^ 4 := Nat.one_le_pow _ _ (by omega)
    have h5 : T * (2 + T ^ 3) = 2 * T + T ^ 4 := by ring
    omega
  have hR : X.gRun j < X.ub := by
    show 4 + j * (2 + X.cs.length * X.KK * X.LL) < 5 + X.JJ * (2 + X.cs.length * X.KK * X.LL)
    have : j * (2 + X.cs.length * X.KK * X.LL) ≤ X.JJ * (2 + X.cs.length * X.KK * X.LL) :=
      Nat.mul_le_mul_right _ hj.le
    omega
  refine ⟨?_, ?_, ?_, ?_, hw8, hR⟩
  · intro m hm
    show X.W + 4 + X.as'.length + X.bs'.length + X.cs.length + X.gRun j + X.ub * m < _
    have hm' : m ≤ 8 * T := by omega
    have h1 : X.ub * m ≤ 8 * T ^ 4 * (8 * T) := Nat.mul_le_mul hub hm'
    have h2 : 8 * T ^ 4 * (8 * T) = 64 * T ^ 5 := by ring
    have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
    have h4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
    omega
  · have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
    omega
  · unfold Win
    have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
    have h4 : 1 ≤ T ^ 5 := Nat.one_le_pow _ _ (by omega)
    omega
  · show 8 + n ≤ X.W + 4 + X.as'.length + X.bs'.length + X.cs.length
    omega

theorem ws_ok (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr) :
    7 + X.n ≤ X.W ∧ ∀ t < X.n, X.ws.getD (7 + t) 0 = (Bsort X).getD t 0 := by
  have hcard : X.bs.toFinset.card = X.n := by
    rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]
  have hlen : (Bsort X).length = X.n := by
    unfold Bsort; rw [Finset.length_sort, hcard]
  have hws : X.ws = ([2, (X.as.length : ℤ), (X.JJ : ℤ), (X.KK : ℤ), (X.LL : ℤ), (X.TT : ℤ),
      (Rl.length : ℤ)] ++ Bsort X) ++ (Rl ++ ((List.finRange X.JJ).flatMap fun j =>
        [((runs j).1 : ℤ)] ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            ((RecoveryStorage3SUM.Adaptive.part ((runs j).2 k) i).card : ℤ) ::
              (RecoveryStorage3SUM.Adaptive.part ((runs j).2 k) i).sort (· ≤ ·)) ++
          ((List.finRange X.KK).flatMap fun k => (List.finRange X.LL).flatMap fun i =>
            let ws := RecoveryStorage3SUM.FN.storedList (2 * (runs j).1) (X.cfg.T X.as.length) X.cfg.D
              (RecoveryStorage3SUM.Variant.gMap X.bs.toFinset Rl.toFinset (runs j) k i) (dr (j, k, i))
            (ws.length : ℤ) :: ws))) := by
    unfold QCtx.ws; rw [hst]; simp only [RecoveryStorage3SUM.Variant.storedWords, List.append_assoc]
    rfl
  constructor
  · unfold QCtx.W; rw [hws]; simp only [List.length_append, hlen]; simp
  · intro t ht
    rw [hws, List.getD_append _ _ _ _ (by simp [hlen]; omega), List.getD_append_right _ _ _ _ (by simp)]
    congr 1; simp

end RS3_QT_t2.QB

namespace RS3_QT_t2.QTC

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

/-! ## Cells -/

theorem ub_pos (X : QCtx) : 0 < X.ub := by unfold QCtx.ub; omega

theorem cell_inj (X : QCtx) (k m m' : ℕ) (h : X.cell k m = X.cell k m') : m = m' := by
  unfold QCtx.cell at h
  exact Nat.eq_of_mul_eq_mul_left (ub_pos X) (by omega)

theorem cell_ne (X : QCtx) {k k' : ℕ} (m m' : ℕ) (hk : k < X.ub) (hk' : k' < X.ub) (h : k ≠ k') :
    X.cell k m ≠ X.cell k' m' := by
  unfold QCtx.cell; intro heq
  have h1 : k + X.ub * m = k' + X.ub * m' := by omega
  have h2 := congrArg (· % X.ub) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h2
  exact h h2

theorem cell_ge (X : QCtx) (k m : ℕ) : X.gb ≤ X.cell k m := by unfold QCtx.cell; omega

theorem cell_cast (X : QCtx) (k m : ℕ) :
    ((X.cell k m : ℕ) : ℤ) = (m : ℤ) * X.ub + (X.gb + k) := by
  unfold QCtx.cell; push_cast; ring

theorem gRun_lt (X : QCtx) {j : ℕ} (hj : j < X.JJ) : X.gRun j + 2 ≤ X.ub := by
  unfold QCtx.gRun QCtx.ub
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

/-- The marks region of every target is a valid region id. -/
theorem tg0_lt (X : QCtx) {j i : ℕ} (hj : j < X.JJ) (hi : i < X.cs.length) :
    tg0 X j i + X.KK * X.LL < X.ub := by
  unfold tg0 QCtx.gRun QCtx.ub
  have h1 : i * X.KK * X.LL + X.KK * X.LL ≤ X.cs.length * X.KK * X.LL := by
    have : (i + 1) * X.KK * X.LL ≤ X.cs.length * X.KK * X.LL :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hi)
    rw [Nat.succ_mul, Nat.add_mul] at this; exact this
  have : j * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
      X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hj
  omega

theorem tg0_ge (X : QCtx) (j i : ℕ) : X.gRun j + 2 ≤ tg0 X j i := by unfold tg0; omega

theorem gRun_ge (X : QCtx) (j : ℕ) : 4 ≤ X.gRun j := by unfold QCtx.gRun; omega

/-! ## Linked lists -/

theorem llist_frame (e e' : ℕ → ℤ) (nx : ℕ → ℕ) : ∀ f h,
    (∀ u ∈ llist e nx h f, e' (nx u) = e (nx u)) → llist e' nx h f = llist e nx h f := by
  intro f
  induction f with
  | zero => intro h _; rfl
  | succ f ih =>
    intro h hf
    simp only [llist] at hf ⊢
    split_ifs with h0
    · rfl
    · rw [if_neg h0] at hf
      have h1 := hf _ List.mem_cons_self
      rw [h1, ih _ (fun u hu => hf u (List.mem_cons_of_mem _ hu))]

/-! ## Frames -/

section frames

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem varsOK_fr (g : ℕ) {Z Z' : ZS} (h : VarsOK X Rl g Z)
    (hv : ∀ y : Fin NV, (y : ℕ) < 14 → Z'.v y = Z.v y) (hg : Z'.v vGK = g) : VarsOK X Rl g Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, -⟩ := h
  exact ⟨by rw [hv vN (by decide)]; exact h1, by rw [hv vW (by decide)]; exact h2,
    by rw [hv vQB (by decide)]; exact h3, by rw [hv vNA (by decide)]; exact h4,
    by rw [hv vNB (by decide)]; exact h5, by rw [hv vNC (by decide)]; exact h6,
    by rw [hv vJJ (by decide)]; exact h7, by rw [hv vKK (by decide)]; exact h8,
    by rw [hv vLL (by decide)]; exact h9, by rw [hv vTT (by decide)]; exact h10,
    by rw [hv vSS (by decide)]; exact h11, by rw [hv vMX (by decide)]; exact h12,
    by rw [hv vGB (by decide)]; exact h13, by rw [hv vUB (by decide)]; exact h14, hg⟩

/-- `MemOK` depends on the stored region, regions `0..2`, the regions `≥ g` and three arrays. -/
theorem memOK_fr (g : ℕ) {e e' : ℕ → ℤ} {a a' : Fin NA → ℕ → ℤ}
    (h : MemOK X Rl runs dr g e a)
    (hlo : ∀ q, q < X.gb → e' q = e q)
    (hreg : ∀ k m, (k < 3 ∨ g ≤ k) → e' (X.cell k m) = e (X.cell k m))
    (ha0 : a' aOFFP = a aOFFP) (ha1 : a' aOFFT = a aOFFT) (ha2 : a' aPR = a aPR) :
    MemOK X Rl runs dr g e' a' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨fun k hk hk' => (hlo k hk').trans (h1 k hk hk'), fun j => by rw [ha2]; exact h2 j,
    fun j k i => by rw [ha0, ha1]; exact h3 j k i, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_,
    fun k hk hk' m => by rw [hreg k m (Or.inr hk)]; exact h7 k hk hk' m, h8⟩
  · rw [hreg 0 _ (Or.inl (by decide))]; exact h4 v hv
  · rw [hreg 1 _ (Or.inl (by decide))]; exact h5 v hv
  · rw [hreg 2 _ (Or.inl (by decide))]; exact h6 v hv

theorem memOK_mono {g g' : ℕ} {e : ℕ → ℤ} {a : Fin NA → ℕ → ℤ} (h : MemOK X Rl runs dr g e a)
    (hg : g ≤ g') (hg' : g' ≤ X.ub) : MemOK X Rl runs dr g' e a := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, fun k hk hk' m => h7 k (by omega) hk' m, hg'⟩

theorem bitOK_fr {e e' : ℕ → ℤ} (h : BitOK X Rl e)
    (hreg : ∀ k m, k < 3 → e' (X.cell k m) = e (X.cell k m)) : BitOK X Rl e' := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun v hv => by rw [hreg 0 _ (by decide)]; exact h1 v hv,
    fun v hv => by rw [hreg 1 _ (by decide)]; exact h2 v hv,
    fun v hv => by rw [hreg 2 _ (by decide)]; exact h3 v hv⟩

theorem bk_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Bk X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j) m) = e (X.cell (X.gRun j) m)) : Bk X runs j e' := by
  intro hj ρ hρ
  obtain ⟨h1, h2⟩ := h hj ρ hρ
  refine ⟨?_, by rw [hreg]; exact h2⟩
  rw [hreg, llist_frame e e' _ _ _ (fun u _ => hreg _)]
  exact h1

theorem cg_fr (j : ℕ) {e e' : ℕ → ℤ} (h : Cg X runs j e)
    (hreg : ∀ m, e' (X.cell (X.gRun j + 1) m) = e (X.cell (X.gRun j + 1) m)) : Cg X runs j e' :=
  fun hj r hr => by rw [hreg]; exact h hj r hr

theorem stampBd_fr (s : ℕ) {e e' : ℕ → ℤ} (h : StampBd X s e)
    (hreg : ∀ m, e' (X.cell 3 m) = e (X.cell 3 m)) : StampBd X s e' :=
  fun m => by rw [hreg]; exact h m

/-- The variables read by `TCom`. -/
def TV (y : Fin NV) : Prop :=
  (y : ℕ) = 17 ∨ (y : ℕ) = 19 ∨ (y : ℕ) = 20 ∨ (y : ℕ) = 22 ∨ (y : ℕ) = 23 ∨ (y : ℕ) = 24 ∨
    (y : ℕ) = 25 ∨ (y : ℕ) = 31 ∨ (y : ℕ) = 32 ∨ (y : ℕ) = 39

/-- `TCom` depends on the `TV` variables, `ANS`, and regions `0..3`, `gRun j`, `gRun j + 1`. -/
theorem tcom_fr (j : Fin X.JJ) (i : ℕ) {Z Z' : ZS} (h : TCom X Rl runs dr j i Z)
    (hv : ∀ y : Fin NV, TV y → Z'.v y = Z.v y)
    (hreg : ∀ k m, (k < 4 ∨ k = X.gRun j ∨ k = X.gRun j + 1) → Z'.e (X.cell k m) = Z.e (X.cell k m))
    (ha : Z'.a aANS = Z.a aANS) : TCom X Rl runs dr j i Z' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  have v : ∀ y : Fin NV, TV y → Z'.v y = Z.v y := hv
  refine ⟨stampBd_fr X _ h1 (fun m => hreg 3 m (Or.inl (by decide))),
    fun i' hi' => by rw [ha]; exact h2 i' hi',
    by rw [v vJ (by unfold TV; decide)]; exact h3, by rw [v vONE (by unfold TV; decide)]; exact h4,
    bk_fr X runs j h5 (fun m => hreg _ m (Or.inr (Or.inl rfl))),
    cg_fr X runs j h6 (fun m => hreg _ m (Or.inr (Or.inr rfl))),
    by rw [v vI (by unfold TV; decide)]; exact h7, by rw [v vONE2 (by unfold TV; decide)]; exact h8,
    bitOK_fr X Rl h9 (fun k m hk => hreg k m (Or.inl (by omega))),
    by rw [v vC (by unfold TV; decide)]; exact h10, by rw [v vP (by unfold TV; decide)]; exact h11,
    by rw [v vR (by unfold TV; decide)]; exact h12, by rw [v vGW (by unfold TV; decide)]; exact h13,
    by rw [v vMW (by unfold TV; decide)]; exact h14, by rw [v vKL (by unfold TV; decide)]; exact h15⟩

theorem discList_fr (D : Finset ℤ) {Z Z' : ZS} (h : DiscList D Z) (hv : Z'.v vND = Z.v vND)
    (ha : ∀ t, Z'.a aDISC t = Z.a aDISC t) : DiscList D Z' := by
  obtain ⟨l, h1, h2, h3, h4⟩ := h
  exact ⟨l, h1, h2, by rw [hv]; exact h3, fun t ht => by rw [ha]; exact h4 t ht⟩

theorem marks_fr (g : ℕ) (D : Finset ℤ) {e e' : ℕ → ℤ} (h : Marks X g D e)
    (hreg : ∀ m, e' (X.cell g m) = e (X.cell g m)) : Marks X g D e' :=
  fun m => by rw [hreg]; exact h m

theorem freshTo_fr (g g₁ : ℕ) {e e' : ℕ → ℤ} (h : FreshTo X g g₁ e)
    (hreg : ∀ k m, g ≤ k → k < g₁ → e' (X.cell k m) = e (X.cell k m)) : FreshTo X g g₁ e' :=
  fun k hk hk' m => by rw [hreg k m hk hk']; exact h k hk hk' m

end frames

end RS3_QT_t2.QTC

namespace RS3_QT_t2
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

section pure

variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem part_sub {A : Finset ℤ} {L : ℕ} (π : A → Fin L) (i : Fin L) : part π i ⊆ A := by
  intro a ha
  unfold part at ha
  rw [Finset.mem_image] at ha
  obtain ⟨x, -, rfl⟩ := ha
  exact x.2

theorem discOne_props (j : Fin X.JJ) (r : ℕ) (k : Fin X.KK) (i : Fin X.LL) :
    discOne X Rl runs dr j r k i ⊆ X.as.toFinset ∧ (discOne X Rl runs dr j r k i).card ≤ 1 := by
  unfold discOne
  split
  · simp
  · split_ifs
    · split
      · rename_i ab hab
        have hmem : ab ∈ partPairs (part ((runs j).2 k) i) X.bs.toFinset :=
          List.mem_of_getElem? hab
        unfold partPairs at hmem
        rw [List.mem_flatMap] at hmem
        obtain ⟨a, ha, hb⟩ := hmem
        rw [List.mem_map] at hb
        obtain ⟨b, -, rfl⟩ := hb
        rw [Finset.mem_sort] at ha
        refine ⟨?_, by simp⟩
        intro x hx
        rw [Finset.mem_singleton] at hx
        subst hx
        exact part_sub _ _ ha
      · simp
    · simp

theorem discK_props (j : Fin X.JJ) (r u : ℕ) :
    discK X Rl runs dr j r u ⊆ X.as.toFinset ∧ (discK X Rl runs dr j r u).card ≤ X.KK * X.LL := by
  constructor
  · intro a ha
    simp only [discK, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha
    obtain ⟨k, i, hi⟩ := ha
    split_ifs at hi
    · exact (discOne_props X Rl runs dr j r k i).1 hi
    · simp at hi
  · unfold discK
    refine (Finset.card_biUnion_le).trans ?_
    have h1 : ∀ k : Fin X.KK, (Finset.univ.biUnion fun i : Fin X.LL =>
        if (k : ℕ) * X.LL + i < u then discOne X Rl runs dr j r k i else ∅).card ≤ X.LL := by
      intro k
      refine (Finset.card_biUnion_le).trans ?_
      have h2 : ∀ i : Fin X.LL, (if (k : ℕ) * X.LL + i < u then discOne X Rl runs dr j r k i
          else ∅).card ≤ 1 := by
        intro i
        split_ifs
        · exact (discOne_props X Rl runs dr j r k i).2
        · simp
      exact (Finset.sum_le_sum fun i _ => h2 i).trans (by simp)
    exact (Finset.sum_le_sum fun k _ => h1 k).trans (by simp)

theorem abs_le_Mx (a : ℤ) (ha : a ∈ X.as.toFinset) : |a| ≤ (X.Mx : ℤ) := by
  have := X.hleg.as_bounded a (List.mem_toFinset.mp ha)
  unfold PolyBounded at this
  unfold QCtx.Mx; push_cast; exact this

theorem n_le (X : QCtx) : X.n ≤ 2 * X.Mx + 1 := by
  have h1 : X.bs.toFinset ⊆ Finset.Icc (-(X.Mx : ℤ)) X.Mx := by
    intro b hb
    rw [List.mem_toFinset] at hb
    have := X.hleg.bs_bounded b hb
    unfold PolyBounded at this
    rw [Finset.mem_Icc]
    have h : |b| ≤ (X.Mx : ℤ) := by unfold QCtx.Mx; push_cast; exact this
    exact abs_le.mp h
  have h2 := Finset.card_le_card h1
  rw [List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length, Int.card_Icc] at h2
  omega

theorem cntA_le (p r : ℕ) (a : ℤ) : cntA X p r a ≤ X.n := by
  unfold cntA bucketIdx
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_range, List.toFinset_card_of_nodup X.hleg.bs_nodup, X.hleg.bs_length]

theorem sum_list (l : List ℤ) (hl : l.Nodup) (f : ℤ → ℕ) (T : ℤ) :
    (l.map fun a => if a < T then (f a : ℤ) else 0).sum =
      ((∑ a ∈ l.toFinset.filter (· < T), f a : ℕ) : ℤ) := by
  rw [← List.sum_toFinset _ hl, Finset.sum_filter]; push_cast; rfl

theorem sum_list_le (l : List ℤ) (f : ℤ → ℕ) (T : ℤ) (B : ℕ) (hB : ∀ a, f a ≤ B) :
    0 ≤ (l.map fun a => if a < T then (f a : ℤ) else 0).sum ∧
    (l.map fun a => if a < T then (f a : ℤ) else 0).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := hB a
    split_ifs <;> push_cast <;> constructor <;> nlinarith [ih.1, ih.2]

theorem lt_succ_filter (D : Finset ℤ) (v : ℤ) : D.filter (· < v + 1) = D.filter (· ≤ v) := by
  ext a; simp only [Finset.mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩

theorem sLE_mono (D : Finset ℤ) (p r : ℕ) {u v : ℤ} (h : u ≤ v) :
    sLE X D p r u ≤ sLE X D p r v :=
  Finset.sum_le_sum_of_subset (fun a ha => by
    simp only [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.trans h⟩)

theorem aStar_eq (D : Finset ℤ) (p r : ℕ) (htot : ¬ (∑ a ∈ D, cntA X p r a) ≤ X.LL) (h : ℤ)
    (h1 : sLE X D p r (h - 1) < X.LL) (h2 : X.LL ≤ sLE X D p r h) : aStar X D p r = h := by
  have hD : h ∈ D := by
    by_contra hn
    have : D.filter (· ≤ h) = D.filter (· ≤ h - 1) := by
      ext a; simp only [Finset.mem_filter]; constructor
      · rintro ⟨ha, hle⟩
        refine ⟨ha, ?_⟩
        have : a ≠ h := fun e => hn (e ▸ ha)
        omega
      · rintro ⟨ha, hle⟩; exact ⟨ha, by omega⟩
    unfold sLE at h1 h2; rw [this] at h2; omega
  have hmem : h ∈ D.filter fun v => X.LL ≤ sLE X D p r v := Finset.mem_filter.mpr ⟨hD, h2⟩
  unfold aStar
  rw [if_neg htot, dif_pos ⟨h, hmem⟩]
  apply le_antisymm (Finset.min'_le _ _ hmem)
  apply Finset.le_min'
  intro v hv
  rw [Finset.mem_filter] at hv
  by_contra hlt
  push Not at hlt
  have := sLE_mono X D p r (show v ≤ h - 1 by omega)
  omega

theorem aStar_tot (D : Finset ℤ) (p r : ℕ) (htot : (∑ a ∈ D, cntA X p r a) ≤ X.LL) :
    aStar X D p r = X.Mx + 1 := by
  unfold aStar; rw [if_pos htot]

theorem sLE_low (D : Finset ℤ) (p r : ℕ) (hD : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) :
    sLE X D p r (-(X.Mx : ℤ) - 1) = 0 := by
  unfold sLE
  apply Finset.sum_eq_zero
  intro a ha
  rw [Finset.mem_filter] at ha
  have := abs_le.mp (hD a ha.1)
  omega

theorem sLE_high (D : Finset ℤ) (p r : ℕ) (hD : ∀ a ∈ D, |a| ≤ (X.Mx : ℤ)) :
    sLE X D p r X.Mx = ∑ a ∈ D, cntA X p r a := by
  unfold sLE
  congr 1
  apply Finset.filter_true_of_mem
  intro a ha
  exact (abs_le.mp (hD a ha)).2

end pure

def clrBody : HS := seqs [.aget 40 aDISC 28, .add 41 40 vMX, .mul 41 41 vUB, .add 41 41 vGB,
  .add 41 41 vGK, .setc 42 0, .eset 41 42]
def clrPass : HS := forLoop 28 vND 29 30 clrBody

def sb1 : HS := seqs [.aget 40 aDISC 28, .sub 42 vR 40]
def sb2 : HS := resHS 43 42 vP 47
def sb3 : HS := seqs [.setc 48 3, .mul 48 48 43, .add 48 48 vONE, .mul 48 48 vUB, .add 48 48 49,
  .eget 44 48, .sub 41 40 45, .ite 41 (.add 46 46 44) .skip]
def sumBody : HS := .seq sb1 (.seq sb2 sb3)
def sumPass : HS := .seq (.setc 46 0) (forLoop 28 vND 29 30 sumBody)

abbrev SCp (y : Fin NV) : Prop :=
  y.val = 28 ∨ y.val = 29 ∨ y.val = 30 ∨ (40 ≤ y.val ∧ y.val ≤ 48 ∧ y.val ≠ 45)

theorem clr_wv (y : Fin NV) (hy : ¬ SCp y) : clrBody.wv y = false := by revert y; decide
theorem sum_wv (y : Fin NV) (hy : ¬ SCp y) : sumBody.wv y = false := by revert y; decide
theorem clr_wa (t : Fin NA) : clrBody.wa t = false := by revert t; decide
theorem sum_wa (t : Fin NA) : sumBody.wa t = false := by revert t; decide
theorem sum_we : sumBody.we = false := by decide

theorem clr_e (Z : ZS) : (zsl clrBody Z).e = Function.update Z.e
    ((Z.a aDISC (Z.v 28).toNat + Z.v vMX) * Z.v vUB + Z.v vGB + Z.v vGK).toNat 0 := by
  funext x
  simp [clrBody, seqs, zsl, vMX, vUB, vGB, vGK, Function.update_apply]

theorem clr_zok (w : ℕ) (Z : ZS) (h1 : 0 ≤ Z.v 28) (h2 : Z.v 28 < 2 ^ (w - 1))
    (h3 : Win w (Z.v 28).toNat)
    (h4 : 0 ≤ (Z.a aDISC (Z.v 28).toNat + Z.v vMX) * Z.v vUB + Z.v vGB + Z.v vGK)
    (h5 : (Z.a aDISC (Z.v 28).toNat + Z.v vMX) * Z.v vUB + Z.v vGB + Z.v vGK < 2 ^ (w - 1)) :
    zok w clrBody Z := by
  simp [clrBody, seqs, zok, zsl, vMX, vUB, vGB, vGK]
  exact ⟨⟨h1, h2, h3⟩, h4, h5⟩

theorem sb1_v40 (Z : ZS) : (zsl sb1 Z).v 40 = Z.a aDISC (Z.v 28).toNat := by
  simp [sb1, seqs, zsl, vR]
theorem sb1_v42 (Z : ZS) : (zsl sb1 Z).v 42 = Z.v vR - Z.a aDISC (Z.v 28).toNat := by
  simp [sb1, seqs, zsl, vR]
theorem sb1_v (Z : ZS) (y : Fin NV) (h1 : y ≠ 40) (h2 : y ≠ 42) : (zsl sb1 Z).v y = Z.v y := by
  simp [sb1, seqs, zsl, vR, h1, h2]
theorem sb1_e (Z : ZS) : (zsl sb1 Z).e = Z.e := rfl
theorem sb1_zok (w : ℕ) (Z : ZS) (h1 : 0 ≤ Z.v 28) (h2 : Z.v 28 < 2 ^ (w - 1))
    (h3 : Win w (Z.v 28).toNat) : zok w sb1 Z := by
  simp [sb1, seqs, zok, vR]
  exact ⟨h1, h2, h3⟩

theorem sb3_v46 (Z : ZS) : (zsl sb3 Z).v 46 = if Z.v 40 - Z.v 45 < 0 then
    Z.v 46 + Z.e ((3 * Z.v 43 + Z.v vONE) * Z.v vUB + Z.v 49).toNat else Z.v 46 := by
  simp [sb3, seqs, zsl, vONE, vUB]
  split_ifs <;> simp

theorem sb3_zok (w : ℕ) (Z : ZS) (h1 : 0 ≤ (3 * Z.v 43 + Z.v vONE) * Z.v vUB + Z.v 49)
    (h2 : (3 * Z.v 43 + Z.v vONE) * Z.v vUB + Z.v 49 < 2 ^ (w - 1))
    (h3 : (iv w (Z.v 40 - Z.v 45)).toInt = Z.v 40 - Z.v 45) : zok w sb3 Z := by
  simp [sb3, seqs, zok, zsl, vONE, vUB]
  exact ⟨⟨h1, h2⟩, by simpa [iv] using h3⟩

theorem cell_cast (X : QCtx) (k m : ℕ) :
    ((X.cell k m : ℕ) : ℤ) = (m : ℤ) * X.ub + (X.gb + k) := by
  unfold QCtx.cell; push_cast; ring

structure PCtx (X : QCtx) (j p r : ℕ) (l : List ℤ) (Z : ZS) : Prop where
  nd : Z.v vND = l.length
  disc : ∀ t < l.length, Z.a aDISC t = l.getD t 0
  vr : Z.v vR = r
  vp : Z.v vP = p
  vub : Z.v vUB = X.ub
  vone : Z.v vONE = 1
  base : Z.v 49 = X.gb + X.gRun j
  cnt : ∀ ρ < p, Z.e (X.cell (X.gRun j) (3 * ρ + 1)) = (bucketIdx X p ρ).length

structure NCtx (X : QCtx) (j p r : ℕ) (l : List ℤ) : Prop where
  hw : 0 < X.w
  p0 : 0 < p
  rp : r < p
  la : ∀ a ∈ l, |a| ≤ (X.Mx : ℤ)
  win : ∀ t < l.length, Win X.w t
  len : (l.length : ℤ) < 2 ^ (X.w - 1)
  cell : ∀ m ≤ 3 * p + 2, (X.cell (X.gRun j) m : ℤ) < 2 ^ (X.w - 1)
  big : (p : ℤ) + 4 * X.Mx + 4 < 2 ^ (X.w - 1)
  sb : (l.length : ℤ) * X.n < 2 ^ (X.w - 1)
  lb : (X.LL : ℤ) < 2 ^ (X.w - 1)

abbrev KV (y : Fin NV) : Prop := y.val = 27 ∨ y.val = 25 ∨ y.val = 24 ∨ y.val = 13 ∨ y.val = 19 ∨
  y.val = 49

theorem PCtx.fr {X : QCtx} {j p r : ℕ} {l : List ℤ} {Z Z' : ZS} (P : PCtx X j p r l Z)
    (hv : ∀ y, KV y → Z'.v y = Z.v y) (ha : Z'.a aDISC = Z.a aDISC)
    (he : ∀ ρ < p, Z'.e (X.cell (X.gRun j) (3 * ρ + 1)) = Z.e (X.cell (X.gRun j) (3 * ρ + 1))) :
    PCtx X j p r l Z' :=
  ⟨by rw [hv vND (by decide)]; exact P.nd, fun t ht => by rw [ha]; exact P.disc t ht,
    by rw [hv vR (by decide)]; exact P.vr, by rw [hv vP (by decide)]; exact P.vp,
    by rw [hv vUB (by decide)]; exact P.vub, by rw [hv vONE (by decide)]; exact P.vone,
    by rw [hv 49 (by decide)]; exact P.base, fun ρ hρ => by rw [he ρ hρ]; exact P.cnt ρ hρ⟩

theorem getD_mem (l : List ℤ) (k : ℕ) (hk : k < l.length) : l.getD k 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _

theorem sum_step (X : QCtx) (j p r : ℕ) (l : List ℤ) (N : NCtx X j p r l) (Y : ZS)
    (P : PCtx X j p r l Y) (k : ℕ) (hk : k < l.length) (h28 : Y.v 28 = k)
    (hT : |Y.v 45| ≤ (X.Mx : ℤ) + 1) :
    zok X.w sumBody Y ∧ (zsl sumBody Y).v 46 = Y.v 46 +
      (if l.getD k 0 < Y.v 45 then (cntA X p r (l.getD k 0) : ℤ) else 0) := by
  set a := l.getD k 0 with ha
  have haY : Y.a aDISC (Y.v 28).toNat = a := by rw [h28, Int.toNat_natCast]; exact P.disc k hk
  have hla : |a| ≤ (X.Mx : ℤ) := N.la a (getD_mem l k hk)
  have hla' := abs_le.mp hla
  have hT' := abs_le.mp hT
  have hbig := N.big
  have hp0 : (0 : ℤ) < p := by exact_mod_cast N.p0
  have hrp : (r : ℤ) < p := by exact_mod_cast N.rp
  set Y1 := zsl sb1 Y with hY1
  have e40 : Y1.v 40 = a := by rw [hY1, sb1_v40, haY]
  have e42 : Y1.v 42 = r - a := by rw [hY1, sb1_v42, haY, P.vr]
  have e1 : ∀ y : Fin NV, y ≠ 40 → y ≠ 42 → Y1.v y = Y.v y := fun y h1 h2 => sb1_v Y y h1 h2
  have hY1p : Y1.v vP = p := by rw [e1 vP (by decide) (by decide), P.vp]
  have hY2 : zsl sb2 Y1 = (Y1.setv 43 (Y1.v 42 % Y1.v vP)).setv 47 0 :=
    zsl_res 43 42 vP 47 (by decide) (by decide) (by decide) (by decide) (by decide) Y1
      (by rw [hY1p]; exact hp0)
  set Y2 := zsl sb2 Y1 with hY2def
  set ρ := residue p ((r : ℤ) - a) with hρdef
  have hρ : ((r : ℤ) - a) % p = ρ := by
    rw [hρdef, residue, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
  have hρp : ρ < p := by
    have := Int.emod_lt_of_pos ((r : ℤ) - a) hp0
    omega
  have g : ∀ y : Fin NV, y ≠ 43 → y ≠ 47 → Y2.v y = Y1.v y := by
    intro y h1 h2; rw [hY2, ZS.setv_v, ZS.setv_v, if_neg h2, if_neg h1]
  have f43 : Y2.v 43 = ρ := by
    rw [hY2, ZS.setv_v, ZS.setv_v, if_neg (by decide), if_pos rfl, e42, hY1p, hρ]
  have f40 : Y2.v 40 = a := by rw [g 40 (by decide) (by decide), e40]
  have f45 : Y2.v 45 = Y.v 45 := by
    rw [g 45 (by decide) (by decide), e1 45 (by decide) (by decide)]
  have f46 : Y2.v 46 = Y.v 46 := by
    rw [g 46 (by decide) (by decide), e1 46 (by decide) (by decide)]
  have f19 : Y2.v vONE = 1 := by
    rw [g vONE (by decide) (by decide), e1 vONE (by decide) (by decide), P.vone]
  have f13 : Y2.v vUB = X.ub := by
    rw [g vUB (by decide) (by decide), e1 vUB (by decide) (by decide), P.vub]
  have f49 : Y2.v 49 = X.gb + X.gRun j := by
    rw [g 49 (by decide) (by decide), e1 49 (by decide) (by decide), P.base]
  have fe : Y2.e = Y.e := by rw [hY2]; rfl
  have haddr : (3 * Y2.v 43 + Y2.v vONE) * Y2.v vUB + Y2.v 49 =
      ((X.cell (X.gRun j) (3 * ρ + 1) : ℕ) : ℤ) := by
    rw [f43, f19, f13, f49, cell_cast]; push_cast; ring
  have hcl := N.cell (3 * ρ + 1) (by omega)
  have z1 : zok X.w sb1 Y := sb1_zok X.w Y (by rw [h28]; omega)
    (by rw [h28]; exact lt_trans (by exact_mod_cast hk) N.len)
    (by rw [h28, Int.toNat_natCast]; exact N.win k hk)
  have z2 : zok X.w sb2 Y1 := by
    apply zok_res N.hw 43 42 vP 47 (by decide) (by decide) (by decide) (by decide) (by decide)
    · rw [e42]; linarith
    · rw [e42]; linarith
    · rw [hY1p]; exact hp0
    · rw [hY1p]; linarith
  have z3 : zok X.w sb3 Y2 := by
    apply sb3_zok
    · rw [haddr]; exact Int.natCast_nonneg _
    · rw [haddr]; exact hcl
    · rw [f40, f45]
      apply toInt_iv' N.hw
      · linarith [hla'.1, hT'.2]
      · linarith [hla'.2, hT'.1]
  have hsb : zsl sumBody Y = zsl sb3 Y2 := by unfold sumBody; rw [zsl_seq, zsl_seq]
  refine ⟨by unfold sumBody; rw [zok_seq, zok_seq]; exact ⟨z1, z2, z3⟩, ?_⟩
  · rw [hsb]
    rw [sb3_v46, haddr, f40, f45, f46, fe, Int.toNat_natCast, P.cnt ρ hρp]
    unfold cntA
    by_cases hlt : a < Y.v 45
    · rw [if_pos (by linarith), if_pos hlt]
    · rw [if_neg (by linarith), if_neg hlt]; ring

theorem sumPass_runs (E : Env) (X : QCtx) (j p r : ℕ) (l : List ℤ) (Z : ZS) (N : NCtx X j p r l)
    (P : PCtx X j p r l Z) (hT : |Z.v 45| ≤ (X.Mx : ℤ) + 1) :
    ZRuns E X.w sumPass Z (2 + (l.length * (zcost sumBody + 7) + 12))
      (fun Z' => (∀ y, ¬ SCp y → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e ∧
        Z'.v 46 = (l.map fun a => if a < Z.v 45 then (cntA X p r a : ℤ) else 0).sum) := by
  set f : ℤ → ℤ := fun a => if a < Z.v 45 then (cntA X p r a : ℤ) else 0 with hf
  have h1 : ZRuns E X.w (.setc 46 0) Z (cC 0) (fun Z' => Z' = Z.setv 46 0) :=
    zsl_runs (E := E) (w := X.w) (HS.setc 46 0) Z trivial rfl
  rw [cC_0] at h1
  refine ZRuns.seq h1 (fun Z1 hZ1 => ?_)
  subst hZ1
  let Inv : ℕ → ZS → Prop := fun k Y => (∀ y, ¬ SCp y → Y.v y = Z.v y) ∧ Y.a = Z.a ∧
    Y.e = Z.e ∧ Y.v 46 = ((l.map f).take k).sum
  have hframe : ∀ k Y (x : Fin NV) (u : ℤ), (x = 28 ∨ x = 29 ∨ x = 30) → Inv k Y →
      Inv k (Y.setv x u) := by
    rintro k Y x u hx ⟨h1, h2, h3, h4⟩
    have hx46 : (46 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
    refine ⟨fun y hy => ?_, h2, h3, by simp [hx46, h4]⟩
    have : y ≠ x := by rintro rfl; rcases hx with rfl | rfl | rfl <;> exact hy (by decide)
    simp [this, h1 y hy]
  have hstep : ∀ k, k < l.length → ∀ Y, Inv k Y → Y.v 28 = k → Y.v 30 = 1 →
      Y.v vND = l.length → ZRuns E X.w sumBody Y (zcost sumBody) (fun Y' => Inv (k + 1) Y' ∧
        Y'.v 28 = Y.v 28 ∧ Y'.v vND = Y.v vND ∧ Y'.v 30 = Y.v 30) := by
    rintro k hk Y ⟨hv, ha, he, h46⟩ h28 _ _
    have PY : PCtx X j p r l Y := P.fr (fun y hy => hv y (by omega)) (by rw [ha])
      (fun ρ _ => by rw [he])
    have h45 : Y.v 45 = Z.v 45 := hv 45 (by decide)
    obtain ⟨hok, hres⟩ := sum_step X j p r l N Y PY k hk h28 (by rw [h45]; exact hT)
    refine zsl_runs _ Y hok ⟨⟨fun y hy => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [zsl_v_frame _ y (sum_wv y hy)]; exact hv y hy
    · funext t; rw [zsl_a_frame _ t (sum_wa t), ha]
    · rw [zsl_e_frame _ sum_we, he]
    · rw [hres, h46, List.sum_take_succ _ _ (by simp; exact hk), List.getElem_map, h45, hf,
        List.getD_eq_getElem _ _ hk]
    · exact zsl_v_frame _ _ (by decide) Y
    · exact zsl_v_frame _ _ (by decide) Y
    · exact zsl_v_frame _ _ (by decide) Y
  have h0 : Inv 0 (Z.setv 46 0) := by
    refine ⟨fun y hy => ?_, rfl, rfl, by simp⟩
    have : y ≠ 46 := by rintro rfl; exact hy (by decide)
    simp [this]
  have hn : (Z.setv 46 0).v vND = l.length := by rw [ZS.setv_v, if_neg (by decide)]; exact P.nd
  refine (zfor 28 vND 29 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) sumBody l.length (zcost sumBody) N.len Inv hframe hstep _ h0 hn).mono le_rfl ?_
  rintro Y ⟨⟨h1, h2, h3, h4⟩, -⟩
  refine ⟨h1, h2, h3, ?_⟩
  rw [h4, List.take_of_length_le (by simp)]

end RS3_QT_t2

namespace RS3_QT_t2
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR
open Classical

theorem clr_step (X : QCtx) (j p r : ℕ) (l : List ℤ) (N : NCtx X j p r l) (g : ℕ) (Y : ZS)
    (hdisc : ∀ t < l.length, Y.a aDISC t = l.getD t 0) (hub : Y.v vUB = X.ub)
    (hmx : Y.v vMX = X.Mx) (hgb : Y.v vGB = X.gb) (hgk : Y.v vGK = g)
    (hcg : ∀ m ≤ 2 * X.Mx, (X.cell g m : ℤ) < 2 ^ (X.w - 1)) (k : ℕ) (hk : k < l.length)
    (h28 : Y.v 28 = k) :
    zok X.w clrBody Y ∧ (zsl clrBody Y).e =
      Function.update Y.e (X.cell g (l.getD k 0 + X.Mx).toNat) 0 := by
  have haY : Y.a aDISC (Y.v 28).toNat = l.getD k 0 := by
    rw [h28, Int.toNat_natCast]; exact hdisc k hk
  have hla := abs_le.mp (N.la _ (getD_mem l k hk))
  have hm : ((l.getD k 0 + X.Mx).toNat : ℤ) = l.getD k 0 + X.Mx :=
    Int.toNat_of_nonneg (by linarith)
  have haddr : (Y.a aDISC (Y.v 28).toNat + Y.v vMX) * Y.v vUB + Y.v vGB + Y.v vGK =
      ((X.cell g (l.getD k 0 + X.Mx).toNat : ℕ) : ℤ) := by
    rw [haY, hmx, hub, hgb, hgk, cell_cast, hm]; ring
  have hle : (l.getD k 0 + X.Mx).toNat ≤ 2 * X.Mx := by omega
  refine ⟨clr_zok X.w Y (by rw [h28]; omega)
    (by rw [h28]; exact lt_trans (by exact_mod_cast hk) N.len)
    (by rw [h28, Int.toNat_natCast]; exact N.win k hk) (by rw [haddr]; exact Int.natCast_nonneg _)
    (by rw [haddr]; exact hcg _ hle), ?_⟩
  rw [clr_e, haddr, Int.toNat_natCast]

theorem clrPass_runs (E : Env) (X : QCtx) (j p r : ℕ) (l : List ℤ) (Z : ZS) (N : NCtx X j p r l)
    (P : PCtx X j p r l Z) (g : ℕ) (hmx : Z.v vMX = X.Mx) (hgb : Z.v vGB = X.gb)
    (hgk : Z.v vGK = g) (hcg : ∀ m ≤ 2 * X.Mx, (X.cell g m : ℤ) < 2 ^ (X.w - 1)) :
    ZRuns E X.w clrPass Z (l.length * (zcost clrBody + 7) + 12)
      (fun Z' => (∀ y, ¬ SCp y → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧
        Z'.e = fun x => if ∃ t < l.length, x = X.cell g (l.getD t 0 + X.Mx).toNat then 0
          else Z.e x) := by
  let Inv : ℕ → ZS → Prop := fun k Y => (∀ y, ¬ SCp y → Y.v y = Z.v y) ∧ Y.a = Z.a ∧
    Y.e = fun x => if ∃ t < k, x = X.cell g (l.getD t 0 + X.Mx).toNat then 0 else Z.e x
  have hframe : ∀ k Y (x : Fin NV) (u : ℤ), (x = 28 ∨ x = 29 ∨ x = 30) → Inv k Y →
      Inv k (Y.setv x u) := by
    rintro k Y x u hx ⟨h1, h2, h3⟩
    refine ⟨fun y hy => ?_, h2, h3⟩
    have : y ≠ x := by rintro rfl; rcases hx with rfl | rfl | rfl <;> exact hy (by decide)
    simp [this, h1 y hy]
  have hstep : ∀ k, k < l.length → ∀ Y, Inv k Y → Y.v 28 = k → Y.v 30 = 1 →
      Y.v vND = l.length → ZRuns E X.w clrBody Y (zcost clrBody) (fun Y' => Inv (k + 1) Y' ∧
        Y'.v 28 = Y.v 28 ∧ Y'.v vND = Y.v vND ∧ Y'.v 30 = Y.v 30) := by
    rintro k hk Y ⟨hv, ha, he⟩ h28 _ _
    have hdisc : ∀ t < l.length, Y.a aDISC t = l.getD t 0 := fun t ht => by
      rw [ha]; exact P.disc t ht
    obtain ⟨hok, hres⟩ := clr_step X j p r l N g Y hdisc
      (by rw [hv vUB (by decide)]; exact P.vub) (by rw [hv vMX (by decide)]; exact hmx)
      (by rw [hv vGB (by decide)]; exact hgb) (by rw [hv vGK (by decide)]; exact hgk) hcg k hk h28
    refine zsl_runs _ Y hok ⟨⟨fun y hy => ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [zsl_v_frame _ y (clr_wv y hy)]; exact hv y hy
    · funext t; rw [zsl_a_frame _ t (clr_wa t), ha]
    · rw [hres, he]; funext x
      simp only [Function.update_apply]
      by_cases hx : x = X.cell g (l.getD k 0 + X.Mx).toNat
      · rw [if_pos hx, if_pos ⟨k, by omega, hx⟩]
      · rw [if_neg hx]
        by_cases hq : ∃ t < k, x = X.cell g (l.getD t 0 + X.Mx).toNat
        · obtain ⟨t, ht, h⟩ := hq
          rw [if_pos ⟨t, ht, h⟩, if_pos ⟨t, by omega, h⟩]
        · rw [if_neg hq, if_neg]
          rintro ⟨t, ht, h⟩
          rcases (show t < k ∨ t = k by omega) with h' | rfl
          · exact hq ⟨t, h', h⟩
          · exact hx h
    · exact zsl_v_frame _ _ (by decide) Y
    · exact zsl_v_frame _ _ (by decide) Y
    · exact zsl_v_frame _ _ (by decide) Y
  have h0 : Inv 0 Z := ⟨fun _ _ => rfl, rfl, by funext x; simp⟩
  refine (zfor 28 vND 29 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) clrBody l.length (zcost clrBody) N.len Inv hframe hstep Z h0 P.nd).mono le_rfl ?_
  rintro Y ⟨⟨h1, h2, h3⟩, -⟩
  exact ⟨h1, h2, h3⟩

/-! ## Bisection -/

def bb1 : HS := seqs [.add 56 51 52, .add 56 56 vMX, .add 56 56 vMX, .setc 57 2, .add 56 56 57,
  .udiv 59 56 57, .sub 59 59 vMX, .sub 59 59 vONE, .add 45 59 vONE]
def bb2 : HS := seqs [.sub 61 46 vLL, .ite 61 (.mov 51 59) (.mov 52 59), .add 55 51 vONE,
  .sub 55 55 52]
def bisBody : HS := .seq bb1 (.seq sumPass bb2)
def bisInit : HS := seqs [.setc 51 0, .sub 51 51 vMX, .sub 51 51 vONE, .mov 52 vMX,
  .add 55 51 vONE, .sub 55 55 52]
def bisect : HS := .seq bisInit (.seq (.loop 55 bisBody) (.mov vAS 52))

abbrev SCb (y : Fin NV) : Prop :=
  SCp y ∨ y.val = 45 ∨ y.val = 51 ∨ y.val = 52 ∨ y.val = 55 ∨ y.val = 56 ∨ y.val = 57 ∨
    y.val = 59 ∨ y.val = 61

theorem bb1_spec (Z : ZS) (M : ℤ) (hM : Z.v vMX = M) (h1 : Z.v vONE = 1) :
    (zsl bb1 Z).v 59 = (Z.v 51 + Z.v 52) / 2 ∧ (zsl bb1 Z).v 45 = (Z.v 51 + Z.v 52) / 2 + 1 ∧
    (∀ y : Fin NV, y ≠ 56 → y ≠ 57 → y ≠ 59 → y ≠ 45 → (zsl bb1 Z).v y = Z.v y) ∧
    (zsl bb1 Z).e = Z.e ∧ (zsl bb1 Z).a = Z.a := by
  simp only [vMX, vONE] at hM h1
  refine ⟨?_, ?_, fun y h1 h2 h3 h4 => ?_, rfl, rfl⟩
  · simp [bb1, seqs, zsl, vMX, vONE, hM, h1]; omega
  · simp [bb1, seqs, zsl, vMX, vONE, hM, h1]; omega
  · simp [bb1, seqs, zsl, vMX, vONE, h1, h2, h3, h4]

theorem bb1_zok (w : ℕ) (Z : ZS) (M : ℤ) (hM : Z.v vMX = M)
    (h1 : 0 ≤ Z.v 51 + Z.v 52 + M + M + 2) (h2 : Z.v 51 + Z.v 52 + M + M + 2 < 2 ^ (w - 1))
    (h3 : (2 : ℤ) < 2 ^ (w - 1)) : zok w bb1 Z := by
  simp only [vMX] at hM
  simp [bb1, seqs, zok, zsl, vMX, vONE, hM]
  omega

theorem bb2_spec (Z : ZS) (h1 : Z.v vONE = 1) :
    (Z.v 46 - Z.v vLL < 0 → (zsl bb2 Z).v 51 = Z.v 59 ∧ (zsl bb2 Z).v 52 = Z.v 52) ∧
    (¬ Z.v 46 - Z.v vLL < 0 → (zsl bb2 Z).v 51 = Z.v 51 ∧ (zsl bb2 Z).v 52 = Z.v 59) ∧
    (zsl bb2 Z).v 55 = (zsl bb2 Z).v 51 + 1 - (zsl bb2 Z).v 52 ∧
    (∀ y : Fin NV, y ≠ 51 → y ≠ 52 → y ≠ 55 → y ≠ 61 → (zsl bb2 Z).v y = Z.v y) ∧
    (zsl bb2 Z).e = Z.e ∧ (zsl bb2 Z).a = Z.a := by
  simp only [vONE, vLL] at h1 ⊢
  by_cases h : Z.v 46 - Z.v 8 < 0
  · have h' : Z.v 46 < Z.v 8 := by linarith
    refine ⟨fun _ => ?_, fun h'' => absurd h h'', ?_, fun y h2 h3 h4 h5 => ?_, ?_, ?_⟩
    · simp [bb2, seqs, zsl, vLL, vONE, h']
    · simp [bb2, seqs, zsl, vLL, vONE, h', h1]
    · simp [bb2, seqs, zsl, vLL, vONE, h', h2, h3, h4, h5]
    · simp [bb2, seqs, zsl, vLL, vONE, h']
    · simp [bb2, seqs, zsl, vLL, vONE, h']
  · have h' : ¬ Z.v 46 < Z.v 8 := by intro h''; exact h (by linarith)
    refine ⟨fun h'' => absurd h'' h, fun _ => ?_, ?_, fun y h2 h3 h4 h5 => ?_, ?_, ?_⟩
    · simp [bb2, seqs, zsl, vLL, vONE, h']
    · simp [bb2, seqs, zsl, vLL, vONE, h', h1]
    · simp [bb2, seqs, zsl, vLL, vONE, h', h2, h3, h4, h5]
    · simp [bb2, seqs, zsl, vLL, vONE, h']
    · simp [bb2, seqs, zsl, vLL, vONE, h']

theorem bb2_zok (w : ℕ) (Z : ZS) (h : (iv w (Z.v 46 - Z.v vLL)).toInt = Z.v 46 - Z.v vLL) :
    zok w bb2 Z := by
  simp only [vLL] at h
  simp [bb2, seqs, zok, zsl, vLL, vONE]
  simpa [iv] using h

theorem LL_ge (X : QCtx) : X.lgn ≤ X.LL ∧ 1 ≤ X.LL := by
  have hn : X.as.length = X.n := X.hleg.as_length
  have h : X.LL = 6 * (max 1 (RecoveryStorage3SUM.Variant.rootP X.as.length
      (X.S.cfg.c - 2 * X.S.cfg.a) (2 * X.S.cfg.c)) * RecoveryStorage3SUM.Variant.lg X.as.length ^ 2) :=
    rfl
  have hl : RecoveryStorage3SUM.Variant.lg X.as.length = X.lgn := by rw [hn]; rfl
  rw [h, hl]
  have h1 : 1 ≤ X.lgn := by unfold QCtx.lgn; omega
  have h2 : 1 ≤ max 1 (RecoveryStorage3SUM.Variant.rootP X.as.length
      (X.S.cfg.c - 2 * X.S.cfg.a) (2 * X.S.cfg.c)) := le_max_left _ _
  constructor <;> nlinarith

theorem sum_eq_sLE (X : QCtx) (l : List ℤ) (hl : l.Nodup) (p r : ℕ) (v : ℤ) :
    (l.map fun a => if a < v + 1 then (cntA X p r a : ℤ) else 0).sum =
      (sLE X l.toFinset p r v : ℤ) := by
  rw [sum_list l hl (cntA X p r) (v + 1), lt_succ_filter]; rfl

def BI (X : QCtx) (p r : ℕ) (l : List ℤ) (Zb Y : ZS) : Prop :=
  (∀ y, ¬ SCb y → Y.v y = Zb.v y) ∧ Y.a = Zb.a ∧ Y.e = Zb.e ∧ -(X.Mx : ℤ) - 1 ≤ Y.v 51 ∧
  Y.v 51 < Y.v 52 ∧ Y.v 52 ≤ X.Mx ∧ sLE X l.toFinset p r (Y.v 51) < X.LL ∧
  X.LL ≤ sLE X l.toFinset p r (Y.v 52) ∧ Y.v 55 = Y.v 51 + 1 - Y.v 52

def μb (Y : ZS) : ℕ := Nat.clog 2 (Y.v 52 - Y.v 51).toNat

theorem kv_sc : ∀ y : Fin NV, KV y → ¬ SCb y ∧ y ≠ 56 ∧ y ≠ 57 ∧ y ≠ 59 ∧ y ≠ 45 := by decide

theorem scb_sc : ∀ y : Fin NV, ¬ SCb y → ¬ SCp y ∧ y ≠ 51 ∧ y ≠ 52 ∧ y ≠ 55 ∧ y ≠ 61 ∧
    y ≠ 56 ∧ y ≠ 57 ∧ y ≠ 59 ∧ y ≠ 45 := by decide

theorem clog_step (lo hi lo' hi' : ℤ) (h : lo + 2 ≤ hi) (h1 : hi' - lo' ≤ (hi - lo + 1) / 2)
    (h2 : 0 ≤ hi' - lo') : Nat.clog 2 (hi' - lo').toNat < Nat.clog 2 (hi - lo).toNat := by
  apply clog_half_lt _ _ (by omega)
  have e1 := Int.toNat_of_nonneg h2
  have e2 := Int.toNat_of_nonneg (show 0 ≤ hi - lo by omega)
  omega

theorem bis_step (E : Env) (X : QCtx) (j p r : ℕ) (l : List ℤ) (hl : l.Nodup)
    (N : NCtx X j p r l) (Zb : ZS) (P : PCtx X j p r l Zb) (hmx : Zb.v vMX = X.Mx)
    (hLL : Zb.v vLL = X.LL) (Y : ZS) (hI : BI X p r l Zb Y) (hc : Y.v 55 < 0) :
    ZRuns E X.w bisBody Y (zcost bb1 + ((2 + (l.length * (zcost sumBody + 7) + 12)) + zcost bb2))
      (fun Y' => BI X p r l Zb Y' ∧ μb Y' < μb Y) := by
  obtain ⟨hv, ha, he, hlo, hlh, hhi, hSlo, hShi, h55⟩ := hI
  have hg : Y.v 51 + 2 ≤ Y.v 52 := by omega
  have hmxY : Y.v vMX = X.Mx := by rw [hv vMX (by decide), hmx]
  have honeY : Y.v vONE = 1 := by rw [hv vONE (by decide), P.vone]
  obtain ⟨e59, e45, efr, ee, ea⟩ := bb1_spec Y X.Mx hmxY honeY
  have hbig := N.big
  have hp0 : (0 : ℤ) ≤ p := by positivity
  have hok1 : zok X.w bb1 Y := bb1_zok X.w Y X.Mx hmxY (by omega) (by linarith) (by linarith)
  refine ZRuns.seq (zsl_runs (E := E) bb1 Y hok1 (P := fun Y' => Y' = zsl bb1 Y) rfl)
    (fun Y1 hY1 => ?_)
  subst hY1
  have hm1 : Y.v 51 < (Y.v 51 + Y.v 52) / 2 := by omega
  have hm2 : (Y.v 51 + Y.v 52) / 2 < Y.v 52 := by omega
  have P1 : PCtx X j p r l (zsl bb1 Y) := P.fr
    (fun y hy => by
      obtain ⟨k1, k2, k3, k4, k5⟩ := kv_sc y hy
      rw [efr y k2 k3 k4 k5, hv y k1]) (by rw [ea, ha]) (fun ρ _ => by rw [ee, he])
  have hT : |(zsl bb1 Y).v 45| ≤ (X.Mx : ℤ) + 1 := by
    rw [e45, abs_le]; constructor <;> omega
  refine ZRuns.seq (sumPass_runs E X j p r l (zsl bb1 Y) N P1 hT) (fun Y2 hY2 => ?_)
  obtain ⟨fv2, fa2, fe2, f46⟩ := hY2
  have hsb := sum_list_le l (cntA X p r) ((zsl bb1 Y).v 45) X.n (cntA_le X p r)
  rw [← f46] at hsb
  rw [e45, sum_eq_sLE X l hl p r] at f46
  have hY2LL : Y2.v vLL = X.LL := by
    rw [fv2 vLL (by decide), efr vLL (by decide) (by decide) (by decide) (by decide),
      hv vLL (by decide), hLL]
  have hY2one : Y2.v vONE = 1 := by
    rw [fv2 vONE (by decide), efr vONE (by decide) (by decide) (by decide) (by decide), honeY]
  have hY2_59 : Y2.v 59 = (Y.v 51 + Y.v 52) / 2 := by rw [fv2 59 (by decide), e59]
  have hY2_51 : Y2.v 51 = Y.v 51 := by
    rw [fv2 51 (by decide), efr 51 (by decide) (by decide) (by decide) (by decide)]
  have hY2_52 : Y2.v 52 = Y.v 52 := by
    rw [fv2 52 (by decide), efr 52 (by decide) (by decide) (by decide) (by decide)]
  have hsn := N.sb
  have hLw := N.lb
  have hok2 : zok X.w bb2 Y2 := by
    apply bb2_zok X.w Y2
    rw [hY2LL]
    have : (l.length : ℤ) * X.n ≥ 0 := by positivity
    apply toInt_iv' N.hw
    · linarith [hsb.1]
    · linarith [hsb.2]
  refine zsl_runs bb2 Y2 hok2 ?_
  obtain ⟨c1, c2, c55, efr2, ee2, ea2⟩ := bb2_spec Y2 hY2one
  have hfr : ∀ y, ¬ SCb y → (zsl bb2 Y2).v y = Zb.v y := by
    intro y hy
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := scb_sc y hy
    rw [efr2 y k2 k3 k4 k5, fv2 y k1, efr y k6 k7 k8 k9, hv y hy]
  have hee : (zsl bb2 Y2).e = Zb.e := by rw [ee2, fe2, ee, he]
  have haa : (zsl bb2 Y2).a = Zb.a := by rw [ea2, fa2, ea, ha]
  rw [hY2LL, f46] at c1 c2
  by_cases hlt : (sLE X l.toFinset p r ((Y.v 51 + Y.v 52) / 2) : ℤ) - X.LL < 0
  · obtain ⟨d1, d2⟩ := c1 hlt
    rw [hY2_59] at d1
    rw [hY2_52] at d2
    have hlt' : sLE X l.toFinset p r ((Y.v 51 + Y.v 52) / 2) < X.LL := by omega
    refine ⟨⟨hfr, haa, hee, by omega, by omega, by omega, by rw [d1]; exact hlt',
      by rw [d2]; exact hShi, c55⟩, ?_⟩
    unfold μb
    rw [d1, d2]
    exact clog_step _ _ _ _ hg (by omega) (by omega)
  · obtain ⟨d1, d2⟩ := c2 hlt
    rw [hY2_51] at d1
    rw [hY2_59] at d2
    have hge : X.LL ≤ sLE X l.toFinset p r ((Y.v 51 + Y.v 52) / 2) := by omega
    refine ⟨⟨hfr, haa, hee, by omega, by omega, by omega, by rw [d1]; exact hSlo,
      by rw [d2]; exact hge, c55⟩, ?_⟩
    unfold μb
    rw [d1, d2]
    exact clog_step _ _ _ _ hg (by omega) (by omega)

theorem bisInit_spec (Z : ZS) (M : ℤ) (hM : Z.v vMX = M) (h1 : Z.v vONE = 1) :
    (zsl bisInit Z).v 51 = -M - 1 ∧ (zsl bisInit Z).v 52 = M ∧ (zsl bisInit Z).v 55 = -M - 1 + 1 - M ∧
    (∀ y : Fin NV, y ≠ 51 → y ≠ 52 → y ≠ 55 → (zsl bisInit Z).v y = Z.v y) ∧
    (zsl bisInit Z).e = Z.e ∧ (zsl bisInit Z).a = Z.a := by
  simp only [vMX, vONE] at hM h1
  refine ⟨?_, ?_, ?_, fun y h2 h3 h4 => ?_, rfl, rfl⟩
  · simp [bisInit, seqs, zsl, vMX, vONE, hM, h1]
  · simp [bisInit, seqs, zsl, vMX, vONE, hM, h1]
  · simp [bisInit, seqs, zsl, vMX, vONE, hM, h1]
  · simp [bisInit, seqs, zsl, vMX, vONE, h2, h3, h4]

theorem bisect_runs (E : Env) (X : QCtx) (j p r : ℕ) (l : List ℤ) (hl : l.Nodup)
    (N : NCtx X j p r l) (Zb : ZS) (P : PCtx X j p r l Zb) (hmx : Zb.v vMX = X.Mx)
    (hLL : Zb.v vLL = X.LL) (htot : ¬ (∑ a ∈ l.toFinset, cntA X p r a) ≤ X.LL) :
    ZRuns E X.w bisect Zb (zcost bisInit + ((Nat.clog 2 (2 * X.Mx + 1) *
        ((zcost bb1 + ((2 + (l.length * (zcost sumBody + 7) + 12)) + zcost bb2)) + 5) + 5) + 2))
      (fun Y => (∀ y, ¬ SCb y → y ≠ vAS → Y.v y = Zb.v y) ∧ Y.a = Zb.a ∧ Y.e = Zb.e ∧
        Y.v vAS = aStar X l.toFinset p r ∧
        (∑ a ∈ l.toFinset.filter (· < aStar X l.toFinset p r), cntA X p r a) ≤ X.LL ∧
        |aStar X l.toFinset p r| ≤ (X.Mx : ℤ) + 1) := by
  have hbig := N.big
  have hla : ∀ a ∈ l.toFinset, |a| ≤ (X.Mx : ℤ) := fun a ha => N.la a (List.mem_toFinset.mp ha)
  obtain ⟨i51, i52, i55, ifr, ie, ia⟩ := bisInit_spec Zb X.Mx hmx P.vone
  refine ZRuns.seq (zsl_runs (E := E) bisInit Zb (by simp [bisInit, seqs, zok])
    (P := fun Y => Y = zsl bisInit Zb) rfl) (fun Y0 hY0 => ?_)
  subst hY0
  have hI0 : BI X p r l Zb (zsl bisInit Zb) := by
    refine ⟨fun y hy => ?_, ia, ie, by rw [i51], by rw [i51, i52]; omega, by rw [i52],
      ?_, ?_, by rw [i55, i51, i52]⟩
    · obtain ⟨-, k2, k3, k4, -⟩ := scb_sc y hy
      exact ifr y k2 k3 k4
    · rw [i51, sLE_low X _ p r hla]; exact (LL_ge X).2
    · rw [i52, sLE_high X _ p r hla]; omega
  have hμ0 : μb (zsl bisInit Zb) = Nat.clog 2 (2 * X.Mx + 1) := by
    unfold μb; rw [i51, i52]; congr 1; omega
  have hloop := zwhile (E := E) (w := X.w) 55 bisBody (BI X p r l Zb) μb
    (zcost bb1 + ((2 + (l.length * (zcost sumBody + 7) + 12)) + zcost bb2))
    (by
      rintro Y ⟨-, -, -, h1, h2, h3, -, -, h4⟩
      rw [h4]; apply toInt_iv' N.hw <;> linarith)
    (fun Y hI hc => bis_step E X j p r l hl N Zb P hmx hLL Y hI hc) _ hI0
  rw [hμ0] at hloop
  refine ZRuns.seq hloop (fun Y hY => ?_)
  obtain ⟨⟨hv, ha, he, hlo, hlh, hhi, hSlo, hShi, h55⟩, hc⟩ := hY
  have hh : Y.v 52 = Y.v 51 + 1 := by omega
  have has : aStar X l.toFinset p r = Y.v 52 :=
    aStar_eq X _ p r htot _ (by rw [hh, add_sub_cancel_right]; exact hSlo) hShi
  have hcost : zcost (.mov vAS 52) = 2 := rfl
  rw [← hcost]
  refine zsl_runs (.mov vAS 52) Y trivial ⟨fun y hy hy' => ?_, ha, he, ?_, ?_, ?_⟩
  · show (Y.setv vAS (Y.v 52)).v y = _
    rw [ZS.setv_v, if_neg hy', hv y hy]
  · show (Y.setv vAS (Y.v 52)).v vAS = _
    rw [ZS.setv_v, if_pos rfl, has]
  · rw [has, hh, lt_succ_filter]; exact hSlo.le
  · rw [has, abs_le]; constructor <;> omega

def tail : HS := .seq (.mov 45 vAS) (.seq sumPass (.sub vMS vLL 46))

theorem tail_runs (E : Env) (X : QCtx) (j p r : ℕ) (l : List ℤ) (hl : l.Nodup)
    (N : NCtx X j p r l) (Y : ZS) (P : PCtx X j p r l Y) (hLL : Y.v vLL = X.LL)
    (hAS : Y.v vAS = aStar X l.toFinset p r)
    (hsum : (∑ a ∈ l.toFinset.filter (· < aStar X l.toFinset p r), cntA X p r a) ≤ X.LL)
    (habs : |aStar X l.toFinset p r| ≤ (X.Mx : ℤ) + 1) :
    ZRuns E X.w tail Y (2 + ((2 + (l.length * (zcost sumBody + 7) + 12)) + 1))
      (fun Y' => (∀ y, ¬ SCp y → y ≠ 45 → y ≠ vMS → Y'.v y = Y.v y) ∧ Y'.a = Y.a ∧ Y'.e = Y.e ∧
        Y'.v vAS = aStar X l.toFinset p r ∧ Y'.v vMS = mStar X l.toFinset p r) := by
  have hc : zcost (.mov 45 vAS) = 2 := rfl
  rw [← hc]
  refine ZRuns.seq (zsl_runs (E := E) (.mov 45 vAS) Y trivial
    (P := fun Y' => Y' = Y.setv 45 (Y.v vAS)) rfl) (fun Y1 hY1 => ?_)
  subst hY1
  have P1 : PCtx X j p r l (Y.setv 45 (Y.v vAS)) := P.fr (fun y hy => by
    have : y ≠ 45 := by rintro rfl; revert hy; decide
    rw [ZS.setv_v, if_neg this]) rfl (fun _ _ => rfl)
  have hT : |(Y.setv 45 (Y.v vAS)).v 45| ≤ (X.Mx : ℤ) + 1 := by
    rw [ZS.setv_v, if_pos rfl, hAS]; exact habs
  refine ZRuns.seq (sumPass_runs E X j p r l _ N P1 hT) (fun Y2 hY2 => ?_)
  obtain ⟨fv2, fa2, fe2, f46⟩ := hY2
  rw [ZS.setv_v, if_pos rfl, hAS, sum_list l hl] at f46
  have hc1 : zcost (.sub vMS vLL 46) = 1 := rfl
  rw [← hc1]
  have hLL2 : Y2.v vLL = X.LL := by rw [fv2 vLL (by decide), ZS.setv_v, if_neg (by decide), hLL]
  have hAS2 : Y2.v vAS = aStar X l.toFinset p r := by
    rw [fv2 vAS (by decide), ZS.setv_v, if_neg (by decide), hAS]
  refine zsl_runs (.sub vMS vLL 46) Y2 trivial ⟨fun y hy hy' hy'' => ?_, fa2,
    fe2, ?_, ?_⟩
  · show (Y2.setv vMS (Y2.v vLL - Y2.v 46)).v y = _
    rw [ZS.setv_v, if_neg hy'', fv2 y hy, ZS.setv_v, if_neg hy']
  · show (Y2.setv vMS (Y2.v vLL - Y2.v 46)).v vAS = _
    rw [ZS.setv_v, if_neg (by decide), hAS2]
  · show (Y2.setv vMS (Y2.v vLL - Y2.v 46)).v vMS = _
    rw [ZS.setv_v, if_pos rfl, hLL2, f46]
    unfold mStar
    push_cast [hsum]
    ring

def pre : HS := seqs [.mul 50 vNC vKL, .setc 41 2, .add 50 50 41, .mul 50 vJ 50, .setc 41 4,
  .add 50 50 41, .add 49 vGB 50]

theorem pre_spec (Z : ZS) :
    (zsl pre Z).v 49 = Z.v vGB + (Z.v vJ * (Z.v vNC * Z.v vKL + 2) + 4) ∧
    (∀ y : Fin NV, y ≠ 41 → y ≠ 49 → y ≠ 50 → (zsl pre Z).v y = Z.v y) ∧
    (zsl pre Z).e = Z.e ∧ (zsl pre Z).a = Z.a := by
  refine ⟨?_, fun y h1 h2 h3 => ?_, rfl, rfl⟩
  · simp [pre, seqs, zsl, vNC, vKL, vJ, vGB]
  · simp [pre, seqs, zsl, vNC, vKL, vJ, vGB, h1, h2, h3]

def t2HS : HS := .seq pre (.seq clrPass (.seq (.add 45 vMX vONE) (.seq sumPass
  (.seq (.sub 54 vLL 46) (.seq (.ite 54 bisect (.add vAS vMX vONE)) tail)))))

theorem t2HS_free : t2HS.CoinFree ∧ t2HS.EvalFree := by
  simp [t2HS, pre, clrPass, clrBody, sumPass, sumBody, sb1, sb2, sb3, bisect, bisInit, bisBody,
    bb1, bb2, tail, resHS, seqs, forLoop, HS.CoinFree, HS.EvalFree]

def tcost (A μ : ℕ) : ℕ :=
  zcost pre + ((A * (zcost clrBody + 7) + 12) + (1 + ((2 + (A * (zcost sumBody + 7) + 12)) +
    (1 + ((max (zcost bisInit + ((μ * ((zcost bb1 + ((2 + (A * (zcost sumBody + 7) + 12)) +
      zcost bb2)) + 5) + 5) + 2)) 1 + 5) + (2 + ((2 + (A * (zcost sumBody + 7) + 12)) + 1)))))))

theorem zc_pre : zcost pre ≤ 30 := by decide
theorem zc_clr : zcost clrBody ≤ 50 := by decide
theorem zc_sum : zcost sumBody ≤ 100 := by decide
theorem zc_bb1 : zcost bb1 ≤ 30 := by decide
theorem zc_bb2 : zcost bb2 ≤ 20 := by decide
theorem zc_ini : zcost bisInit ≤ 20 := by decide

theorem clog_Mx (X : QCtx) : Nat.clog 2 (2 * X.Mx + 1) ≤ Nat.log 2 X.H + 2 + X.kp * X.lgn := by
  apply Nat.clog_le_of_le_pow
  have h1 : X.H < 2 ^ (Nat.log 2 X.H + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : X.n + 2 < 2 ^ X.lgn := by
    show X.n + 2 < 2 ^ (Nat.log 2 (X.n + 2) + 1)
    exact Nat.lt_pow_succ_log_self (by norm_num) _
  have h3 : (X.n + 2) ^ X.kp ≤ 2 ^ (X.lgn * X.kp) := by
    rw [pow_mul]; exact Nat.pow_le_pow_left h2.le _
  have h4 : 0 < (X.n + 2) ^ X.kp := by positivity
  have h5 : X.Mx < 2 ^ (Nat.log 2 X.H + 1) * 2 ^ (X.lgn * X.kp) := by
    show X.H * (X.n + 2) ^ X.kp < _
    calc X.H * (X.n + 2) ^ X.kp < 2 ^ (Nat.log 2 X.H + 1) * (X.n + 2) ^ X.kp :=
          Nat.mul_lt_mul_of_pos_right h1 h4
      _ ≤ _ := Nat.mul_le_mul_left _ h3
  have e : 2 ^ (Nat.log 2 X.H + 2 + X.kp * X.lgn) =
      2 * (2 ^ (Nat.log 2 X.H + 1) * 2 ^ (X.lgn * X.kp)) := by
    rw [← pow_add, ← pow_succ']; congr 1; ring
  rw [e]; omega

theorem arith1 (A μ KL F lgn kp lH LL : ℕ) (hA : A ≤ KL) (hμ : μ ≤ lH + 2 + kp * lgn)
    (hl : 1 ≤ lgn) (hLL : lgn ≤ LL) :
    (A + 1) * (μ + 1) ≤ (lH + kp + 4) * (KL * (F + lgn + kp * lgn + lH + 4) + LL + 1) := by
  have e1 : A * (μ + 1) ≤ KL * (F + lgn + kp * lgn + lH + 4) := Nat.mul_le_mul hA (by omega)
  have e2 : μ + 1 ≤ (lH + 3 + kp) * LL := by
    calc μ + 1 ≤ lH + 3 + kp * lgn := by omega
      _ ≤ (lH + 3 + kp) * lgn := by nlinarith
      _ ≤ (lH + 3 + kp) * LL := Nat.mul_le_mul_left _ hLL
  set T := KL * (F + lgn + kp * lgn + lH + 4) + LL + 1
  have e3 : (lH + 3 + kp) * LL ≤ (lH + 3 + kp) * T := Nat.mul_le_mul_left _ (by omega)
  have e4 : (A + 1) * (μ + 1) = A * (μ + 1) + (μ + 1) := by ring
  have e5 : (lH + kp + 4) * T = T + (lH + 3 + kp) * T := by ring
  omega

theorem cost_ok (X : QCtx) (A : ℕ) (hA : A ≤ X.KK * X.LL) :
    tcost A (Nat.clog 2 (2 * X.Mx + 1)) ≤ 400 * (Nat.log 2 X.H + X.kp + 4) * shTgt X := by
  set μ := Nat.clog 2 (2 * X.Mx + 1)
  have hμ := clog_Mx X
  have h1 : A * (zcost clrBody + 7) ≤ A * 57 := Nat.mul_le_mul_left _ (by have := zc_clr; omega)
  have h2 : A * (zcost sumBody + 7) ≤ A * 107 := Nat.mul_le_mul_left _ (by have := zc_sum; omega)
  have h3 : μ * ((zcost bb1 + ((2 + (A * (zcost sumBody + 7) + 12)) + zcost bb2)) + 5) ≤
      μ * (107 * A + 69) :=
    Nat.mul_le_mul_left _ (by have := zc_bb1; have := zc_bb2; omega)
  have h4 : μ * (107 * A + 69) = 107 * (A * μ) + 69 * μ := by ring
  have hm : ∀ a : ℕ, max a 1 ≤ a + 1 := fun a => max_le (by omega) (by omega)
  have hk : tcost A μ ≤ 400 * ((A + 1) * (μ + 1)) := by
    have e : 400 * ((A + 1) * (μ + 1)) = 400 * (A * μ) + 400 * A + 400 * μ + 400 := by ring
    have hmx := hm (zcost bisInit + ((μ * ((zcost bb1 + ((2 + (A * (zcost sumBody + 7) + 12)) +
      zcost bb2)) + 5) + 5) + 2))
    have := zc_pre
    have := zc_ini
    unfold tcost
    omega
  have hL := LL_ge X
  have ha := arith1 A μ (X.KK * X.LL) (fnSteps X) X.lgn X.kp (Nat.log 2 X.H) X.LL hA hμ
    (by unfold QCtx.lgn; omega) hL.1
  have hs : shTgt X = X.KK * X.LL * (fnSteps X + X.lgn + X.kp * X.lgn + Nat.log 2 X.H + 4) +
      X.LL + 1 := rfl
  rw [hs]
  calc tcost A μ ≤ 400 * ((A + 1) * (μ + 1)) := hk
    _ ≤ 400 * ((Nat.log 2 X.H + X.kp + 4) * (X.KK * X.LL * (fnSteps X + X.lgn + X.kp * X.lgn +
        Nat.log 2 X.H + 4) + X.LL + 1)) := Nat.mul_le_mul_left _ ha
    _ = _ := by ring

theorem nctx (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (l : List ℤ) (hl : l.Nodup)
    (hlD : l.toFinset = discK X Rl runs dr j (residue (runs j).1 (X.cs.getD i 0)) (X.KK * X.LL)) :
    NCtx X j (runs j).1 (residue (runs j).1 (X.cs.getD i 0)) l ∧ l.length ≤ X.KK * X.LL ∧
    (∀ m ≤ 2 * X.Mx, (X.cell (tg0 X j i + X.KK * X.LL) m : ℤ) < 2 ^ (X.w - 1)) := by
  have hS' : X.S.OK := by rw [hXS]; exact hS
  obtain ⟨hbb, hw16⟩ := QR2.big_bound X hS'
  obtain ⟨hprime, -, hp2⟩ := QB.p_mem X Rl runs dr hst j
  obtain ⟨hW, -⟩ := QB.ws_ok X Rl runs dr hst
  obtain ⟨hcell, -, -, -, -, -⟩ := QB.bounds S hS X hXS j j.isLt (runs j).1 hp2 hW
  have hlen : l.length ≤ X.KK * X.LL := by
    rw [← List.toFinset_card_of_nodup hl, hlD]; exact (discK_props X Rl runs dr j _ _).2
  have hJJ : 0 < X.JJ := j.pos
  have hKJ : X.KK * X.LL ≤ X.JJ * X.KK * X.LL := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hJJ
  have hcsKL : X.KK * X.LL ≤ X.cs.length * X.KK * X.LL := by
    rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hub : X.KK * X.LL ≤ X.ub := by
    have : 2 + X.cs.length * X.KK * X.LL ≤ X.JJ * (2 + X.cs.length * X.KK * X.LL) :=
      Nat.le_mul_of_pos_left _ hJJ
    unfold QCtx.ub; omega
  have hub1 : 4 * X.Mx + 1 ≤ X.ub * (4 * X.Mx + 1) :=
    Nat.le_mul_of_pos_left _ (by unfold QCtx.ub; omega)
  have hn := n_le X
  have hsb : l.length * X.n ≤ X.ub * (4 * X.Mx + 1) :=
    Nat.mul_le_mul (hlen.trans hub) (by omega)
  have hg := QTC.tg0_lt X j.isLt hi
  have hp0 : 0 < (runs j).1 := hprime.pos
  refine ⟨⟨by omega, hp0, ?_, fun a ha => ?_, fun t ht => ?_, ?_, fun m hm => ?_, ?_, ?_, ?_⟩,
    hlen, fun m hm => ?_⟩
  · unfold residue
    have := Int.emod_lt_of_pos (X.cs.getD i 0) (show (0 : ℤ) < (runs j).1 by exact_mod_cast hp0)
    have := Int.emod_nonneg (X.cs.getD i 0) (show ((runs j).1 : ℤ) ≠ 0 by omega)
    omega
  · have h1 : a ∈ l.toFinset := List.mem_toFinset.mpr ha
    rw [hlD] at h1
    exact abs_le_Mx X a ((discK_props X Rl runs dr j _ _).1 h1)
  · unfold Win; omega
  · have : l.length < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  · exact_mod_cast hcell m (by omega)
  · have : (runs j).1 + 4 * X.Mx + 4 < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  · have : l.length * X.n < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  · have : X.LL < 2 ^ (X.w - 1) := by omega
    exact_mod_cast this
  · have h1 : X.ub * m ≤ X.ub * (2 * X.Mx) := Nat.mul_le_mul_left _ hm
    have h2 : X.ub * (4 * X.Mx + 1) = 2 * (X.ub * (2 * X.Mx)) + X.ub := by ring
    have : X.cell (tg0 X j i + X.KK * X.LL) m < 2 ^ (X.w - 1) := by unfold QCtx.cell; omega
    exact_mod_cast this

abbrev SCx (y : Fin NV) : Prop :=
  y.val = 28 ∨ y.val = 29 ∨ y.val = 30 ∨ y.val = 34 ∨ y.val = 35 ∨ (40 ≤ y.val ∧ y.val ≠ 49)

theorem scx : ∀ y : Fin NV, ¬ SCx y → ¬ SCp y ∧ ¬ SCb y ∧ y ≠ 45 ∧ y ≠ 35 ∧ y ≠ 34 ∧ y ≠ 54 := by
  decide
theorem kv_scx : ∀ y : Fin NV, KV y → ¬ SCx y := by decide
theorem low_ok : ∀ y : Fin NV, y.val < 26 ∨ y.val = 27 ∨ y.val = 31 ∨ y.val = 32 ∨ y.val = 39 →
    ¬ SCx y ∧ y ≠ 41 ∧ y ≠ 49 ∧ y ≠ 50 := by decide

theorem main (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (Z : ZS)
    (hD : DInv X Rl runs dr j i (X.KK * X.LL) Z) :
    ∃ A ≤ X.KK * X.LL, ZRuns E X.w t2HS Z (tcost A (Nat.clog 2 (2 * X.Mx + 1)))
      (ThInv X Rl runs dr j i) := by
  obtain ⟨hV, hM, -, hMk, hDL, hTC⟩ := hD
  have hDL' := hDL
  obtain ⟨l, hl, hlD, hnd, hdisc⟩ := hDL'
  obtain ⟨N, hlen, hcg⟩ := nctx S hS X hXS Rl runs dr hst j i hi l hl hlD
  refine ⟨l.length, hlen, ?_⟩
  have hTC' := hTC
  obtain ⟨-, -, hvJ, hvONE, hBk, -, -, -, -, -, hvP, hvR, -, -, hvKL⟩ := hTC'
  have hV' := hV
  obtain ⟨-, -, -, -, -, hvNC, -, -, hvLL, -, -, hvMX, hvGB, hvUB, hvGK⟩ := hV'
  set p := (runs j).1 with hp
  set r := residue p (X.cs.getD i 0) with hr
  set g := tg0 X j i + X.KK * X.LL with hg
  have hla : ∀ a ∈ l.toFinset, |a| ≤ (X.Mx : ℤ) := fun a ha => N.la a (List.mem_toFinset.mp ha)
  obtain ⟨p49, pfr, pe, pa⟩ := pre_spec Z
  have hbase : (zsl pre Z).v 49 = X.gb + X.gRun j := by
    rw [p49, hvGB, hvJ, hvNC, hvKL]; unfold QCtx.gRun; push_cast; ring
  have hcnt : ∀ ρ < p, Z.e (X.cell (X.gRun j) (3 * ρ + 1)) = (bucketIdx X p ρ).length :=
    fun ρ hρ => (hBk j.isLt ρ hρ).2
  have P1 : PCtx X j p r l (zsl pre Z) :=
    ⟨by rw [pfr vND (by decide) (by decide) (by decide)]; exact hnd,
     fun t ht => by rw [pa]; exact hdisc t ht,
     by rw [pfr vR (by decide) (by decide) (by decide)]; exact hvR,
     by rw [pfr vP (by decide) (by decide) (by decide)]; exact hvP,
     by rw [pfr vUB (by decide) (by decide) (by decide)]; exact hvUB,
     by rw [pfr vONE (by decide) (by decide) (by decide)]; exact hvONE,
     hbase, fun ρ hρ => by rw [pe]; exact hcnt ρ hρ⟩
  set Ecl : ℕ → ℤ := fun x => if ∃ t < l.length, x = X.cell g (l.getD t 0 + X.Mx).toNat then 0
    else Z.e x with hEcl
  have hgub : g < X.ub := QTC.tg0_lt X j.isLt hi
  have hg6 : X.gRun j + 2 ≤ g := by have := QTC.tg0_ge X j i; omega
  have hR4 := QTC.gRun_ge X j
  have hRub := QTC.gRun_lt X j.isLt
  have heo : ∀ k m, k < X.ub → k ≠ g → Ecl (X.cell k m) = Z.e (X.cell k m) := by
    intro k m hk hkg
    simp only [hEcl]
    rw [if_neg]
    rintro ⟨t, -, h⟩
    exact QTC.cell_ne X m _ hk hgub hkg h
  have hel : ∀ q < X.gb, Ecl q = Z.e q := by
    intro q hq
    simp only [hEcl]
    rw [if_neg]
    rintro ⟨t, -, h⟩
    have := QTC.cell_ge X g (l.getD t 0 + X.Mx).toNat
    omega
  have heg : ∀ m, Ecl (X.cell g m) = 0 := by
    intro m
    simp only [hEcl]
    split_ifs with h
    · rfl
    · rw [hMk m, if_neg]
      intro hmem
      rw [← hlD, List.mem_toFinset] at hmem
      obtain ⟨t, ht, hte⟩ := List.mem_iff_getElem.mp hmem
      exact h ⟨t, ht, by rw [List.getD_eq_getElem _ _ ht, hte]; simp⟩
  let Good : ZS → Prop := fun Y => (∀ y, ¬ SCx y → Y.v y = (zsl pre Z).v y) ∧ Y.a = Z.a ∧
    Y.e = Ecl
  have goodP : ∀ Y, Good Y → PCtx X j p r l Y := by
    rintro Y ⟨hv, ha, he⟩
    exact P1.fr (fun y hy => hv y (kv_scx y hy)) (by rw [ha, pa])
      (fun ρ _ => by rw [he, pe]; exact heo _ _ (by omega) (by omega))
  have goodMX : ∀ Y, Good Y → Y.v vMX = X.Mx := fun Y h => by
    rw [h.1 vMX (by decide), pfr vMX (by decide) (by decide) (by decide), hvMX]
  have goodLL : ∀ Y, Good Y → Y.v vLL = X.LL := fun Y h => by
    rw [h.1 vLL (by decide), pfr vLL (by decide) (by decide) (by decide), hvLL]
  unfold t2HS
  refine ZRuns.seq (zsl_runs (E := E) (w := X.w) pre Z (by simp [pre, seqs, zok])
    (P := fun Y => Y = zsl pre Z) rfl) (fun Z1 hZ1 => ?_)
  subst hZ1
  refine ZRuns.seq (clrPass_runs E X j p r l (zsl pre Z) N P1 g
    (by rw [pfr vMX (by decide) (by decide) (by decide), hvMX])
    (by rw [pfr vGB (by decide) (by decide) (by decide), hvGB])
    (by rw [pfr vGK (by decide) (by decide) (by decide), hvGK]) hcg) (fun Z2 hZ2 => ?_)
  obtain ⟨c2v, c2a, c2e⟩ := hZ2
  have G2 : Good Z2 := ⟨fun y hy => c2v y (scx y hy).1, by rw [c2a, pa], by rw [c2e, pe]⟩
  refine ZRuns.seq (zsl_runs (E := E) (w := X.w) (.add 45 vMX vONE) Z2 trivial
    (P := fun Y => Y = Z2.setv 45 (Z2.v vMX + Z2.v vONE)) rfl) (fun Z3 hZ3 => ?_)
  subst hZ3
  have G3 : Good (Z2.setv 45 (Z2.v vMX + Z2.v vONE)) :=
    ⟨fun y hy => by rw [ZS.setv_v, if_neg (scx y hy).2.2.1]; exact G2.1 y hy, G2.2.1, G2.2.2⟩
  have h45 : (Z2.setv 45 (Z2.v vMX + Z2.v vONE)).v 45 = X.Mx + 1 := by
    rw [ZS.setv_v, if_pos rfl, goodMX Z2 G2, (goodP Z2 G2).vone]
  refine ZRuns.seq (sumPass_runs E X j p r l _ N (goodP _ G3)
    (by rw [h45, abs_le]; constructor <;> omega)) (fun Z4 hZ4 => ?_)
  obtain ⟨c4v, c4a, c4e, c46⟩ := hZ4
  have htb := (sum_list_le l (cntA X p r) ((X.Mx : ℤ) + 1) X.n (cntA_le X p r)).2
  rw [sum_eq_sLE X l hl p r, sLE_high X _ p r hla] at htb
  rw [h45, sum_eq_sLE X l hl p r, sLE_high X _ p r hla] at c46
  have G4 : Good Z4 := ⟨fun y hy => by rw [c4v y (scx y hy).1]; exact G3.1 y hy,
    by rw [c4a]; exact G3.2.1, by rw [c4e]; exact G3.2.2⟩
  refine ZRuns.seq (zsl_runs (E := E) (w := X.w) (.sub 54 vLL 46) Z4 trivial
    (P := fun Y => Y = Z4.setv 54 (Z4.v vLL - Z4.v 46)) rfl) (fun Z5 hZ5 => ?_)
  subst hZ5
  have G5 : Good (Z4.setv 54 (Z4.v vLL - Z4.v 46)) :=
    ⟨fun y hy => by rw [ZS.setv_v, if_neg (scx y hy).2.2.2.2.2]; exact G4.1 y hy,
      G4.2.1, G4.2.2⟩
  have h54 : (Z4.setv 54 (Z4.v vLL - Z4.v 46)).v 54 =
      X.LL - ((∑ a ∈ l.toFinset, cntA X p r a : ℕ) : ℤ) := by
    rw [ZS.setv_v, if_pos rfl, goodLL Z4 G4, c46]
  have hsb := N.sb
  have hlb := N.lb
  have hx5 : (iv X.w ((Z4.setv 54 (Z4.v vLL - Z4.v 46)).v 54)).toInt =
      (Z4.setv 54 (Z4.v vLL - Z4.v 46)).v 54 := by
    rw [h54]
    have : (0 : ℤ) ≤ ((∑ a ∈ l.toFinset, cntA X p r a : ℕ) : ℤ) := by positivity
    apply toInt_iv' N.hw
    · linarith
    · linarith
  refine ZRuns.seq (ZRuns.ite (P := fun Y => (∀ y, ¬ SCb y → y ≠ vAS →
      Y.v y = (Z4.setv 54 (Z4.v vLL - Z4.v 46)).v y) ∧ Y.a = (Z4.setv 54 (Z4.v vLL - Z4.v 46)).a ∧
      Y.e = (Z4.setv 54 (Z4.v vLL - Z4.v 46)).e ∧ Y.v vAS = aStar X l.toFinset p r ∧
      (∑ a ∈ l.toFinset.filter (· < aStar X l.toFinset p r), cntA X p r a) ≤ X.LL ∧
      |aStar X l.toFinset p r| ≤ (X.Mx : ℤ) + 1) hx5 (fun hneg => ?_) (fun hpos => ?_))
    (fun Z6 hZ6 => ?_)
  · have htot : ¬ (∑ a ∈ l.toFinset, cntA X p r a) ≤ X.LL := by
      rw [h54] at hneg; omega
    exact bisect_runs E X j p r l hl N _ (goodP _ G5) (goodMX _ G5) (goodLL _ G5) htot
  · have htot : (∑ a ∈ l.toFinset, cntA X p r a) ≤ X.LL := by
      rw [h54] at hpos; omega
    have has := aStar_tot X l.toFinset p r htot
    refine zsl_runs (.add vAS vMX vONE) _ trivial ⟨fun y _ hy' => ?_, rfl, rfl, ?_, ?_, ?_⟩
    · show (ZS.setv _ vAS _).v y = _
      rw [ZS.setv_v, if_neg hy']
    · show (ZS.setv _ vAS _).v vAS = _
      rw [ZS.setv_v, if_pos rfl, goodMX _ G5, (goodP _ G5).vone, has]
    · rw [has]
      exact le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)) htot
    · rw [has, abs_le]; constructor <;> omega
  obtain ⟨q1, q2, q3, q4, q5, q6⟩ := hZ6
  have G6 : Good Z6 := ⟨fun y hy => by
      rw [q1 y (scx y hy).2.1 (scx y hy).2.2.2.2.1]; exact G5.1 y hy,
    by rw [q2]; exact G5.2.1, by rw [q3]; exact G5.2.2⟩
  refine (tail_runs E X j p r l hl N Z6 (goodP Z6 G6) (goodLL Z6 G6) q4 q5 q6).mono le_rfl
    (fun Z7 hZ7 => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hZ7
  have hvZ : ∀ y, ¬ SCx y → y ≠ 41 → y ≠ 49 → y ≠ 50 → Z7.v y = Z.v y := by
    intro y h1 h2 h3 h4
    rw [t1 y (scx y h1).1 (scx y h1).2.2.1 (scx y h1).2.2.2.1, G6.1 y h1, pfr y h2 h3 h4]
  have ha7 : Z7.a = Z.a := by rw [t2]; exact G6.2.1
  have he7 : Z7.e = Ecl := by rw [t3]; exact G6.2.2
  have hlow : ∀ y : Fin NV, y.val < 26 ∨ y.val = 27 ∨ y.val = 31 ∨ y.val = 32 ∨ y.val = 39 →
      Z7.v y = Z.v y := fun y hy => by
    obtain ⟨k1, k2, k3, k4⟩ := low_ok y hy
    exact hvZ y k1 k2 k3 k4
  unfold ThInv
  refine ⟨QTC.varsOK_fr X Rl g hV (fun y hy => hlow y (Or.inl (by omega)))
      (by rw [hlow vGK (by decide)]; exact hvGK), ?_,
    QTC.discList_fr _ hDL (hlow vND (by decide)) (fun t => by rw [ha7]),
    QTC.tcom_fr X Rl runs dr j i hTC (fun y hy => hlow y (by unfold QTC.TV at hy; omega))
      (fun k m hk => by
        rw [he7]
        apply heo k m (by omega) (by omega)) (by rw [ha7]), by rw [t4, hlD], by rw [t5, hlD]⟩
  rw [he7, ha7]
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, -⟩ := hM
  refine ⟨fun k hk hk' => by rw [hel k hk']; exact m1 k hk hk', m2, m3, fun v hv => ?_,
    fun v hv => ?_, fun v hv => ?_, fun k hk hku m => ?_, hgub.le⟩
  · rw [heo 0 _ (by omega) (by omega)]; exact m4 v hv
  · rw [heo 1 _ (by omega) (by omega)]; exact m5 v hv
  · rw [heo 2 _ (by omega) (by omega)]; exact m6 v hv
  · rcases Nat.eq_or_lt_of_le hk with h | h
    · rw [← h]; exact heg m
    · rw [heo k m hku (by omega)]; exact m7 k (by omega) hku m

end RS3_QT_t2

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ Z : ZS,
      DInv X Rl runs dr j i (X.KK * X.LL) Z →
      ZRuns E X.w ph Z (k₀ * shTgt X) (ThInv X Rl runs dr j i) :=
  ⟨RS3_QT_t2.t2HS, RS3_QT_t2.t2HS_free.1, RS3_QT_t2.t2HS_free.2,
    400 * (Nat.log 2 S.H + S.kp + 4), fun X hXS E Rl runs dr hst j i hi Z hD => by
      obtain ⟨A, hA, h⟩ := RS3_QT_t2.main S hS X hXS E Rl runs dr hst j i hi Z hD
      refine h.mono ?_ (fun _ h => h)
      have := RS3_QT_t2.cost_ok X A hA
      subst hXS
      exact this⟩
