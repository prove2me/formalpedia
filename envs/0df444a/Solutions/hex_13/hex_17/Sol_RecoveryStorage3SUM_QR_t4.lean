-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.t4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:38:48.23906+00:00
-- url     : https://prove2.me/submissions/bd765433-b6e6-46ad-a11c-bc157a200ea4

import Mathlib
import Definitions.hex_99.hex_d0.Def_RecoveryStorage3SUM_QT

set_option autoImplicit false

namespace RS3_QT_t4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR
open Classical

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

theorem bnds (X : QCtx) (hS : X.S.OK) :
    (∀ k m, k < X.ub → m ≤ 4 * X.Rp → X.cell k m < 2 ^ (X.w - 1)) ∧
    X.Mx < 2 ^ (X.w - 1) ∧ (∀ k, k ≤ X.JJ + X.cs.length → Win X.w k) ∧
    X.n * X.n + 2 < 2 ^ (X.w - 1) ∧ X.Rp ≤ (2 ^ (Nat.log 2 (X.n + 2) + 1)) ^ 5 ∧ 8 ≤ X.w := by
  obtain ⟨hc, hac, -, -, -, -, -, -, hb⟩ := hS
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
  have hRT : X.Rp ≤ T := le_trans hRp (hpow _ (by omega))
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
  have hWw : X.W * X.w < 2 ^ X.w := by
    have h0 := X.hsto.1
    have := (X.mP 0).isLt
    show X.ws.length * X.w < _
    unfold QCtx.ws; rw [← h0]; exact this
  have hW8 : 8 * X.W < 2 ^ X.w :=
    lt_of_le_of_lt (by rw [mul_comm]; exact Nat.mul_le_mul_left _ hw8) hWw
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
  have h3 : T ≤ T ^ 5 := Nat.le_self_pow (by norm_num) _
  have h4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
  refine ⟨?_, by omega, ?_, ?_, hRp, hw8⟩
  · intro k m hk hm
    show X.W + 4 + X.as'.length + X.bs'.length + X.cs.length + k + X.ub * m < _
    have hm' : m ≤ 4 * T := by omega
    have h1 : X.ub * m ≤ 8 * T ^ 4 * (4 * T) := Nat.mul_le_mul hub hm'
    have h2 : 8 * T ^ 4 * (4 * T) = 32 * T ^ 5 := by ring
    omega
  · intro k hk
    unfold Win
    omega
  · have h1 : n * n ≤ T * T := Nat.mul_le_mul (by omega) (by omega)
    have h2 : T * T ≤ T ^ 5 := by
      calc T * T = T ^ 2 := by ring
        _ ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by norm_num)
    omega

abbrev vA0 : Fin NV := 40
abbrev vA1 : Fin NV := 41
abbrev vZ : Fin NV := 42

def pre4 : HS := seqs [.mul vA0 vNC vKL, .setc vA1 2, .add vA0 vA0 vA1, .mul vA0 vJ vA0,
  .setc vA1 5, .add vA0 vA0 vA1, .add vA0 vA0 vGB, .add vA1 vR vR, .mul vA1 vA1 vUB,
  .add vA0 vA0 vA1, .eget vZ vA0, .sub vZ vZ vCNT, .setc vA1 1, .sub vZ vZ vA1]
def wr4 : HS := seqs [.setc vA1 0, .aset aANS vI vA1]
def t4HS : HS := .seq pre4 (.ite vZ wr4 .skip)

theorem t4HS_free : t4HS.CoinFree ∧ t4HS.EvalFree := by
  simp [t4HS, pre4, wr4, seqs, HS.CoinFree, HS.EvalFree]

def addr4 (Z : ZS) : ℤ :=
  Z.v vJ * (Z.v vNC * Z.v vKL + 2) + 5 + Z.v vGB + (Z.v vR + Z.v vR) * Z.v vUB

theorem pre4_v (Z : ZS) : (zsl pre4 Z).v vZ = Z.e (addr4 Z).toNat - Z.v vCNT - 1 := by
  simp +decide [pre4, seqs, zsl, addr4]

theorem pre4_zok (w : ℕ) (Z : ZS) (h0 : 0 ≤ addr4 Z) (h1 : addr4 Z < 2 ^ (w - 1)) :
    zok w pre4 Z := by
  simp +decide [pre4, seqs, zok, zsl]
  simp [addr4] at h0 h1
  exact ⟨h0, h1⟩

theorem pre4_e (Z : ZS) : (zsl pre4 Z).e = Z.e := zsl_e_frame _ (by decide) _
theorem pre4_a (Z : ZS) : (zsl pre4 Z).a = Z.a := by
  funext t; exact zsl_a_frame _ t (by revert t; decide) Z
theorem pre4_vf (Z : ZS) (y : Fin NV) (hy : (y : ℕ) < 40) : (zsl pre4 Z).v y = Z.v y :=
  zsl_v_frame _ y (by revert y; decide) Z

section post
variable (X : QCtx) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
  (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ)

theorem ansMid_step (j : Fin X.JJ) (i : ℕ) (a a' : Fin NA → ℕ → ℤ)
    (h : AnsMid X Rl runs dr j i a) (h1 : ∀ i', i' ≠ i → a' aANS i' = a aANS i')
    (h2 : a' aANS i = if zPos X Rl runs dr j (X.cs.getD i 0) then a aANS i else 0) :
    AnsMid X Rl runs dr j (i + 1) a' := by
  intro i' hi'
  by_cases e : i' = i
  · subst e
    rw [h2, h i' hi']
    simp only [lt_irrefl, if_false, Nat.lt_succ_self, if_true]
    by_cases hz : zPos X Rl runs dr j (X.cs.getD i' 0)
    · rw [if_pos hz]
      by_cases hall : ∀ j' : Fin X.JJ, (j' : ℕ) < j → zPos X Rl runs dr j' (X.cs.getD i' 0)
      · rw [if_pos hall, if_pos]
        intro j' hj'
        rcases Nat.lt_or_ge (j' : ℕ) j with hl | hl
        · exact hall j' hl
        · have : j' = j := Fin.ext (by omega)
          rw [this]; exact hz
      · rw [if_neg hall, if_neg]
        intro hall'
        exact hall (fun j' hj' => hall' j' (by omega))
    · rw [if_neg hz, if_neg]
      intro hall'
      exact hz (hall' j (by omega))
  · rw [h1 i' e, h i' hi']
    have : (if i' < i then (j : ℕ) + 1 else j) = (if i' < i + 1 then (j : ℕ) + 1 else j) := by
      split_ifs <;> omega
    rw [this]

theorem post4 (j : Fin X.JJ) (i : ℕ) (Z Z' : ZS) (h : CntInv X Rl runs dr j i Z)
    (he : Z'.e = Z.e) (hv : ∀ y : Fin NV, (y : ℕ) < 23 → Z'.v y = Z.v y)
    (ha : ∀ t, t ≠ aANS → Z'.a t = Z.a t) (h1 : ∀ i', i' ≠ i → Z'.a aANS i' = Z.a aANS i')
    (h2 : Z'.a aANS i = if zPos X Rl runs dr j (X.cs.getD i 0) then Z.a aANS i else 0) :
    TInv X Rl runs dr j (i + 1) Z' ∧ BitOK X Rl Z'.e ∧
        Z'.v vI = i ∧ Z'.v vNC = X.cs.length ∧ Z'.v vONE2 = 1 := by
  obtain ⟨hV, hM, hT, -⟩ := h
  obtain ⟨t1, t2, t3, t4, t5, t6, t7, t8, t9, -⟩ := hT
  have hg : X.gRun j + 2 + (i + 1) * X.KK * X.LL = tg0 X j i + X.KK * X.LL := by
    unfold tg0; ring
  obtain ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15⟩ := hV
  have hV' : VarsOK X Rl (X.gRun j + 2 + (i + 1) * X.KK * X.LL) Z' := by
    rw [hg]
    exact ⟨by rw [hv vN (by decide)]; exact v1, by rw [hv vW (by decide)]; exact v2,
      by rw [hv vQB (by decide)]; exact v3, by rw [hv vNA (by decide)]; exact v4,
      by rw [hv vNB (by decide)]; exact v5, by rw [hv vNC (by decide)]; exact v6,
      by rw [hv vJJ (by decide)]; exact v7, by rw [hv vKK (by decide)]; exact v8,
      by rw [hv vLL (by decide)]; exact v9, by rw [hv vTT (by decide)]; exact v10,
      by rw [hv vSS (by decide)]; exact v11, by rw [hv vMX (by decide)]; exact v12,
      by rw [hv vGB (by decide)]; exact v13, by rw [hv vUB (by decide)]; exact v14,
      by rw [hv vGK (by decide)]; exact v15⟩
  have hM' : MemOK X Rl runs dr (X.gRun j + 2 + (i + 1) * X.KK * X.LL) Z'.e Z'.a := by
    rw [hg, he]
    obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hM
    exact ⟨m1, fun j' => by rw [ha aPR (by decide)]; exact m2 j',
      fun j' k i' => by rw [ha aOFFP (by decide), ha aOFFT (by decide)]; exact m3 j' k i',
      m4, m5, m6, m7, m8⟩
  refine ⟨⟨hV', hM', ?_, ansMid_step X Rl runs dr j i Z.a Z'.a t2 h1 h2,
    by rw [hv vJ (by decide)]; exact t3, by rw [hv vONE (by decide)]; exact t4,
    by rw [he]; exact t5, by rw [he]; exact t6⟩, by rw [he]; exact t9,
    by rw [hv vI (by decide)]; exact t7, by rw [hv vNC (by decide)]; exact v6,
    by rw [hv vONE2 (by decide)]; exact t8⟩
  intro m
  rw [he]
  have := t1 m
  push_cast at this ⊢
  linarith

end post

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

theorem zpos_iff (X : QCtx) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (j : Fin X.JJ) (c : ℤ) :
    zPos X Rl runs dr j c ↔ 0 < (congCount X.as'.toFinset X.bs'.toFinset (runs j).1
      (residue (runs j).1 c) : ℤ) - (cntT X Rl runs dr j c : ℤ) := Iff.rfl

theorem card_le (X : QCtx) (s : Finset (ℤ × ℤ)) (hs : s ⊆ X.as'.toFinset ×ˢ X.bs'.toFinset) :
    s.card ≤ X.n * X.n := by
  have hA : X.as'.toFinset.card ≤ X.n := by
    rw [← X.hleg.as_length]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.as'_subset x hx
  have hB : X.bs'.toFinset.card ≤ X.n := by
    rw [← X.hleg.bs_length]
    refine le_trans (Finset.card_le_card ?_) (List.toFinset_card_le _)
    intro x hx; simp only [List.mem_toFinset] at hx ⊢; exact X.hq.bs'_subset x hx
  calc s.card ≤ (X.as'.toFinset ×ˢ X.bs'.toFinset).card := Finset.card_le_card hs
    _ = X.as'.toFinset.card * X.bs'.toFinset.card := Finset.card_product _ _
    _ ≤ X.n * X.n := Nat.mul_le_mul hA hB

theorem main4 (S : QSt) (hS : S.OK) (X : QCtx) (hXS : X.S = S) (E : Env) (Rl : List ℤ)
    (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
    (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ) (hst : X.st = .ok Rl runs dr)
    (j : Fin X.JJ) (i : ℕ) (hi : i < X.cs.length) (Z : ZS) (h : CntInv X Rl runs dr j i Z) :
    ZRuns E X.w t4HS Z (zcost pre4 + (zcost wr4 + 5)) (fun Z' => TInv X Rl runs dr j (i + 1) Z' ∧
      BitOK X Rl Z'.e ∧ Z'.v vI = i ∧ Z'.v vNC = X.cs.length ∧ Z'.v vONE2 = 1) := by
  obtain ⟨hcell, -, hWin, hnn, -, hw8⟩ := bnds X (hXS ▸ hS)
  have hp := p_mem X Rl runs dr hst j
  set p := (runs j).1 with hp_def
  set c := X.cs.getD i 0
  set r := residue p c with hr_def
  have hrp : r < p := by
    have h0 : (0 : ℤ) < p := by exact_mod_cast hp.1.pos
    have := Int.emod_lt_of_pos c h0
    have := Int.emod_nonneg c h0.ne'
    simp only [hr_def, residue]; omega
  have hC := h
  obtain ⟨hV, hM, hT, hcnt⟩ := hC
  obtain ⟨-, -, t3, -, -, t6, t7, -, -, -, t11, t12, -, -, t15⟩ := hT
  have hNC : Z.v vNC = X.cs.length := hV.2.2.2.2.2.1
  have hGB : Z.v vGB = X.gb := hV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hUB : Z.v vUB = X.ub := hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hA : addr4 Z = (X.cell (X.gRun j + 1) (2 * r) : ℕ) := by
    unfold addr4 QCtx.cell QCtx.gRun
    rw [hGB, t3, hNC, t15, t12, hUB]
    push_cast; ring
  have hgr : X.gRun j + 1 < X.ub := by
    have h1 : X.gRun j + 2 ≤ X.ub := by
      unfold QCtx.gRun QCtx.ub
      have : (j : ℕ) * (2 + X.cs.length * X.KK * X.LL) + (2 + X.cs.length * X.KK * X.LL) ≤
          X.JJ * (2 + X.cs.length * X.KK * X.LL) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ j.2
      omega
    omega
  have hcb := hcell (X.gRun j + 1) (2 * r) hgr (by omega)
  have hcg : Z.e (addr4 Z).toNat = congCount X.as'.toFinset X.bs'.toFinset p r := by
    rw [hA, Int.toNat_natCast]; exact t6 j.2 r hrp
  have hz : (zsl pre4 Z).v vZ = (congCount X.as'.toFinset X.bs'.toFinset p r : ℤ) -
      (cntT X Rl runs dr j c : ℤ) - 1 := by
    rw [pre4_v, hcg, hcnt]
  have hcc : congCount X.as'.toFinset X.bs'.toFinset p r ≤ X.n * X.n :=
    card_le X _ (Finset.filter_subset _ _)
  have hct : cntT X Rl runs dr j c ≤ X.n * X.n :=
    card_le X _ (fun x hx => (Finset.mem_filter.1 hx).2.1)
  have hcc' : (congCount X.as'.toFinset X.bs'.toFinset p r : ℤ) ≤ (X.n : ℤ) * X.n := by
    exact_mod_cast hcc
  have hct' : (cntT X Rl runs dr j c : ℤ) ≤ (X.n : ℤ) * X.n := by exact_mod_cast hct
  have hnn' : (X.n : ℤ) * X.n + 2 < 2 ^ (X.w - 1) := by exact_mod_cast hnn
  have hiv : (iv X.w ((zsl pre4 Z).v vZ)).toInt = (zsl pre4 Z).v vZ := by
    apply toInt_iv' (by omega) <;> rw [hz] <;> linarith
  have hI1 : (zsl pre4 Z).v vI = i := by rw [pre4_vf Z vI (by decide)]; exact t7
  have hWi := hWin i (by omega)
  have hok : zok X.w pre4 Z := pre4_zok X.w Z (by rw [hA]; positivity)
    (by rw [hA]; exact_mod_cast hcb)
  refine ZRuns.seq' (k2 := max (zcost wr4) (zcost HS.skip) + 5) (zsl_runs pre4 Z hok (P := fun Z1 => Z1 = zsl pre4 Z) rfl) (fun Z1 hZ1 => ?_)
    (by simp [zcost])
  subst hZ1
  refine ZRuns.ite hiv (fun hneg => ?_) (fun hpos => ?_)
  · have hnz : ¬ zPos X Rl runs dr j c := by
      rw [zpos_iff]
      show ¬ (0 < (congCount X.as'.toFinset X.bs'.toFinset p r : ℤ) - (cntT X Rl runs dr j c : ℤ))
      rw [hz] at hneg; omega
    have hw4 : zsl wr4 (zsl pre4 Z) = ((zsl pre4 Z).setv vA1 0).seta aANS i 0 := by
      simp +decide [wr4, seqs, zsl, hI1]
    have hv1 : ((zsl pre4 Z).setv vA1 0).v vI = i := by
      rw [ZS.setv_v, if_neg (by decide), hI1]
    have hok4 : zok X.w wr4 (zsl pre4 Z) := by
      refine ⟨trivial, ⟨?_, ?_, ?_⟩, trivial⟩
      · show 0 ≤ ((zsl pre4 Z).setv vA1 0).v vI
        rw [hv1]; positivity
      · show ((zsl pre4 Z).setv vA1 0).v vI < 2 ^ (X.w - 1)
        rw [hv1]; unfold Win at hWi
        have : ((100 + 32 * i + 32 : ℕ) : ℤ) ≤ ((2 ^ (X.w - 1) : ℕ) : ℤ) := by exact_mod_cast hWi
        push_cast at this; omega
      · show Win X.w (((zsl pre4 Z).setv vA1 0).v vI).toNat
        rw [hv1, Int.toNat_natCast]; exact hWi
    refine zsl_runs wr4 _ hok4 ?_
    rw [hw4]
    refine post4 X Rl runs dr j i Z _ h (by simp [pre4_e]) (fun y hy => ?_) (fun t ht => ?_)
      (fun i' hi' => ?_) ?_
    · simp only [ZS.seta_v, ZS.setv_v]
      rw [if_neg (fun e => by rw [e] at hy; exact absurd hy (by decide)), pre4_vf Z y (by omega)]
    · funext k; simp [ht, pre4_a]
    · simp [hi', pre4_a]
    · rw [if_neg hnz]; simp
  · have hzp : zPos X Rl runs dr j c := by
      rw [zpos_iff]
      show 0 < (congCount X.as'.toFinset X.bs'.toFinset p r : ℤ) - (cntT X Rl runs dr j c : ℤ)
      rw [hz] at hpos; omega
    refine zsl_runs .skip _ trivial ?_
    refine post4 X Rl runs dr j i Z _ h (pre4_e Z) (fun y hy => pre4_vf Z y (by omega))
      (fun t _ => by show (zsl pre4 Z).a t = Z.a t; rw [pre4_a])
      (fun i' _ => by simp [zsl, pre4_a]) ?_
    rw [if_pos hzp]; simp [zsl, pre4_a]

end RS3_QT_t4

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) : ∃ ph : HS, ph.CoinFree ∧ ph.EvalFree ∧ ∃ k₀ : ℕ,
    ∀ X : QCtx, X.S = S → ∀ (E : Env) (Rl : List ℤ) (runs : Fin X.JJ → ℕ × (Fin X.KK → X.as.toFinset → Fin X.LL))
      (dr : Fin X.JJ × Fin X.KK × Fin X.LL → ℕ → ℕ), X.st = .ok Rl runs dr →
      ∀ (j : Fin X.JJ) (i : ℕ), i < X.cs.length → ∀ Z : ZS,
      CntInv X Rl runs dr j i Z →
      ZRuns E X.w ph Z k₀ (fun Z' => TInv X Rl runs dr j (i + 1) Z' ∧ BitOK X Rl Z'.e ∧
        Z'.v vI = i ∧ Z'.v vNC = X.cs.length ∧ Z'.v vONE2 = 1) :=
  ⟨RS3_QT_t4.t4HS, RS3_QT_t4.t4HS_free.1, RS3_QT_t4.t4HS_free.2, _,
    fun X hXS E Rl runs dr hst j i hi Z h => RS3_QT_t4.main4 S hS X hXS E Rl runs dr hst j i hi Z h⟩
