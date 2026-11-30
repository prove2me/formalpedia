-- Prove2me | solution 1 for RecoveryStorage3SUM.QR.cost_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:26:15.006428+00:00
-- url     : https://prove2.me/submissions/1c475ca5-d8b0-4df8-96a8-00f3d36a2ff1

import Mathlib
import Definitions.hex_97.hex_e5.Def_RecoveryStorage3SUM_QR2

set_option autoImplicit false

namespace RS3_QR4C
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR RecoveryStorage3SUM.Variant

lemma iroot_pow_le (x v : ℕ) (hv : 0 < v) : iroot x v ^ v ≤ x := by
  unfold iroot
  exact Nat.findGreatest_spec (P := fun r => r ^ v ≤ x) (Nat.zero_le x)
    (by simp [Nat.pos_iff_ne_zero.mp hv])

lemma rootP_le (n u v : ℕ) (hv : 0 < v) :
    (rootP n u v : ℝ) ≤ (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) := by
  have h := iroot_pow_le (n ^ u) v hv
  have h' : ((rootP n u v : ℝ)) ^ v ≤ ((n : ℝ) ^ u) := by
    unfold rootP; exact_mod_cast h
  have hv' : v ≠ 0 := Nat.pos_iff_ne_zero.mp hv
  calc (rootP n u v : ℝ) = (((rootP n u v : ℝ)) ^ v) ^ ((v : ℝ)⁻¹) :=
        (Real.pow_rpow_inv_natCast (by positivity) hv').symm
    _ ≤ ((n : ℝ) ^ u) ^ ((v : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h' (by positivity)
    _ = (n : ℝ) ^ ((u : ℝ) / (v : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), div_eq_mul_inv]

lemma rootP_le_N (n u v : ℕ) (hv : 0 < v) :
    (rootP n u v : ℝ) ≤ ((n : ℝ) + 2) ^ ((u : ℝ) / (v : ℝ)) :=
  le_trans (rootP_le n u v hv) (Real.rpow_le_rpow (by positivity) (by linarith) (by positivity))

lemma max_rootP_le_N (n u v : ℕ) (hv : 0 < v) :
    ((max 1 (rootP n u v) : ℕ) : ℝ) ≤ ((n : ℝ) + 2) ^ ((u : ℝ) / (v : ℝ)) := by
  have h3 : (1 : ℝ) ≤ ((n : ℝ) + 2) ^ ((u : ℝ) / (v : ℝ)) := Real.one_le_rpow (by linarith) (by positivity)
  push_cast
  exact max_le h3 (rootP_le_N n u v hv)

lemma lg_le_log (n : ℕ) : (lg n : ℝ) ≤ 3 * Real.log ((n : ℝ) + 2) := by
  have h1 := Real.natLog_le_logb (n + 2) 2
  have hl2 := Real.log_two_gt_d9
  have hN : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlN : Real.log 2 ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (by norm_num) hN
  have hl2p : 0 < Real.log 2 := by linarith
  unfold lg
  push_cast at h1 ⊢
  rw [Real.logb] at h1
  have h4 : Real.log ((n : ℝ) + 2) / Real.log 2 ≤ 3 / 2 * Real.log ((n : ℝ) + 2) := by
    rw [div_le_iff₀ hl2p]; nlinarith
  have h5 : (1 : ℝ) ≤ 3 / 2 * Real.log ((n : ℝ) + 2) := by nlinarith
  linarith

lemma log_le_lg (n : ℕ) : Real.log ((n : ℝ) + 2) ≤ (lg n : ℝ) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 2)
  have h' : ((n : ℝ) + 2) < (2 : ℝ) ^ (lg n) := by
    unfold lg; exact_mod_cast h
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have := Real.log_lt_log (by positivity) h'
  rw [Real.log_pow] at this
  have hlg : (0 : ℝ) ≤ lg n := Nat.cast_nonneg _
  nlinarith

lemma lg_le (n : ℕ) : lg n ≤ n + 2 := by
  unfold lg
  have := Nat.log_lt_of_lt_pow (b := 2) (y := n + 2) (x := n + 2) (by omega) Nat.lt_two_pow_self
  omega

noncomputable def C0f (kH kB kS kM kBk kF kT kO cJ cK kp lH q n0 CQ : ℝ) (eQ : ℕ) : ℝ :=
  kH * (kp + 2) + kB * (q * (n0 * n0 + 1) + 1) + kS * (6 * cJ * cK + cJ + 1) + kM * (6 + q) +
  cJ * (3 * kBk + kF * 5100006 + (kT * (6 * cK * (CQ * 8 ^ eQ + kp + lH + 6) + 7) + 7) * q + 19) +
  23 + kO * (q + 1)

lemma arith (kH kB kS kM kBk kF kT kO cJ cK kp lH q n0 CQ : ℝ) (eQ : ℕ)
    (hkH : 0 ≤ kH) (hkB : 0 ≤ kB) (hkS : 0 ≤ kS) (hkM : 0 ≤ kM) (hkBk : 0 ≤ kBk) (hkF : 0 ≤ kF)
    (hkT : 0 ≤ kT) (hkO : 0 ≤ kO) (hcJ : 0 ≤ cJ) (hcK : 0 ≤ cK) (hkp : 0 ≤ kp) (hlH : 0 ≤ lH)
    (hq : 0 ≤ q) (hn0 : 0 ≤ n0) (hCQ : 0 ≤ CQ)
    (N ℓ t T Q P n na nb nc s Rp fn ff B hdr scan maps bk fft tgt out : ℝ)
    (hN : 2 ≤ N) (hn : 0 ≤ n) (hnN : n ≤ N) (hℓ : 1 ≤ ℓ) (ht : 1 ≤ t) (hT : 1 ≤ T)
    (htT : t * T ≤ Q) (hQ : 1 ≤ Q) (hP : P = N * Q)
    (hna : na ≤ n) (hnb : nb ≤ n) (hnc0 : 0 ≤ nc) (hnc : nc ≤ q * n)
    (hs : s ≤ 3 * Q) (hRp : Rp ≤ P * ℓ ^ 3)
    (hfn : fn ≤ CQ * (8 * ℓ) ^ eQ * T + 1) (hff : ff ≤ 300000 * (n + 2 * Rp * (8 * ℓ)) + 1)
    (hB : B ≤ nc * (n0 * n0 + 1) + 1)
    (hhdr : hdr ≤ ℓ + kp + 1) (hscan : scan ≤ cJ * ℓ * (cK * ℓ) * (6 * t * ℓ ^ 2) + cJ * ℓ + 1)
    (hmaps : maps ≤ s * n + na + nb + nc + 1) (hbk : bk ≤ n + ℓ + 1)
    (hfft : fft ≤ na + nb + ℓ + 1 + ff)
    (htgt : tgt ≤ cK * ℓ * (6 * t * ℓ ^ 2) * (fn + ℓ + kp * ℓ + lH + 4) + 6 * t * ℓ ^ 2 + 1)
    (hout : out ≤ nc + 1) :
    kH * hdr + kB * B + kS * scan + kM * maps +
      cJ * ℓ * (kBk * bk + kF * fft + nc * (kT * tgt + 7) + 19) + 22 + kO * out + 1 ≤
      C0f kH kB kS kM kBk kF kT kO cJ cK kp lH q n0 CQ eQ * (P * ℓ ^ (eQ + 5)) := by
  have hN1 : (1:ℝ) ≤ N := by linarith
  have hNP : N ≤ P := by rw [hP]; exact le_mul_of_one_le_right (by linarith) hQ
  have hQP : Q ≤ P := by rw [hP]; exact le_mul_of_one_le_left (by linarith) hN1
  have hP1 : 1 ≤ P := by linarith
  have htQ : t ≤ Q := le_trans (le_mul_of_one_le_right (by linarith) hT) htT
  have hℓ0 : (0:ℝ) ≤ ℓ := by linarith
  have ht0 : (0:ℝ) ≤ t := by linarith
  have pw : ∀ k m : ℕ, k ≤ m → ℓ ^ k ≤ ℓ ^ m := fun k m h => pow_le_pow_right₀ hℓ h
  have p1 : ∀ k : ℕ, 1 ≤ ℓ ^ k := fun k => one_le_pow₀ hℓ
  set PL := P * ℓ ^ (eQ + 5) with hPL
  set R := P * ℓ ^ (eQ + 4) with hR
  set U := Q * ℓ ^ (eQ + 4) with hU
  have hPLR : PL = R * ℓ := by rw [hPL, hR, pow_succ]; ring
  have hRU : R = N * U := by rw [hR, hU, hP]; ring
  have hU1 : 1 ≤ U := one_le_mul_of_one_le_of_one_le hQ (p1 _)
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hP1 (p1 _)
  have hPL1 : 1 ≤ PL := one_le_mul_of_one_le_of_one_le hP1 (p1 _)
  have hRPL : R ≤ PL := by rw [hPLR]; exact le_mul_of_one_le_right (by linarith) hℓ
  have hNR : N ≤ R := by rw [hRU]; exact le_mul_of_one_le_right (by linarith) hU1
  have hℓR : ℓ ≤ R := by
    calc ℓ = 1 * ℓ ^ 1 := by ring
      _ ≤ P * ℓ ^ (eQ + 4) := mul_le_mul hP1 (pw 1 _ (by omega)) (by positivity) (by positivity)
  have hP4 : P * ℓ ^ 4 ≤ R := mul_le_mul_of_nonneg_left (pw 4 _ (by omega)) (by positivity)
  have hPPL : P ≤ PL := le_mul_of_one_le_right (by linarith) (p1 _)
  -- header
  have h_hdr : hdr ≤ (kp + 2) * PL := by
    have : kp ≤ kp * PL := le_mul_of_one_le_right hkp hPL1
    linarith
  -- scan
  have h_scan : scan ≤ (6 * cJ * cK + cJ + 1) * PL := by
    have a : t * ℓ ^ 4 ≤ PL :=
      mul_le_mul (le_trans htQ hQP) (pw 4 _ (by omega)) (by positivity) (by linarith)
    have e : cJ * ℓ * (cK * ℓ) * (6 * t * ℓ ^ 2) = 6 * cJ * cK * (t * ℓ ^ 4) := by ring
    have b1 : 6 * cJ * cK * (t * ℓ ^ 4) ≤ 6 * cJ * cK * PL :=
      mul_le_mul_of_nonneg_left a (by positivity)
    have b2 : cJ * ℓ ≤ cJ * PL := mul_le_mul_of_nonneg_left (le_trans hℓR hRPL) hcJ
    rw [e] at hscan; linarith
  -- maps
  have h_maps : maps ≤ (6 + q) * PL := by
    have a : s * n ≤ 3 * Q * N := mul_le_mul hs hnN hn (by positivity)
    have a2 : 3 * Q * N = 3 * P := by rw [hP]; ring
    have b : q * n ≤ q * PL := mul_le_mul_of_nonneg_left (by linarith) hq
    linarith
  have h_bk : bk ≤ 3 * R := by linarith
  have h_fft : fft ≤ 5100006 * R := by
    have a : Rp * ℓ ≤ P * ℓ ^ 4 := by
      have := mul_le_mul_of_nonneg_right hRp hℓ0
      calc Rp * ℓ ≤ P * ℓ ^ 3 * ℓ := this
        _ = P * ℓ ^ 4 := by ring
    linarith
  -- target
  set cF := CQ * 8 ^ eQ + kp + lH + 6 with hcF
  have h_tgt : tgt ≤ (6 * cK * cF + 7) * U := by
    set V := ℓ ^ (eQ + 1) * T with hV
    have hV1 : 1 ≤ V := one_le_mul_of_one_le_of_one_le (p1 _) hT
    have hℓV : ℓ ≤ V := by
      calc ℓ = ℓ ^ 1 * 1 := by ring
        _ ≤ ℓ ^ (eQ + 1) * T := mul_le_mul (pw 1 _ (by omega)) hT (by norm_num) (by positivity)
    have hfnV : CQ * (8 * ℓ) ^ eQ * T ≤ CQ * 8 ^ eQ * V := by
      rw [mul_pow, hV]
      have : ℓ ^ eQ * T ≤ ℓ ^ (eQ + 1) * T :=
        mul_le_mul_of_nonneg_right (pw _ _ (by omega)) (by linarith)
      have h8 : (0:ℝ) ≤ CQ * 8 ^ eQ := by positivity
      calc CQ * (8 ^ eQ * ℓ ^ eQ) * T = CQ * 8 ^ eQ * (ℓ ^ eQ * T) := by ring
        _ ≤ CQ * 8 ^ eQ * (ℓ ^ (eQ + 1) * T) := mul_le_mul_of_nonneg_left this h8
    have hF : fn + ℓ + kp * ℓ + lH + 4 ≤ cF * V := by
      have : kp * ℓ ≤ kp * V := mul_le_mul_of_nonneg_left hℓV hkp
      have : lH ≤ lH * V := le_mul_of_one_le_right hlH hV1
      rw [hcF]; linarith
    have hpos : 0 ≤ cK * ℓ * (6 * t * ℓ ^ 2) := by positivity
    have a := mul_le_mul_of_nonneg_left hF hpos
    have e : cK * ℓ * (6 * t * ℓ ^ 2) * (cF * V) = 6 * cK * cF * ((t * T) * ℓ ^ (eQ + 4)) := by
      rw [hV]; ring
    have hcF0 : 0 ≤ cF := by rw [hcF]; positivity
    have b : 6 * cK * cF * ((t * T) * ℓ ^ (eQ + 4)) ≤ 6 * cK * cF * U :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htT (by positivity)) (by positivity)
    have c : t * ℓ ^ 2 ≤ U := mul_le_mul htQ (pw 2 _ (by omega)) (by positivity) (by linarith)
    rw [e] at a
    linarith
  set cTg := 6 * cK * cF + 7 with hcTg
  have h_nc : nc * (kT * tgt + 7) ≤ (kT * cTg + 7) * q * R := by
    have a : kT * tgt + 7 ≤ (kT * cTg + 7) * U := by
      have := mul_le_mul_of_nonneg_left h_tgt hkT
      linarith
    have b := mul_le_mul_of_nonneg_left a hnc0
    have c : nc * U ≤ q * R := by
      rw [hRU]
      calc nc * U ≤ (q * n) * U := mul_le_mul_of_nonneg_right hnc (by linarith)
        _ ≤ (q * N) * U := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnN hq) (by linarith)
        _ = q * (N * U) := by ring
    have hc0 : 0 ≤ kT * cTg + 7 := by rw [hcTg, hcF]; positivity
    have d := mul_le_mul_of_nonneg_left c hc0
    calc nc * (kT * tgt + 7) ≤ nc * ((kT * cTg + 7) * U) := b
      _ = (kT * cTg + 7) * (nc * U) := by ring
      _ ≤ (kT * cTg + 7) * (q * R) := d
      _ = (kT * cTg + 7) * q * R := by ring
  set cR := 3 * kBk + kF * 5100006 + (kT * cTg + 7) * q + 19 with hcR
  have h_run : kBk * bk + kF * fft + nc * (kT * tgt + 7) + 19 ≤ cR * R := by
    have := mul_le_mul_of_nonneg_left h_bk hkBk
    have := mul_le_mul_of_nonneg_left h_fft hkF
    rw [hcR]; linarith
  have h_J : cJ * ℓ * (kBk * bk + kF * fft + nc * (kT * tgt + 7) + 19) ≤ cJ * cR * PL := by
    have := mul_le_mul_of_nonneg_left h_run (by positivity : 0 ≤ cJ * ℓ)
    rw [hPLR]; linarith
  have h_out : out ≤ (q + 1) * PL := by
    have b : q * n ≤ q * PL := mul_le_mul_of_nonneg_left (by linarith) hq
    linarith
  have h_B : B ≤ (q * (n0 * n0 + 1) + 1) * PL := by
    have b : q * n ≤ q * PL := mul_le_mul_of_nonneg_left (by linarith) hq
    have c := mul_le_mul_of_nonneg_right (le_trans hnc b) (by positivity : 0 ≤ n0 * n0 + 1)
    linarith
  have i1 := mul_le_mul_of_nonneg_left h_hdr hkH
  have i2 := mul_le_mul_of_nonneg_left h_B hkB
  have i3 := mul_le_mul_of_nonneg_left h_scan hkS
  have i4 := mul_le_mul_of_nonneg_left h_maps hkM
  have i5 := mul_le_mul_of_nonneg_left h_out hkO
  have hC : C0f kH kB kS kM kBk kF kT kO cJ cK kp lH q n0 CQ eQ =
      kH * (kp + 2) + kB * (q * (n0 * n0 + 1) + 1) + kS * (6 * cJ * cK + cJ + 1) + kM * (6 + q) +
      cJ * cR + 23 + kO * (q + 1) := by
    rw [C0f, hcR, hcTg, hcF]
  rw [hC]
  linarith

lemma len_le (l l' : List ℤ) (h1 : l.Nodup) (h2 : ∀ x ∈ l, x ∈ l') : l.length ≤ l'.length :=
  (List.subperm_of_subset h1 h2).length_le

set_option maxHeartbeats 400000 in
theorem core (S : QSt) (hS : S.OK) (K : QK) : ∃ (e : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : QCtx, X.S = S → ∀ B : ℕ, B ≤ X.cs.length * (X.cfg.n0 * X.cfg.n0 + 1) + 1 →
      K.kH * shHdr X + ((max (K.kB * B) (max 0 (cOk X K) + 5) + 5) + K.kO * shOut X) + 1 ≤
        softSteps C (3 / 2 + (S.cfg.a : ℝ) / S.cfg.c) e X.n := by
  obtain ⟨hc, hac, -⟩ := hS
  set C0 := C0f K.kH K.kB K.kS K.kM K.kBk K.kF K.kT K.kO S.cfg.cJ S.cfg.cK S.kp (Nat.log 2 S.H)
    S.q S.cfg.n0 |S.G.CQ| S.G.eQ with hC0
  have hC0pos : 0 < C0 := by rw [hC0, C0f]; positivity
  refine ⟨(S.G.eQ + 5), C0 * 3 ^ (S.G.eQ + 5), by positivity, ?_⟩
  intro X hX B hB
  have hlen : X.as.length = X.n := X.hleg.as_length
  have hc' : (0 : ℝ) < S.cfg.c := by exact_mod_cast hc
  have hac' : 2 * (S.cfg.a : ℝ) ≤ S.cfg.c := by exact_mod_cast hac
  set ε : ℝ := (S.cfg.a : ℝ) / S.cfg.c with hε
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hε, div_le_iff₀ hc']; linarith
  set N : ℝ := (X.n : ℝ) + 2 with hNdef
  have hN : (2 : ℝ) ≤ N := by have := (Nat.cast_nonneg X.n : (0:ℝ) ≤ X.n); linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set ℓ : ℝ := (lg X.n : ℝ) with hℓdef
  have hℓ1 : (1 : ℝ) ≤ ℓ := by rw [hℓdef]; unfold lg; push_cast; linarith [(Nat.cast_nonneg (Nat.log 2 (X.n + 2)) : (0 : ℝ) ≤ _)]
  have hℓN : ℓ ≤ N := by rw [hℓdef, hNdef]; exact_mod_cast lg_le X.n
  set Q : ℝ := N ^ (1 / 2 + ε) with hQ
  set P : ℝ := N ^ (3 / 2 + ε) with hPdef
  have hQ1 : 1 ≤ Q := Real.one_le_rpow (by linarith) (by linarith)
  have hP : P = N * Q := by
    rw [hPdef, hQ, show (3 / 2 + ε) = 1 + (1 / 2 + ε) by ring, Real.rpow_add hN0, Real.rpow_one]
  have hP2 : P ≤ N ^ 2 := by
    rw [hPdef, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  set t : ℝ := ((max 1 (rootP X.n (S.cfg.c - 2 * S.cfg.a) (2 * S.cfg.c)) : ℕ) : ℝ) with htdef
  set T : ℝ := ((max 1 (rootP X.n (2 * S.cfg.a) S.cfg.c) : ℕ) : ℝ) with hTdef
  have ht1 : 1 ≤ t := by rw [htdef]; exact_mod_cast le_max_left _ _
  have hT1 : 1 ≤ T := by rw [hTdef]; exact_mod_cast le_max_left _ _
  have ht' : t ≤ N ^ (1 / 2 - ε) := by
    have h := max_rootP_le_N X.n (S.cfg.c - 2 * S.cfg.a) (2 * S.cfg.c) (by omega)
    have he : ((S.cfg.c - 2 * S.cfg.a : ℕ) : ℝ) / ((2 * S.cfg.c : ℕ) : ℝ) = 1 / 2 - ε := by
      rw [Nat.cast_sub hac, hε]; push_cast; field_simp
    rw [he] at h; exact h
  have hT' : T ≤ N ^ (2 * ε) := by
    have h := max_rootP_le_N X.n (2 * S.cfg.a) S.cfg.c hc
    have he : ((2 * S.cfg.a : ℕ) : ℝ) / ((S.cfg.c : ℕ) : ℝ) = 2 * ε := by
      rw [hε]; push_cast; ring
    rw [he] at h; exact h
  have htT : t * T ≤ Q := by
    calc t * T ≤ N ^ (1 / 2 - ε) * N ^ (2 * ε) :=
          mul_le_mul ht' hT' (by linarith) (by positivity)
      _ = Q := by rw [hQ, ← Real.rpow_add hN0]; congr 1; ring
  -- ℕ equalities
  have eJ : X.JJ = S.cfg.cJ * lg X.n := by simp only [QCtx.JJ, Cfg.J, QCtx.cfg, hX, hlen]
  have eK : X.KK = S.cfg.cK * lg X.n := by simp only [QCtx.KK, Cfg.K, QCtx.cfg, hX, hlen]
  have eL : X.LL = 6 * (max 1 (rootP X.n (S.cfg.c - 2 * S.cfg.a) (2 * S.cfg.c)) * lg X.n ^ 2) := by
    simp only [QCtx.LL, Cfg.L, Cfg.tau, QCtx.cfg, hX, hlen]
  have eT : X.TT = max 1 (rootP X.n (2 * S.cfg.a) S.cfg.c) := by
    simp only [QCtx.TT, Cfg.T, QCtx.cfg, hX, hlen]
  have eRp : X.Rp = rootP X.n (3 * S.cfg.c + 2 * S.cfg.a) (2 * S.cfg.c) * lg X.n ^ 3 := by
    simp only [QCtx.Rp, Cfg.Rp, QCtx.cfg, hX, hlen]
  have es : X.cfg.s X.as.length = min (3 * rootP X.n (S.cfg.c + 2 * S.cfg.a) (2 * S.cfg.c)) X.n := by
    simp only [Cfg.s, QCtx.cfg, hX, hlen]
  have elg : X.lgn = lg X.n := rfl
  have ekp : X.kp = S.kp := by simp only [QCtx.kp, hX]
  have eH : X.H = S.H := by simp only [QCtx.H, hX]
  have eG : X.G = S.G := by simp only [QCtx.G, hX]
  have hnc : X.cs.length ≤ S.q * X.n := by have := X.hq.cs_length; rw [hX] at this; exact this
  have hna : X.as'.length ≤ X.n := hlen ▸ len_le _ _ X.hq.as'_nodup X.hq.as'_subset
  have hnb : X.bs'.length ≤ X.n := X.hleg.bs_length ▸ len_le _ _ X.hq.bs'_nodup X.hq.bs'_subset
  have hn0' : X.cfg.n0 = S.cfg.n0 := by simp only [QCtx.cfg, hX]
  -- real bounds
  have hJr : (X.JJ : ℝ) = S.cfg.cJ * ℓ := by rw [eJ]; push_cast; rfl
  have hRp : (X.Rp : ℝ) ≤ P * ℓ ^ 3 := by
    rw [eRp]; push_cast
    have h := rootP_le_N X.n (3 * S.cfg.c + 2 * S.cfg.a) (2 * S.cfg.c) (by omega)
    have he : ((3 * S.cfg.c + 2 * S.cfg.a : ℕ) : ℝ) / ((2 * S.cfg.c : ℕ) : ℝ) = 3 / 2 + ε := by
      rw [hε]; push_cast; field_simp
    rw [he] at h
    exact mul_le_mul_of_nonneg_right h (by positivity)
  have hRp0 : (0 : ℝ) ≤ X.Rp := Nat.cast_nonneg _
  have hs : (X.cfg.s X.as.length : ℝ) ≤ 3 * Q := by
    rw [es]
    have h := rootP_le_N X.n (S.cfg.c + 2 * S.cfg.a) (2 * S.cfg.c) (by omega)
    have he : ((S.cfg.c + 2 * S.cfg.a : ℕ) : ℝ) / ((2 * S.cfg.c : ℕ) : ℝ) = 1 / 2 + ε := by
      rw [hε]; push_cast; field_simp
    rw [he] at h
    have : (min (3 * rootP X.n (S.cfg.c + 2 * S.cfg.a) (2 * S.cfg.c)) X.n : ℝ) ≤
        3 * (rootP X.n (S.cfg.c + 2 * S.cfg.a) (2 * S.cfg.c) : ℝ) := by
      exact_mod_cast Nat.min_le_left _ _
    push_cast at this ⊢; linarith only [this, h]
  have hlog : Real.log (4 * (X.Rp : ℝ) + 2) ≤ 8 * ℓ := by
    have h1 : (X.Rp : ℝ) ≤ N ^ 5 := by
      calc (X.Rp : ℝ) ≤ P * ℓ ^ 3 := hRp
        _ ≤ N ^ 2 * N ^ 3 := mul_le_mul hP2 (pow_le_pow_left₀ (by linarith) hℓN 3) (by positivity) (by positivity)
        _ = N ^ 5 := by ring
    have h8 : (8 : ℝ) ≤ N ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hN 3; norm_num at this; linarith
    have h5 : (1 : ℝ) ≤ N ^ 5 := one_le_pow₀ (by linarith)
    have h2 : 4 * (X.Rp : ℝ) + 2 ≤ N ^ 8 := by
      have : N ^ 5 * 8 ≤ N ^ 5 * N ^ 3 := mul_le_mul_of_nonneg_left h8 (by positivity)
      have e : N ^ 8 = N ^ 5 * N ^ 3 := by ring
      linarith only [this, e, h1, h5]
    calc Real.log (4 * (X.Rp : ℝ) + 2) ≤ Real.log (N ^ 8) := Real.log_le_log (by linarith) h2
      _ = 8 * Real.log N := by rw [Real.log_pow]; norm_num
      _ ≤ 8 * ℓ := by have := log_le_lg X.n; rw [← hNdef, ← hℓdef] at this; linarith only [this]
  have hlog0 : 0 ≤ Real.log (4 * (X.Rp : ℝ) + 2) := Real.log_nonneg (by linarith)
  have hfn : (fnSteps X : ℝ) ≤ |S.G.CQ| * (8 * ℓ) ^ S.G.eQ * T + 1 := by
    have hy : 0 ≤ |S.G.CQ| * (8 * ℓ) ^ S.G.eQ * T := by positivity
    have hxy : X.G.CQ * Real.log (4 * (X.Rp : ℝ) + 2) ^ X.G.eQ * (X.TT : ℝ) ≤
        |S.G.CQ| * (8 * ℓ) ^ S.G.eQ * T := by
      rw [eG, eT, ← hTdef]
      have a : Real.log (4 * (X.Rp : ℝ) + 2) ^ S.G.eQ ≤ (8 * ℓ) ^ S.G.eQ :=
        pow_le_pow_left₀ hlog0 hlog _
      have b : S.G.CQ * Real.log (4 * (X.Rp : ℝ) + 2) ^ S.G.eQ ≤ |S.G.CQ| * (8 * ℓ) ^ S.G.eQ := by
        calc S.G.CQ * Real.log (4 * (X.Rp : ℝ) + 2) ^ S.G.eQ
            ≤ |S.G.CQ| * Real.log (4 * (X.Rp : ℝ) + 2) ^ S.G.eQ :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
          _ ≤ |S.G.CQ| * (8 * ℓ) ^ S.G.eQ := mul_le_mul_of_nonneg_left a (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right b (by linarith)
    unfold fnSteps
    have := Nat.ceil_mono hxy
    have h2 := Nat.ceil_lt_add_one hy
    have h3 : (⌈X.G.CQ * Real.log (4 * (X.Rp : ℝ) + 2) ^ X.G.eQ * (X.TT : ℝ)⌉₊ : ℝ) ≤
        (⌈|S.G.CQ| * (8 * ℓ) ^ S.G.eQ * T⌉₊ : ℝ) := by exact_mod_cast this
    linarith only [h2, h3]
  have hff : (fftSteps X : ℝ) ≤ 300000 * ((X.n : ℝ) + 2 * (X.Rp : ℝ) * (8 * ℓ)) + 1 := by
    have hl2 : Real.log (2 * (X.Rp : ℝ) + 1) ≤ 8 * ℓ :=
      le_trans (Real.log_le_log (by linarith) (by linarith)) hlog
    have hl20 : 0 ≤ Real.log (2 * (X.Rp : ℝ) + 1) := Real.log_nonneg (by linarith)
    have hx0 : 0 ≤ (300000 : ℝ) * ((X.n : ℝ) + 2 * (X.Rp : ℝ) * Real.log (2 * (X.Rp : ℝ) + 1)) := by
      positivity
    have hxy : (300000 : ℝ) * ((X.n : ℝ) + 2 * (X.Rp : ℝ) * Real.log (2 * (X.Rp : ℝ) + 1)) ≤
        300000 * ((X.n : ℝ) + 2 * (X.Rp : ℝ) * (8 * ℓ)) := by
      have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0:ℝ) ≤ 2 * (X.Rp : ℝ))
      linarith only [this]
    unfold fftSteps
    have h2 := Nat.ceil_lt_add_one hx0
    linarith only [h2, hxy]
  -- pieces
  have hhdr : (shHdr X : ℝ) ≤ ℓ + (S.kp : ℝ) + 1 := by
    unfold shHdr; rw [elg, ekp]; push_cast; rfl
  have hscan : (shScan X : ℝ) ≤ S.cfg.cJ * ℓ * (S.cfg.cK * ℓ) * (6 * t * ℓ ^ 2) + S.cfg.cJ * ℓ + 1 := by
    unfold shScan; rw [eJ, eK, eL]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← htdef, ← hℓdef]; apply le_of_eq; ring
  have hmaps : (shMaps X : ℝ) ≤ (X.cfg.s X.as.length : ℝ) * X.n + X.as'.length + X.bs'.length +
      X.cs.length + 1 := by
    unfold shMaps; push_cast; rfl
  have hbk : (shBk X : ℝ) ≤ X.n + ℓ + 1 := by unfold shBk; rw [elg]; push_cast; rfl
  have hfft : (shFft X : ℝ) ≤ X.as'.length + X.bs'.length + ℓ + 1 + (fftSteps X : ℝ) := by
    unfold shFft; rw [elg]; push_cast; rfl
  have htgt : (shTgt X : ℝ) ≤ S.cfg.cK * ℓ * (6 * t * ℓ ^ 2) *
      ((fnSteps X : ℝ) + ℓ + S.kp * ℓ + (Nat.log 2 S.H : ℝ) + 4) + 6 * t * ℓ ^ 2 + 1 := by
    unfold shTgt; rw [eK, eL, elg, ekp, eH]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    rw [← htdef, ← hℓdef]; apply le_of_eq; ring
  have hout : (shOut X : ℝ) ≤ X.cs.length + 1 := by unfold shOut; push_cast; rfl
  have hBr : (B : ℝ) ≤ X.cs.length * (S.cfg.n0 * S.cfg.n0 + 1) + 1 := by
    rw [hn0'] at hB; exact_mod_cast hB
  have hA := arith K.kH K.kB K.kS K.kM K.kBk K.kF K.kT K.kO S.cfg.cJ S.cfg.cK S.kp (Nat.log 2 S.H)
    S.q S.cfg.n0 |S.G.CQ| S.G.eQ (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) (by positivity) (by positivity) (abs_nonneg _)
    N ℓ t T Q P X.n X.as'.length X.bs'.length X.cs.length _ X.Rp _ _ B _ _ _ _ _ _ _
    hN (by positivity) (by linarith) hℓ1 ht1 hT1 htT hQ1 hP (by exact_mod_cast hna)
    (by exact_mod_cast hnb) (by positivity) (by exact_mod_cast hnc) hs hRp hfn hff hBr hhdr hscan
    hmaps hbk hfft htgt hout
  rw [← hC0] at hA
  -- the nat inequality
  have hm : max (K.kB * B) (max 0 (cOk X K) + 5) ≤ K.kB * B + (cOk X K + 5) :=
    max_le (Nat.le_add_right _ _) (by rw [Nat.zero_max]; exact Nat.le_add_left _ _)
  have hm' : ((max (K.kB * B) (max 0 (cOk X K) + 5) : ℕ) : ℝ) ≤ K.kB * B + (cOk X K + 5) := by
    exact_mod_cast hm
  have hcOk : (cOk X K : ℝ) = K.kS * shScan X + (K.kM * shMaps X + (S.cfg.cJ * ℓ *
      (K.kBk * shBk X + (K.kF * shFft X + (X.cs.length * (K.kT * shTgt X + 7) + 12)) + 7) + 12)) := by
    unfold cOk cRun; push_cast; rw [hJr]
  have hfin : (((K.kH * shHdr X + ((max (K.kB * B) (max 0 (cOk X K) + 5) + 5) + K.kO * shOut X) + 1 : ℕ)
      : ℝ)) ≤ C0 * (P * ℓ ^ (S.G.eQ + 5)) := by
    generalize hMdef : max (K.kB * B) (max 0 (cOk X K) + 5) = M at hm
    have hm2 : (M : ℝ) ≤ K.kB * B + (cOk X K + 5) := by exact_mod_cast hm
    push_cast
    linarith only [hm2, hA, hcOk]
  have hlE : ℓ ^ (S.G.eQ + 5) ≤ 3 ^ (S.G.eQ + 5) * Real.log N ^ (S.G.eQ + 5) := by
    rw [← mul_pow]
    have := lg_le_log X.n; rw [← hNdef, ← hℓdef] at this
    exact pow_le_pow_left₀ (by linarith) this _
  have hfin2 : C0 * (P * ℓ ^ (S.G.eQ + 5)) ≤ softBound (C0 * 3 ^ (S.G.eQ + 5)) (3 / 2 + (S.cfg.a : ℝ) / S.cfg.c) (S.G.eQ + 5) X.n := by
    unfold softBound
    rw [← hNdef, ← hε, ← hPdef]
    have := mul_le_mul_of_nonneg_left hlE (by positivity : (0:ℝ) ≤ C0 * P)
    linarith only [this]
  unfold softSteps
  exact_mod_cast le_trans (le_trans hfin hfin2) (Nat.le_ceil _)

end RS3_QR4C

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RS3_RR RecoveryStorage3SUM.QR

/-- `cost_bound` from any brute-shape bound `shBrute X ≤ |C′|(n0²+1)+1` (false for the current
`shBrute`, true for `|C′|(min |A′| n0 · min |B′| n0 + 1) + 1`). -/
theorem solution_of (hBr : ∀ X : QCtx, shBrute X ≤ X.cs.length * (X.cfg.n0 * X.cfg.n0 + 1) + 1)
    (S : QSt) (hS : S.OK) (K : QK) : ∃ (e : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : QCtx, X.S = S →
      qrCost X K + 1 ≤ softSteps C (3 / 2 + (S.cfg.a : ℝ) / S.cfg.c) e X.n := by
  obtain ⟨e, C, hC, h⟩ := RS3_QR4C.core S hS K
  exact ⟨e, C, hC, fun X hX => by unfold qrCost; exact h X hX _ (hBr X)⟩

/-- The arithmetic of the proposed corrected shape. -/
theorem fixed_shape_bound (c a b n0 : ℕ) :
    c * (min a n0 * min b n0 + 1) + 1 ≤ c * (n0 * n0 + 1) + 1 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul (min_le_right _ _) (min_le_right _ _)) _)) _

open RecoveryStorage3SUM.QR in
theorem solution (S : QSt) (hS : S.OK) (K : QK) : ∃ (e : ℕ) (C : ℝ), 0 < C ∧
    ∀ X : QCtx, X.S = S →
      qrCost X K + 1 ≤ softSteps C (3 / 2 + (S.cfg.a : ℝ) / S.cfg.c) e X.n :=
  solution_of (fun X => by unfold shBrute; exact fixed_shape_bound _ _ _ _) S hS K
