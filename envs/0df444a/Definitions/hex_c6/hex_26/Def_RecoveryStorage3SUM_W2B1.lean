-- Prove2me | Definitions.hex_c6.hex_26.Def_RecoveryStorage3SUM_W2B1
-- name    : RecoveryStorage3SUM_W2B1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:08:05.382055+00:00
-- url     : https://prove2.me/theorems/c6268f8a-9036-435f-8fa2-f2ebd0060739
-- title:
--   FFT program: prologue and histograms
-- statement:
--   The prologue of the FFT program, which computes $k=\lceil\log_2 2p\rceil$, $L$, $S$, $LS$ and $\lfloor LS/2\rfloor$, and the program building the scaled residue histograms.
--
--   This is part of the machine-level proof of Lemma 2.1 (the fixed-point FFT program); it contains program fragments together with their verified run specifications.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Definitions.hex_57.hex_8e.Def_RecoveryStorage3SUM_W2A2

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

def headHS : HS := seqs [.setc 9 0, .eget 0 9, .setc 9 1, .eget 1 9, .setc 9 2, .eget 2 9,
  .sub 10 1 2, .ite 10 (.mov 3 2) (.mov 3 1), .setc 4 0, .setc 5 1, .add 11 0 0, .sub 12 5 11]

def orderBody : HS := seqs [.add 5 5 5, .setc 13 1, .add 4 4 13, .sub 12 5 11]

def scale1 : HS := seqs [.setc 13 2, .add 46 3 13, .mul 47 5 46, .mul 47 47 47, .mul 47 47 47,
  .mul 47 47 47, .setc 13 (2 ^ 20), .mul 6 47 13, .mul 7 5 6]

def scale2 : HS := seqs [.setc 13 2, .udiv 8 7 13]

def scaleHS : HS := .seq scale1 scale2

theorem zsl_scale1 (Y : ZS) (L n : ℕ) (h3 : Y.v 3 = n) (h5 : Y.v 5 = L) :
    (zsl scale1 Y).v 6 = (scale L n : ℕ) ∧ (zsl scale1 Y).v 7 = ((L * scale L n : ℕ) : ℤ) ∧
    (∀ y : Fin NV, y ≠ 6 → y ≠ 7 → y ≠ 13 → y ≠ 46 → y ≠ 47 → (zsl scale1 Y).v y = Y.v y) ∧
    (zsl scale1 Y).a = Y.a ∧ (zsl scale1 Y).e = Y.e := by
  refine ⟨?_, ?_, fun y y1 y2 y3 y4 y5 => ?_, ?_, ?_⟩
  · simp only [scale1, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h3, h5, scale]
    push_cast; ring
  · simp only [scale1, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h3, h5, scale]
    push_cast; ring
  · simp [scale1, seqs, zsl, y1, y2, y3, y4, y5]
  · simp [scale1, seqs, zsl]
  · simp [scale1, seqs, zsl]

def prologHS : HS := .seq headHS (.seq (.loop 12 orderBody) scaleHS)

theorem order_pos (p : ℕ) (hp : 1 ≤ p) : 1 ≤ order p := by
  unfold order; exact Nat.clog_pos (by norm_num) (by omega)

theorem order_spec (p : ℕ) (hp : 1 ≤ p) : 2 * p ≤ 2 ^ order p ∧ 2 ^ order p < 4 * p := by
  unfold order
  refine ⟨Nat.le_pow_clog (by norm_num) _, ?_⟩
  have h1 := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * p) (by omega)
  have h2 := Nat.clog_pos (b := 2) (n := 2 * p) (by norm_num) (by omega)
  have h1' : 2 ^ (Nat.clog 2 (2 * p) - 1) < 2 * p := h1
  have : 2 ^ Nat.clog 2 (2 * p) = 2 * 2 ^ (Nat.clog 2 (2 * p) - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega

theorem order_eq (p j : ℕ) (hp : 1 ≤ p) (h1 : 2 * p ≤ 2 ^ j) (h2 : j = 0 ∨ 2 ^ (j - 1) < 2 * p) :
    j = order p := by
  unfold order
  apply le_antisymm
  · rcases h2 with h2 | h2
    · omega
    · by_contra hc
      have : Nat.clog 2 (2 * p) ≤ j - 1 := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at this
      omega
  · exact Nat.clog_le_of_le_pow h1

theorem prolog_runs {E : Env} {w : ℕ} (hw : 0 < w) (Z : ZS) (p la lb : ℕ) (hp : 1 ≤ p)
    (he0 : Z.e 0 = p) (he1 : Z.e 1 = la) (he2 : Z.e 2 = lb)
    (hR : 4 * ((2 ^ order p * scale (2 ^ order p) (max la lb) : ℕ) : ℤ) < 2 ^ (w - 1)) :
    ZRuns E w prologHS Z (zcost headHS + (((order p + 1) * (zcost orderBody + 5) + 5) + zcost scaleHS))
      (fun Z' => Z'.v 0 = p ∧ Z'.v 1 = la ∧ Z'.v 2 = lb ∧ Z'.v 3 = (max la lb : ℕ) ∧
        Z'.v 4 = (order p : ℕ) ∧ Z'.v 5 = ((2 ^ order p : ℕ) : ℤ) ∧
        Z'.v 6 = (scale (2 ^ order p) (max la lb) : ℕ) ∧
        Z'.v 7 = ((2 ^ order p * scale (2 ^ order p) (max la lb) : ℕ) : ℤ) ∧
        Z'.v 8 = ((2 ^ order p * scale (2 ^ order p) (max la lb) / 2 : ℕ) : ℤ) ∧
        Z'.a = Z.a ∧ Z'.e = Z.e) := by
  set k := order p with hk
  set n' := max la lb with hn'
  set S := scale (2 ^ k) n' with hS
  obtain ⟨hk1, hk2⟩ := order_spec p hp
  rw [← hk] at hk1 hk2
  have hS0 : 0 < S := by rw [hS, scale]; positivity
  have hLS : ((2 ^ k * S : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : (0 : ℤ) ≤ ((2 ^ k * S : ℕ) : ℤ) := by positivity
    linarith
  have hn'S : n' + 2 ≤ S := by
    rw [hS, scale]
    have : 0 < 2 ^ 20 * (2 ^ k) ^ 8 := by positivity
    have : n' + 2 ≤ (n' + 2) ^ 8 := Nat.le_self_pow (by norm_num) _
    nlinarith
  have hLbig : 2 ^ k ≤ 2 ^ k * S := Nat.le_mul_of_pos_right _ (by omega)
  have hSbig : S ≤ 2 ^ k * S := Nat.le_mul_of_pos_left _ (by positivity)
  have hpR : (4 * p : ℤ) < 2 ^ (w - 1) := by
    have : (4 : ℤ) * p ≤ 4 * ((2 ^ k * S : ℕ) : ℤ) := by
      exact_mod_cast (by omega : 4 * p ≤ 4 * (2 ^ k * S))
    linarith
  have hnR : ((n' + 2 : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((n' + 2 : ℕ) : ℤ) ≤ ((2 ^ k * S : ℕ) : ℤ) := by exact_mod_cast (by omega : n' + 2 ≤ 2 ^ k * S)
    linarith
  have hla : la ≤ n' := le_max_left _ _
  have hlb : lb ≤ n' := le_max_right _ _

  have hok1 : zok w headHS Z := by
    simp only [headHS, seqs, zok, zok_seq, zsl, ZS.setv_v, ZS.setv_e, Fin.reduceEq, if_true,
      if_false, true_and, and_true]
    refine ⟨⟨le_refl _, by positivity⟩, ⟨zero_le_one, by
      have : (1 : ℤ) ≤ 2 ^ (w - 1) := one_le_pow₀ (by norm_num)
      linarith [show (1:ℤ) < 2 ^ (w-1) by linarith [hpR, show (1:ℤ) ≤ p by exact_mod_cast hp]]⟩,
      ⟨by norm_num, by linarith [show (1:ℤ) ≤ p by exact_mod_cast hp]⟩, ?_⟩
    simp only [Int.toNat_zero, Int.toNat_one, show (2 : ℤ).toNat = 2 by rfl, he1, he2]
    refine ⟨?_, by split_ifs <;> trivial⟩
    first | apply toInt_iv' hw | apply bmod_id hw
    · have : (lb : ℤ) ≤ (n' : ℤ) := by exact_mod_cast hlb
      push_cast at hnR; linarith [show (0:ℤ) ≤ la by positivity]
    · have : (la : ℤ) ≤ (n' : ℤ) := by exact_mod_cast hla
      push_cast at hnR; linarith [show (0:ℤ) ≤ lb by positivity]
  have H1 := zsl_runs (E := E) headHS Z hok1 (P := fun Y => Y = zsl headHS Z) rfl
  unfold prologHS
  refine ZRuns.seq H1 (fun Z1 hZ1 => ?_)
  subst hZ1
  have hmax : (if (la : ℤ) - lb < 0 then (lb : ℤ) else la) = (n' : ℤ) := by
    rw [hn']; split_ifs with h <;> push_cast <;> omega
  have hZ1v : (zsl headHS Z).v 0 = p ∧ (zsl headHS Z).v 1 = la ∧ (zsl headHS Z).v 2 = lb ∧
      (zsl headHS Z).v 3 = n' ∧ (zsl headHS Z).v 4 = 0 ∧ (zsl headHS Z).v 5 = 1 ∧
      (zsl headHS Z).v 11 = 2 * p ∧ (zsl headHS Z).v 12 = 1 - 2 * p := by
    by_cases h : (la : ℤ) - lb < 0
    · rw [if_pos h] at hmax
      simp only [headHS, seqs, zsl, zsl_seq, ZS.setv_v, ZS.setv_e, Fin.reduceEq, if_true, if_false,
        Int.toNat_zero, Int.toNat_one, show (2 : ℤ).toNat = 2 by rfl, he0, he1, he2, h]
      refine ⟨trivial, trivial, trivial, hmax, trivial, trivial, by ring, by ring⟩
    · rw [if_neg h] at hmax
      simp only [headHS, seqs, zsl, zsl_seq, ZS.setv_v, ZS.setv_e, Fin.reduceEq, if_true, if_false,
        Int.toNat_zero, Int.toNat_one, show (2 : ℤ).toNat = 2 by rfl, he0, he1, he2, h]
      refine ⟨trivial, trivial, trivial, hmax, trivial, trivial, by ring, by ring⟩
  have hZ1a : (zsl headHS Z).a = Z.a := by
    funext t; exact zsl_a_frame headHS t (by revert t; decide) Z
  have hZ1e : (zsl headHS Z).e = Z.e := zsl_e_frame headHS (by decide) Z

  let Inv : ZS → Prop := fun Y => ∃ j : ℕ, Y.v 4 = j ∧ Y.v 5 = ((2 ^ j : ℕ) : ℤ) ∧
    Y.v 11 = 2 * p ∧ Y.v 12 = ((2 ^ j : ℕ) : ℤ) - 2 * p ∧ (j = 0 ∨ 2 ^ (j - 1) < 2 * p) ∧
    Y.v 0 = p ∧ Y.v 1 = la ∧ Y.v 2 = lb ∧ Y.v 3 = (n' : ℤ) ∧ Y.a = Z.a ∧ Y.e = Z.e
  have hpow : ∀ j : ℕ, (j = 0 ∨ 2 ^ (j - 1) < 2 * p) → 2 ^ j < 4 * p := by
    intro j hj
    rcases hj with rfl | hj
    · simp; omega
    · rcases j with _ | j
      · simp; omega
      · simp only [Nat.add_sub_cancel] at hj; rw [pow_succ]; omega
  obtain ⟨z0, z1, z2, z3, z4, z5, z11, z12⟩ := hZ1v
  have hI0 : Inv (zsl headHS Z) := ⟨0, by rw [z4]; rfl, by rw [z5]; rfl, z11,
    by rw [z12]; simp, Or.inl rfl, z0, z1, z2, z3, hZ1a, hZ1e⟩
  have hloop := zwhile (E := E) (w := w) 12 orderBody Inv (fun Y => k - (Y.v 4).toNat)
    (zcost orderBody)
    (by
      rintro Y ⟨j, h4, h5, h11, h12, hj, -⟩
      have := hpow j hj
      rw [h12]; apply toInt_iv' hw
      · have : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by positivity
        linarith
      · have : ((2 ^ j : ℕ) : ℤ) < 4 * p := by exact_mod_cast this
        linarith [show (0 : ℤ) ≤ p by positivity])
    (by
      rintro Y ⟨j, h4, h5, h11, h12, hj, h0, h1, h2, h3, ha, he⟩ hneg
      refine zsl_runs orderBody Y (by simp [orderBody, seqs, zok]) ?_
      have hlt : 2 ^ j < 2 * p := by
        rw [h12] at hneg; exact_mod_cast (show ((2 ^ j : ℕ) : ℤ) < 2 * p by linarith)
      have hjk : j < k := by
        rw [hk]; unfold order; exact (Nat.lt_clog_iff_pow_lt (by norm_num)).mpr hlt
      refine ⟨⟨j + 1, ?_, ?_, ?_, ?_, Or.inr (by simpa using hlt), ?_⟩, ?_⟩ <;>
        simp only [orderBody, seqs, zsl, zsl_seq, ZS.setv_v, ZS.setv_a, ZS.setv_e, Fin.reduceEq,
          if_true, if_false, h4, h5, h11, h0, h1, h2, h3, ha, he, and_self]
      · push_cast; ring
      · push_cast; ring
      · push_cast; ring
      · simp only [h4, Int.toNat_natCast]
        have : ((j : ℤ) + 1).toNat = j + 1 := by omega
        rw [this]; omega)
    (zsl headHS Z) hI0
  have hμ0 : k - ((zsl headHS Z).v 4).toNat = k := by rw [z4]; simp
  rw [hμ0] at hloop
  refine ZRuns.seq' (k2 := zcost scaleHS) hloop (fun Z2 hZ2 => ?_)
    (by have := Nat.le_succ k; nlinarith)
  obtain ⟨⟨j, h4, h5, h11, h12, hj, h0, h1, h2, h3, ha, he⟩, hnn⟩ := hZ2
  have hjk : j = k := by
    rw [h12] at hnn
    exact order_eq p j hp (by exact_mod_cast (show (2 * p : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) by linarith)) hj
  subst hjk

  obtain ⟨s6, s7, sv, sa, se⟩ := zsl_scale1 Z2 (2 ^ order p) n' h3 h5
  unfold scaleHS
  refine ZRuns.seq (zsl_runs scale1 Z2 (by simp [scale1, seqs, zok])
    (P := fun Y => Y = zsl scale1 Z2) rfl) (fun Z3 hZ3 => ?_)
  subst hZ3
  have hL0 : (0 : ℤ) ≤ ((2 ^ order p * S : ℕ) : ℤ) := by positivity
  refine zsl_runs scale2 _ ?_ ?_
  · simp only [scale2, seqs, zok, zok_seq, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false,
      true_and, and_true, s7]
    have hp1 : (1 : ℤ) ≤ p := by exact_mod_cast hp
    exact ⟨hL0, hLS, by norm_num, by linarith⟩
  · have hv : ∀ y : Fin NV, y ≠ 8 → y ≠ 13 → (zsl scale2 (zsl scale1 Z2)).v y = (zsl scale1 Z2).v y := by
      intro y y1 y2; simp [scale2, seqs, zsl, y1, y2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hv 0 (by decide) (by decide), sv 0 (by decide) (by decide) (by decide) (by decide) (by decide), h0]
    · rw [hv 1 (by decide) (by decide), sv 1 (by decide) (by decide) (by decide) (by decide) (by decide), h1]
    · rw [hv 2 (by decide) (by decide), sv 2 (by decide) (by decide) (by decide) (by decide) (by decide), h2]
    · rw [hv 3 (by decide) (by decide), sv 3 (by decide) (by decide) (by decide) (by decide) (by decide), h3]
    · rw [hv 4 (by decide) (by decide), sv 4 (by decide) (by decide) (by decide) (by decide) (by decide), h4]
    · rw [hv 5 (by decide) (by decide), sv 5 (by decide) (by decide) (by decide) (by decide) (by decide), h5]
    · rw [hv 6 (by decide) (by decide), s6]
    · rw [hv 7 (by decide) (by decide), s7]
    · simp only [scale2, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, s7]
      push_cast; rfl
    · simp only [scale2, seqs, zsl, ZS.setv_a, sa, ha]
    · simp only [scale2, seqs, zsl, ZS.setv_e, se, he]

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

theorem hist_take_succ (p : ℕ) (xs : List ℤ) (i l : ℕ) (hi : i < xs.length) :
    hist p (xs.take (i + 1)) l =
      hist p (xs.take i) l + if residue p (xs.getD i 0) = l then 1 else 0 := by
  rw [List.take_succ, List.getElem?_eq_getElem hi]
  simp only [hist, List.filter_append, List.length_append, Option.toList_some]
  rw [List.getD_eq_getElem _ _ hi]
  by_cases h : residue p xs[i] = l
  · simp [List.filter_cons, h]
  · simp [List.filter_cons, h]

theorem zsl_resV (o a p t : Fin NV) (hot : o ≠ t) (hoa : o ≠ a) (hop : o ≠ p) (hta : t ≠ a)
    (htp : t ≠ p) (Z : ZS) :
    zsl (resHS o a p t) Z = (Z.setv o (if Z.v a < 0 then (Z.v p - (-Z.v a) % Z.v p) % Z.v p
      else Z.v a % Z.v p)).setv t 0 := by
  unfold resHS
  by_cases ha : Z.v a < 0
  · rw [zsl, if_pos ha, if_pos ha]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm,
      hop.symm, hta.symm, htp.symm] <;> split_ifs <;> simp_all
  · rw [zsl, if_neg ha, if_neg ha]
    apply ZS.ext' <;> intros <;> simp [seqs, zsl, hot, hoa, hop, hta, htp, hot.symm, hoa.symm,
      hop.symm, hta.symm, htp.symm] <;> split_ifs <;> simp_all

theorem resV_eq (a p : ℤ) (hp : 0 < p) :
    (if a < 0 then (p - (-a) % p) % p else a % p) = a % p := by
  split_ifs
  · exact emod_neg_formula a p hp
  · rfl

def histBody (arr : Fin NA) : HS :=
  seqs [.add 53 50 57, .eget 54 53, resHS 55 54 0 13, .aget 56 arr 55, .add 56 56 6,
    .aset arr 55 56]

theorem zcost_histBody (arr : Fin NA) : zcost (histBody arr) ≤ 100 := by
  have e : zcost (histBody arr) = 1 + (1 + (zcost (resHS 55 54 0 13) + (cA arr + (1 + (cA arr +
      0))))) := rfl
  rw [e]
  have := zcost_res 55 54 0 13
  have := cA_le arr
  linarith

theorem histLoop_runs {E : Env} {w : ℕ} (hw : 0 < w) (arr : Fin NA) (n : Fin NV)
    (hn : n = 1 ∨ n = 2) (p S off : ℕ) (xs : List ℤ) (Z0 : ZS) (hp : 1 ≤ p)
    (h0 : Z0.v 0 = p) (h6 : Z0.v 6 = S) (h57 : Z0.v 57 = off) (hN : Z0.v n = xs.length)
    (he : ∀ i < xs.length, Z0.e (off + i) = xs.getD i 0)
    (hx : ∀ i < xs.length, |xs.getD i 0| < 2 ^ (w - 1))
    (ha0 : ∀ l, Z0.a arr l = 0)
    (hR : ((off + xs.length : ℕ) : ℤ) < 2 ^ (w - 1)) (hpR : (p : ℤ) < 2 ^ (w - 1))
    (hpW : Win w p) :
    ZRuns E w (forLoop 50 n 51 52 (histBody arr)) Z0 (xs.length * (100 + 7) + 12) (fun Z' =>
      (∀ l, Z'.a arr l = hist p xs l * S) ∧ (∀ t, t ≠ arr → Z'.a t = Z0.a t) ∧
      (∀ y : Fin NV, y ≠ 13 → y ≠ 50 → y ≠ 51 → y ≠ 52 → y ≠ 53 → y ≠ 54 → y ≠ 55 → y ≠ 56 →
        Z'.v y = Z0.v y) ∧ Z'.e = Z0.e) := by
  have hn50 : (50 : Fin NV) ≠ n := by rcases hn with rfl | rfl <;> decide
  have hn51 : n ≠ 51 := by rcases hn with rfl | rfl <;> decide
  have hn52 : n ≠ 52 := by rcases hn with rfl | rfl <;> decide
  have hLR : ((xs.length : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((xs.length : ℕ) : ℤ) ≤ ((off + xs.length : ℕ) : ℤ) := by exact_mod_cast (by omega)
    linarith
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  let Inv : ℕ → ZS → Prop := fun i Z =>
    (∀ l, Z.a arr l = hist p (xs.take i) l * S) ∧ (∀ t, t ≠ arr → Z.a t = Z0.a t) ∧
    (∀ y : Fin NV, y ≠ 13 → y ≠ 50 → y ≠ 51 → y ≠ 52 → y ≠ 53 → y ≠ 54 → y ≠ 55 → y ≠ 56 →
        Z.v y = Z0.v y) ∧ Z.e = Z0.e
  have H := zfor (E := E) (w := w) 50 n 51 52 hn50 (by decide) (by decide) hn51 hn52 (by decide)
    (histBody arr) xs.length 100 hLR Inv
    (by
      rintro q Z x u hx' ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, fun y y1 y2 y3 y4 y5 y6 y7 y8 => ?_, h4⟩
      have : y ≠ x := by rcases hx' with rfl | rfl | rfl <;> assumption
      simp only [ZS.setv_v, this, if_false]; exact h3 y y1 y2 y3 y4 y5 y6 y7 y8)
    (by
      rintro i hi Z ⟨h1, h2, h3, h4⟩ hi50 hone hnN
      have fv : ∀ y : Fin NV, y ≠ 13 → y ≠ 50 → y ≠ 51 → y ≠ 52 → y ≠ 53 → y ≠ 54 → y ≠ 55 →
          y ≠ 56 → Z.v y = Z0.v y := h3
      have z0 : Z.v 0 = p := by rw [fv 0 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h0]
      have z6 : Z.v 6 = S := by rw [fv 6 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h6]
      have z57 : Z.v 57 = off := by rw [fv 57 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), h57]
      have hxi := hx i hi
      have hei : Z.e (off + i) = xs.getD i 0 := by rw [h4]; exact he i hi
      have eidx : ((i : ℤ) + off).toNat = off + i := by omega
      set x := xs.getD i 0 with hxdef
      have r0 := Int.emod_nonneg x hp0.ne'
      have r1 := Int.emod_lt_of_pos x hp0
      have rr : x % p = ((residue p x : ℕ) : ℤ) := by
        unfold residue; rw [Int.toNat_of_nonneg r0]
      have hres : residue p x < p := by
        have : ((residue p x : ℕ) : ℤ) < p := by rw [← rr]; exact r1
        exact_mod_cast this
      have rv : (if x < 0 then ((p : ℤ) - -x % p) % p else x % p) = ((residue p x : ℕ) : ℤ) := by
        rw [resV_eq _ _ hp0, rr]
      have f1 := zsl_resV 55 54 0 13 (by decide) (by decide) (by decide) (by decide) (by decide)
      have hok : zok w (histBody arr) Z := by
        simp only [histBody, seqs, zok, zok_seq, zsl, ZS.setv_v, ZS.setv_a, ZS.setv_e, f1,
          Fin.reduceEq, if_true, if_false, true_and, and_true, hi50, z57, eidx, hei]
        refine ⟨⟨by positivity, by push_cast at hR; linarith⟩, ?_, ?_⟩
        · apply zok_res hw 55 54 0 13 (by decide) (by decide) (by decide) (by decide) (by decide)
          all_goals simp only [ZS.setv_v, Fin.reduceEq, if_true, if_false, z0, eidx, hei, hi50, z57]
          · linarith [(abs_lt.mp hxi).1]
          · exact (abs_lt.mp hxi).2
          · exact hp0
          · exact hpR
        · rw [z0, resV_eq _ _ hp0, rr, Int.toNat_natCast]
          have hW : Win w (residue p x) := hpW.mono hres.le
          refine ⟨⟨by positivity, by linarith [show ((residue p x : ℕ) : ℤ) < p by exact_mod_cast hres], hW⟩,
            ⟨by positivity, by linarith [show ((residue p x : ℕ) : ℤ) < p by exact_mod_cast hres], hW⟩⟩
      refine (zsl_runs _ Z hok ?_).mono (zcost_histBody arr) (fun _ h => h)
      have hfin : ∀ t l, (zsl (histBody arr) Z).a t l =
          if t = arr ∧ l = residue p x then Z.a arr (residue p x) + S else Z.a t l := by
        intro t l
        simp only [histBody, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.setv_e, ZS.seta_a, f1, Fin.reduceEq,
          if_true, if_false, hi50, z57, eidx, hei, z0, z6, rv, Int.toNat_natCast]
      have hfv : ∀ y : Fin NV, y ≠ 13 → y ≠ 53 → y ≠ 54 → y ≠ 55 → y ≠ 56 →
          (zsl (histBody arr) Z).v y = Z.v y := by
        intro y y1 y2 y3 y4 y5
        simp only [histBody, seqs, zsl, ZS.setv_v, ZS.seta_v, f1, y1, y2, y3, y4, y5, if_false]
      have hfe : (zsl (histBody arr) Z).e = Z.e := zsl_e_frame _ (by
        have e : (histBody arr).we = (histBody 0).we := rfl
        rw [e]; decide) Z
      refine ⟨⟨fun l => ?_, fun t ht => ?_, fun y y1 y2 y3 y4 y5 y6 y7 y8 => ?_, ?_⟩,
        hfv 50 (by decide) (by decide) (by decide) (by decide) (by decide),
        by rcases hn with rfl | rfl <;> exact hfv _ (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv 52 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [hfin, hist_take_succ p xs i l hi, ← hxdef]
        by_cases hl : l = residue p x
        · subst hl; simp only [and_self, if_true, h1]; push_cast; ring
        · simp only [hl, and_false, if_false, Ne.symm hl, h1]; ring
      · funext l; rw [hfin]; simp only [ht, false_and, if_false]; exact congrFun (h2 t ht) l
      · rw [hfv y y1 y5 y6 y7 y8]; exact h3 y y1 y2 y3 y4 y5 y6 y7 y8
      · rw [hfe, h4])
    Z0 ⟨fun l => by simp [ha0, hist], fun _ _ => rfl, fun _ _ _ _ _ _ _ _ _ => rfl, rfl⟩ hN
  refine H.mono le_rfl ?_
  rintro Z' ⟨⟨h1, h2, h3, h4⟩, -⟩
  refine ⟨fun l => by rw [h1 l, List.take_length], h2, h3, h4⟩

end RS3_RR
end


