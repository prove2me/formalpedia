-- Prove2me | Definitions.hex_be.hex_cb.Def_RecoveryStorage3SUM_W2B2
-- name    : RecoveryStorage3SUM_W2B2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T08:34:39.917539+00:00
-- url     : https://prove2.me/theorems/becbb8cb-9c78-464d-8fe7-6a88af550b32
-- title:
--   FFT program: twiddles, product, rounding and folding
-- statement:
--   Verified program fragments for the half-angle root, the twiddle table, the conjugated pointwise product, and the rounding and folding into the output cells.
--
--   This is part of the machine-level proof of Lemma 2.1 (the fixed-point FFT program); it contains program fragments together with their verified run specifications.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Definitions.hex_c6.hex_26.Def_RecoveryStorage3SUM_W2B1

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

def haPre1 : HS := seqs [.add 45 6 61, .mul 45 45 6, .setc 13 2, .udiv 45 45 13]
def haMid : HS := seqs [.mov 63 40, .sub 45 6 61, .mul 45 45 6, .setc 13 2, .udiv 45 45 13]
def haPost : HS := seqs [.mov 62 40, .mov 61 63]
def haBody : HS := .seq haPre1 (.seq isqrtHS (.seq haMid (.seq isqrtHS haPost)))

def haInit : HS := seqs [.setc 13 0, .sub 61 13 6, .setc 62 0, .setc 13 1, .sub 57 4 13]
def haHS : HS := .seq haInit (forLoop 58 57 59 60 haBody)

def isqCost (S : ℕ) : ℕ := zcost isqrtPre + (Nat.clog 2 (S + 1) * (zcost isqrtBody + 5) + 5)

def haBodyCost (S : ℕ) : ℕ :=
  zcost haPre1 + (isqCost S + (zcost haMid + (isqCost S + zcost haPost)))

theorem haBody_runs {E : Env} {w : ℕ} (hw : 0 < w) (S j : ℕ) (Z : ZS) (hS : 0 < S)
    (h6 : Z.v 6 = S) (h61 : Z.v 61 = (halfAngle S j).1) (h62 : Z.v 62 = (halfAngle S j).2)
    (hR : 4 * ((S : ℤ) + 1) ^ 2 < 2 ^ (w - 1)) :
    ZRuns E w haBody Z (haBodyCost S) (fun Z' =>
      Z'.v 61 = (halfAngle S (j + 1)).1 ∧ Z'.v 62 = (halfAngle S (j + 1)).2 ∧
      (∀ y : Fin NV, y ≠ 13 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 → y ≠ 61 →
        y ≠ 62 → y ≠ 63 → Z'.v y = Z.v y) ∧ Z'.a = Z.a ∧ Z'.e = Z.e) := by
  obtain ⟨hc1, hc2, -⟩ := RS3_W2B.halfAngle_bd S j
  set c := (halfAngle S j).1 with hc
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have hSR : (S : ℤ) * (2 * S) < 2 ^ (w - 1) := by nlinarith
  have h2R : (2 : ℤ) < 2 ^ (w - 1) := by nlinarith

  have P1 := zsl_runs (E := E) (w := w) haPre1 Z (by
      simp only [haPre1, seqs, zok, zok_seq, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false,
        true_and, and_true, h6, h61]
      exact ⟨by nlinarith, by nlinarith, by norm_num, h2R⟩)
    (P := fun Y => Y = zsl haPre1 Z) rfl
  unfold haBody
  refine ZRuns.seq P1 (fun Z1 hZ1 => ?_)
  subst hZ1
  have z1v : ∀ y : Fin NV, y ≠ 13 → y ≠ 45 → (zsl haPre1 Z).v y = Z.v y := by
    intro y y1 y2; simp [haPre1, seqs, zsl, y1, y2]
  have z145 : (zsl haPre1 Z).v 45 = S * (S + c) / 2 := by
    simp only [haPre1, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h6, h61]; ring_nf
  have z16 : (zsl haPre1 Z).v 6 = S := by rw [z1v 6 (by decide) (by decide), h6]
  have hA : (S : ℤ) * (S + c) / 2 = ((S * ((S : ℤ) + c).toNat / 2 : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hA0 : (0 : ℤ) ≤ S * (S + c) / 2 := by rw [hA]; positivity
  have hAlt : (S : ℤ) * (S + c) / 2 < ((S : ℤ) + 1) ^ 2 := by
    have : (S : ℤ) * (S + c) / 2 * 2 ≤ S * (S + c) := Int.ediv_mul_le _ (by norm_num)
    nlinarith

  have I1 := isqrt_runs (E := E) hw (zsl haPre1 Z) (by rw [z145]; exact hA0) (by rw [z16]; omega)
    (by rw [z145, z16]; exact hAlt) (by rw [z16]; exact hR)
  rw [z16, show ((S : ℤ)).toNat = S from Int.toNat_natCast S] at I1
  refine ZRuns.seq I1 (fun Z2 ⟨q1, q2, q3, q4⟩ => ?_)
  have z2v : ∀ y : Fin NV, y ≠ 13 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
      Z2.v y = Z.v y := by
    intro y y1 y2 y3 y4 y5 y6 y7; rw [q2 y y2 y3 y4 y5 y6, z1v y y1 y7]
  rw [z145, hA, Int.toNat_natCast] at q1

  have z26 : Z2.v 6 = S := by rw [z2v 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h6]
  have z261 : Z2.v 61 = c := by rw [z2v 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h61]
  have P2 := zsl_runs (E := E) (w := w) haMid Z2 (by
      simp only [haMid, seqs, zok, zok_seq, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false,
        true_and, and_true, z26, z261]
      exact ⟨by nlinarith, by nlinarith, by norm_num, h2R⟩)
    (P := fun Y => Y = zsl haMid Z2) rfl
  refine ZRuns.seq P2 (fun Z3 hZ3 => ?_)
  subst hZ3
  have z3v : ∀ y : Fin NV, y ≠ 13 → y ≠ 45 → y ≠ 63 → (zsl haMid Z2).v y = Z2.v y := by
    intro y y1 y2 y3; simp [haMid, seqs, zsl, y1, y2, y3]
  have z345 : (zsl haMid Z2).v 45 = S * (S - c) / 2 := by
    simp only [haMid, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, z26, z261]; ring_nf
  have z363 : (zsl haMid Z2).v 63 = Nat.sqrt (S * ((S : ℤ) + c).toNat / 2) := by
    simp only [haMid, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, q1]
  have z36 : (zsl haMid Z2).v 6 = S := by rw [z3v 6 (by decide) (by decide) (by decide), z26]
  have hB : (S : ℤ) * (S - c) / 2 = ((S * ((S : ℤ) - c).toNat / 2 : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg (by omega)]
  have hB0 : (0 : ℤ) ≤ S * (S - c) / 2 := by rw [hB]; positivity
  have hBlt : (S : ℤ) * (S - c) / 2 < ((S : ℤ) + 1) ^ 2 := by
    have : (S : ℤ) * (S - c) / 2 * 2 ≤ S * (S - c) := Int.ediv_mul_le _ (by norm_num)
    nlinarith
  have I2 := isqrt_runs (E := E) hw (zsl haMid Z2) (by rw [z345]; exact hB0) (by rw [z36]; omega)
    (by rw [z345, z36]; exact hBlt) (by rw [z36]; exact hR)
  rw [z36, show ((S : ℤ)).toNat = S from Int.toNat_natCast S] at I2
  refine ZRuns.seq I2 (fun Z4 ⟨r1, r2, r3, r4⟩ => ?_)
  rw [z345, hB, Int.toNat_natCast] at r1
  have z463 : Z4.v 63 = Nat.sqrt (S * ((S : ℤ) + c).toNat / 2) := by
    rw [r2 63 (by decide) (by decide) (by decide) (by decide) (by decide), z363]
  refine zsl_runs haPost Z4 (by simp [haPost, seqs, zok]) ?_
  refine ⟨?_, ?_, fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 => ?_, ?_, ?_⟩
  · simp only [haPost, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, z463, halfAngle, ← hc]
  · simp only [haPost, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, r1, halfAngle, ← hc]
  · simp only [haPost, seqs, zsl, ZS.setv_v, y8, y9, if_false]
    rw [r2 y y2 y3 y4 y5 y6, z3v y y1 y7 y10, z2v y y1 y2 y3 y4 y5 y6 y7]
  · simp only [haPost, seqs, zsl, ZS.setv_a]
    rw [r3, show (zsl haMid Z2).a = Z2.a by simp [haMid, seqs, zsl], q3,
      show (zsl haPre1 Z).a = Z.a by simp [haPre1, seqs, zsl]]
  · simp only [haPost, seqs, zsl, ZS.setv_e]
    rw [r4, show (zsl haMid Z2).e = Z2.e by simp [haMid, seqs, zsl], q4,
      show (zsl haPre1 Z).e = Z.e by simp [haPre1, seqs, zsl]]

theorem haHS_runs {E : Env} {w : ℕ} (hw : 0 < w) (S k : ℕ) (Z : ZS) (hS : 0 < S) (hk : 1 ≤ k)
    (h4 : Z.v 4 = k) (h6 : Z.v 6 = S) (hkR : (k : ℤ) < 2 ^ (w - 1))
    (hR : 4 * ((S : ℤ) + 1) ^ 2 < 2 ^ (w - 1)) :
    ZRuns E w haHS Z (zcost haInit + ((k - 1) * (haBodyCost S + 7) + 12)) (fun Z' =>
      Z'.v 61 = (halfAngle S (k - 1)).1 ∧ Z'.v 62 = (halfAngle S (k - 1)).2 ∧
      (∀ y : Fin NV, y ≠ 13 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 → y ≠ 57 →
        y ≠ 58 → y ≠ 59 → y ≠ 60 → y ≠ 61 → y ≠ 62 → y ≠ 63 → Z'.v y = Z.v y) ∧
      Z'.a = Z.a ∧ Z'.e = Z.e) := by
  unfold haHS
  refine ZRuns.seq (zsl_runs haInit Z (by simp [haInit, seqs, zok]) (P := fun Y => Y = zsl haInit Z)
    rfl) (fun Z1 hZ1 => ?_)
  subst hZ1
  have z1v : ∀ y : Fin NV, y ≠ 13 → y ≠ 57 → y ≠ 61 → y ≠ 62 → (zsl haInit Z).v y = Z.v y := by
    intro y y1 y2 y3 y4; simp [haInit, seqs, zsl, y1, y2, y3, y4]
  have z157 : (zsl haInit Z).v 57 = ((k - 1 : ℕ) : ℤ) := by
    simp only [haInit, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h4]; push_cast [hk]; ring
  have z161 : (zsl haInit Z).v 61 = (halfAngle S 0).1 := by
    simp only [haInit, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h6, halfAngle]; ring
  have z162 : (zsl haInit Z).v 62 = (halfAngle S 0).2 := by
    simp only [haInit, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, halfAngle]
  have z1a : (zsl haInit Z).a = Z.a := by simp [haInit, seqs, zsl]
  have z1e : (zsl haInit Z).e = Z.e := by simp [haInit, seqs, zsl]
  set Z1 := zsl haInit Z
  let Inv : ℕ → ZS → Prop := fun j Y => Y.v 61 = (halfAngle S j).1 ∧ Y.v 62 = (halfAngle S j).2 ∧
    (∀ y : Fin NV, y ≠ 13 → y ≠ 40 → y ≠ 41 → y ≠ 42 → y ≠ 43 → y ≠ 44 → y ≠ 45 →
        y ≠ 58 → y ≠ 59 → y ≠ 60 → y ≠ 61 → y ≠ 62 → y ≠ 63 → Y.v y = Z1.v y) ∧
      Y.a = Z1.a ∧ Y.e = Z1.e
  have hN : ((k - 1 : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((k - 1 : ℕ) : ℤ) ≤ k := by exact_mod_cast Nat.sub_le k 1
    linarith
  have H := zfor (E := E) (w := w) 58 57 59 60 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) haBody (k - 1) (haBodyCost S) hN Inv
    (by
      rintro j Y x u hx ⟨g1, g2, g3, g4, g5⟩
      have hx61 : (61 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
      have hx62 : (62 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
      refine ⟨by simp only [ZS.setv_v, hx61, if_false]; exact g1,
        by simp only [ZS.setv_v, hx62, if_false]; exact g2, fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 => ?_, g4, g5⟩
      have : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      simp only [ZS.setv_v, this, if_false]; exact g3 y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13)
    (by
      rintro j hj Y ⟨g1, g2, g3, g4, g5⟩ hi hone hn
      have y6 : Y.v 6 = S := by
        rw [g3 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          z1v 6 (by decide) (by decide) (by decide) (by decide), h6]
      refine (haBody_runs (E := E) hw S j Y hS y6 g1 g2 hR).mono le_rfl ?_
      rintro Y' ⟨p1, p2, p3, p4, p5⟩
      refine ⟨⟨p1, p2, fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 => ?_, by rw [p4, g4],
        by rw [p5, g5]⟩, p3 58 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        p3 57 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide),
        p3 60 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      rw [p3 y y1 y2 y3 y4 y5 y6 y7 y11 y12 y13]; exact g3 y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13)
    Z1 ⟨z161, z162, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl, rfl, rfl⟩ z157
  refine H.mono le_rfl ?_
  rintro Y ⟨⟨g1, g2, g3, g4, g5⟩, -⟩
  refine ⟨g1, g2, fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 => ?_, by rw [g4, z1a],
    by rw [g5, z1e]⟩
  rw [g3 y y1 y2 y3 y4 y5 y6 y7 y9 y10 y11 y12 y13 y14, z1v y y1 y8 y12 y13]

def twInit : HS := seqs [.setc 13 2, .udiv 10 5 13, .mov 46 6, .setc 47 0]
def twBody : HS := seqs [.aset 8 58 46, .aset 9 58 47, .mul 48 46 61, .mul 13 47 62, .sub 48 48 13,
  fdivHS 49 48 6 13, .mul 48 46 62, .mul 13 47 61, .add 48 48 13, fdivHS 50 48 6 13, .mov 46 49,
  .mov 47 50]
def twHS : HS := .seq twInit (forLoop 58 10 59 60 twBody)

theorem zcost_twBody : zcost twBody ≤ 250 := by
  have e : zcost twBody = cA 8 + (cA 9 + (1 + (1 + (1 + (zcost (fdivHS 49 48 6 13) + (1 + (1 + (1 +
      (zcost (fdivHS 50 48 6 13) + (2 + (2 + 0))))))))))) := rfl
  rw [e]
  have := zcost_fdiv 49 48 6 13
  have := zcost_fdiv 50 48 6 13
  have := cA_le 8; have := cA_le 9
  linarith

theorem tw_bd (S : ℕ) (hS : 0 < S) (ω : Fx) (hω : RS3_W2B.nm ω ≤ S) (m : ℕ) :
    |(tw S ω m).1| ≤ S + 2 * m ∧ |(tw S ω m).2| ≤ S + 2 * m := by
  have h := RS3_W2B.nm_tw S hS ω hω m
  have h1 := RS3_W2B.abs1_le (tw S ω m)
  have h2 := RS3_W2B.abs2_le (tw S ω m)
  constructor
  · have : |((tw S ω m).1 : ℝ)| ≤ ((S + 2 * m : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  · have : |((tw S ω m).2 : ℝ)| ≤ ((S + 2 * m : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem twHS_runs {E : Env} {w : ℕ} (hw : 0 < w) (S L : ℕ) (ω : Fx) (Z : ZS) (hS : 0 < S)
    (hL : 2 ≤ L) (hLS : L ≤ S) (hω : RS3_W2B.nm ω ≤ S)
    (h5 : Z.v 5 = L) (h6 : Z.v 6 = S) (h61 : Z.v 61 = ω.1) (h62 : Z.v 62 = ω.2)
    (hR : 4 * ((S : ℤ) + 1) ^ 2 < 2 ^ (w - 1)) (hW : Win w L) :
    ZRuns E w twHS Z (zcost twInit + (L / 2 * (250 + 7) + 12)) (fun Z' =>
      (∀ j < L / 2, Z'.a 8 j = (tw S ω j).1 ∧ Z'.a 9 j = (tw S ω j).2) ∧
      (∀ t, t ≠ 8 → t ≠ 9 → Z'.a t = Z.a t) ∧
      (∀ y : Fin NV, y ≠ 10 → y ≠ 13 → y ≠ 46 → y ≠ 47 → y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 58 →
        y ≠ 59 → y ≠ 60 → Z'.v y = Z.v y) ∧ Z'.v 10 = (L / 2 : ℕ) ∧ Z'.e = Z.e) := by
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have hSR : (S : ℤ) < 2 ^ (w - 1) := by nlinarith
  have hLR : (L : ℤ) < 2 ^ (w - 1) := by
    have : (L : ℤ) ≤ S := by exact_mod_cast hLS
    linarith
  have hω1 : |ω.1| ≤ S := by
    have := RS3_W2B.abs1_le ω
    have : |(ω.1 : ℝ)| ≤ ((S : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  have hω2 : |ω.2| ≤ S := by
    have := RS3_W2B.abs2_le ω
    have : |(ω.2 : ℝ)| ≤ ((S : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  unfold twHS
  refine ZRuns.seq (zsl_runs twInit Z (by
      simp only [twInit, seqs, zok, zok_seq, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false,
        true_and, and_true, h5]
      exact ⟨by positivity, hLR, by norm_num, by nlinarith⟩) (P := fun Y => Y = zsl twInit Z)
    rfl) (fun Z1 hZ1 => ?_)
  subst hZ1
  have z1v : ∀ y : Fin NV, y ≠ 10 → y ≠ 13 → y ≠ 46 → y ≠ 47 → (zsl twInit Z).v y = Z.v y := by
    intro y y1 y2 y3 y4; simp [twInit, seqs, zsl, y1, y2, y3, y4]
  have z110 : (zsl twInit Z).v 10 = ((L / 2 : ℕ) : ℤ) := by
    simp only [twInit, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h5]; push_cast; rfl
  have z146 : (zsl twInit Z).v 46 = (tw S ω 0).1 := by
    simp only [twInit, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, h6, tw]
  have z147 : (zsl twInit Z).v 47 = (tw S ω 0).2 := by
    simp only [twInit, seqs, zsl, ZS.setv_v, Fin.reduceEq, if_true, if_false, tw]
  have z1a : (zsl twInit Z).a = Z.a := by simp [twInit, seqs, zsl]
  have z1e : (zsl twInit Z).e = Z.e := by simp [twInit, seqs, zsl]
  set Z1 := zsl twInit Z
  let Inv : ℕ → ZS → Prop := fun j Y => Y.v 46 = (tw S ω j).1 ∧ Y.v 47 = (tw S ω j).2 ∧
    (∀ l < j, Y.a 8 l = (tw S ω l).1 ∧ Y.a 9 l = (tw S ω l).2) ∧
    (∀ t, t ≠ 8 → t ≠ 9 → Y.a t = Z1.a t) ∧
    (∀ y : Fin NV, y ≠ 13 → y ≠ 46 → y ≠ 47 → y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 58 →
        y ≠ 59 → y ≠ 60 → Y.v y = Z1.v y) ∧ Y.e = Z1.e
  have hN : ((L / 2 : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((L / 2 : ℕ) : ℤ) ≤ L := by exact_mod_cast Nat.div_le_self L 2
    linarith
  have f1 := zsl_fdivV 49 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := zsl_fdivV 50 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 := zok_fdiv_eq w 49 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := zok_fdiv_eq w 50 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H := zfor (E := E) (w := w) 58 10 59 60 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) twBody (L / 2) 250 hN Inv
    (by
      rintro j Y x u hx ⟨g1, g2, g3, g4, g5, g6⟩
      have hx46 : (46 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
      have hx47 : (47 : Fin NV) ≠ x := by rcases hx with rfl | rfl | rfl <;> decide
      refine ⟨by simp only [ZS.setv_v, hx46, if_false]; exact g1,
        by simp only [ZS.setv_v, hx47, if_false]; exact g2, g3, g4,
        fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 => ?_, g6⟩
      have : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      simp only [ZS.setv_v, this, if_false]; exact g5 y y1 y2 y3 y4 y5 y6 y7 y8 y9)
    (by
      rintro j hj Y ⟨q1, q2, q3, q4, q5, q6⟩ hi hone hn
      have fv : ∀ y : Fin NV, y ≠ 13 → y ≠ 46 → y ≠ 47 → y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 58 →
        y ≠ 59 → y ≠ 60 → Y.v y = Z1.v y := q5
      have y6 : Y.v 6 = S := by
        rw [fv 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), z1v 6 (by decide) (by decide) (by decide) (by decide), h6]
      have y61 : Y.v 61 = ω.1 := by
        rw [fv 61 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), z1v 61 (by decide) (by decide) (by decide) (by decide), h61]
      have y62 : Y.v 62 = ω.2 := by
        rw [fv 62 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide), z1v 62 (by decide) (by decide) (by decide) (by decide), h62]
      obtain ⟨b1, b2⟩ := tw_bd S hS ω hω j
      have hjL : (2 * j : ℤ) ≤ L := by
        have : 2 * j ≤ L := by omega
        exact_mod_cast this
      have hB : (S : ℤ) + 2 * j ≤ 2 * S := by
        have : (L : ℤ) ≤ S := by exact_mod_cast hLS
        push_cast at hjL; linarith
      set a := (tw S ω j).1
      set b := (tw S ω j).2
      have ha := abs_le.mp b1
      have hb := abs_le.mp b2
      have hc := abs_le.mp hω1
      have hd := abs_le.mp hω2
      have hSS : (S : ℤ) * S * 4 < 2 ^ (w - 1) := by nlinarith
      have pb : ∀ x y : ℤ, |x| ≤ S + 2 * j → |y| ≤ S → |x * y| ≤ 2 * S * S := by
        intro x y hx hy
        rw [abs_mul]
        exact mul_le_mul (by linarith) hy (abs_nonneg _) (by positivity)
      have e1 := abs_le.mp (pb a ω.1 b1 hω1)
      have e2 := abs_le.mp (pb b ω.2 b2 hω2)
      have e3 := abs_le.mp (pb a ω.2 b1 hω2)
      have e4 := abs_le.mp (pb b ω.1 b2 hω1)
      have m1 : |a * ω.1 - b * ω.2| < 2 ^ (w - 1) := by
        rw [abs_lt]; constructor <;> linarith
      have m2 : |a * ω.2 + b * ω.1| < 2 ^ (w - 1) := by
        rw [abs_lt]; constructor <;> linarith
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hjR : (j : ℤ) < 2 ^ (w - 1) := by push_cast at hjL; linarith
      have hjW : Win w j := hW.mono (by omega)
      have hok : zok w twBody Y := by
        simp only [twBody, seqs, zok, zok_seq, zsl, ZS.setv_v, ZS.seta_v, f1, g1, g2, Fin.reduceEq,
          if_true, if_false, true_and, and_true, hi, q1, q2, y61, y62, y6, Int.toNat_natCast]
        refine ⟨⟨hj0, hjR, hjW⟩, ⟨hj0, hjR, hjW⟩, FDok_of hw ?_ ?_ hS' hSR, FDok_of hw ?_ ?_ hS' hSR⟩
        · linarith [(abs_lt.mp m1).1]
        · exact (abs_lt.mp m1).2
        · linarith [(abs_lt.mp m2).1]
        · exact (abs_lt.mp m2).2
      refine (zsl_runs _ Y hok ?_).mono zcost_twBody (fun _ h => h)
      have hfa : ∀ t l, (zsl twBody Y).a t l = if t = 9 ∧ l = j then b else
          if t = 8 ∧ l = j then a else Y.a t l := by
        intro t l
        simp only [twBody, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_v, ZS.seta_a, f1, f2,
          Fin.reduceEq, if_true, if_false, hi, q1, q2, Int.toNat_natCast]
      have hfv : ∀ y : Fin NV, y ≠ 13 → y ≠ 46 → y ≠ 47 → y ≠ 48 → y ≠ 49 → y ≠ 50 →
          (zsl twBody Y).v y = Y.v y := by
        intro y y1 y2 y3 y4 y5 y6
        simp only [twBody, seqs, zsl, ZS.setv_v, ZS.seta_v, f1, f2, y1, y2, y3, y4, y5, y6, if_false]
      refine ⟨⟨?_, ?_, fun l hl => ?_, fun t t8 t9 => ?_, fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 => ?_, ?_⟩,
        hfv 58 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv 60 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · simp only [twBody, seqs, zsl, ZS.setv_v, ZS.seta_v, f1, f2, Fin.reduceEq, if_true, if_false,
          q1, q2, y61, y62, y6, tw, fmul, fdivV_eq _ _ hS']
        rfl
      · simp only [twBody, seqs, zsl, ZS.setv_v, ZS.seta_v, f1, f2, Fin.reduceEq, if_true, if_false,
          q1, q2, y61, y62, y6, tw, fmul, fdivV_eq _ _ hS']
        rfl
      · rw [hfa, hfa]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · have : l ≠ j := by omega
          simp only [this, and_false, if_false, Fin.reduceEq, false_and]; exact q3 l hl
        · simp; exact ⟨rfl, rfl⟩
      · funext l; rw [hfa]; simp only [t8, t9, false_and, if_false]; exact congrFun (q4 t t8 t9) l
      · rw [hfv y y1 y2 y3 y4 y5 y6]; exact q5 y y1 y2 y3 y4 y5 y6 y7 y8 y9
      · rw [zsl_e_frame _ (by decide) Y, q6])
    Z1 ⟨z146, z147, fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ => rfl,
      fun _ _ _ _ _ _ _ _ _ _ => rfl, rfl⟩ z110
  refine H.mono le_rfl ?_
  rintro Y ⟨⟨q1, q2, q3, q4, q5, q6⟩, hn⟩
  refine ⟨q3, fun t t8 t9 => by rw [q4 t t8 t9, z1a],
    fun y y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 => ?_, hn, by rw [q6, z1e]⟩
  rw [q5 y y2 y3 y4 y5 y6 y7 y8 y9 y10, z1v y y1 y2 y3 y4]

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

def prodBody : HS := seqs [.aget 21 0 18, .aget 22 1 18, .aget 23 2 18, .aget 24 3 18,
  .mul 48 21 23, .mul 13 22 24, .sub 48 48 13, fdivHS 49 48 6 13,
  .mul 48 21 24, .mul 13 22 23, .add 48 48 13, fdivHS 50 48 6 13,
  .aset 4 18 49, .setc 13 0, .sub 50 13 50, .aset 5 18 50]

theorem zcost_prodBody : zcost prodBody ≤ 400 := by
  have e : zcost prodBody = cA 0 + (cA 1 + (cA 2 + (cA 3 + (1 + (1 + (1 + (zcost (fdivHS 49 48 6 13) +
      (1 + (1 + (1 + (zcost (fdivHS 50 48 6 13) + (cA 4 + (cC 0 + (1 + (cA 5 + 0))))))))))))))) := rfl
  rw [e, cC_0]
  have := zcost_fdiv 49 48 6 13
  have := zcost_fdiv 50 48 6 13
  have := cA_le 0; have := cA_le 1; have := cA_le 2; have := cA_le 3; have := cA_le 4
  have := cA_le 5
  linarith

theorem prodLoop_runs {E : Env} {w : ℕ} (hw : 0 < w) (S L : ℕ) (fa fb : ℕ → Fx) (Z0 : ZS)
    (hS : 0 < S) (h5 : Z0.v 5 = L) (h6 : Z0.v 6 = S) (hSR : (S : ℤ) < 2 ^ (w - 1))
    (hLR : (L : ℤ) < 2 ^ (w - 1)) (hW : Win w L)
    (h0 : ∀ q < L, Z0.a 0 q = (fa q).1) (h1 : ∀ q < L, Z0.a 1 q = (fa q).2)
    (h2 : ∀ q < L, Z0.a 2 q = (fb q).1) (h3 : ∀ q < L, Z0.a 3 q = (fb q).2)
    (hnum : ∀ q < L, |(fa q).1 * (fb q).1 - (fa q).2 * (fb q).2| < 2 ^ (w - 1) ∧
      |(fa q).1 * (fb q).2 + (fa q).2 * (fb q).1| < 2 ^ (w - 1)) :
    ZRuns E w (forLoop 18 5 19 20 prodBody) Z0 (L * (400 + 7) + 12) (fun Z' =>
      (∀ q < L, Z'.a 4 q = (fmul S (fa q) (fb q)).1 ∧ Z'.a 5 q = -(fmul S (fa q) (fb q)).2) ∧
      (∀ t, t ≠ 4 → t ≠ 5 → Z'.a t = Z0.a t) ∧
      (∀ y : Fin NV, ((y : ℕ) < 13 ∨ 25 ≤ (y : ℕ)) → y ≠ 48 → y ≠ 49 → y ≠ 50 → Z'.v y = Z0.v y) ∧
      Z'.e = Z0.e) := by
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  let Inv : ℕ → ZS → Prop := fun j Y =>
    (∀ q < j, Y.a 4 q = (fmul S (fa q) (fb q)).1 ∧ Y.a 5 q = -(fmul S (fa q) (fb q)).2) ∧
    (∀ t, t ≠ 4 → t ≠ 5 → Y.a t = Z0.a t) ∧
    (∀ y : Fin NV, ((y : ℕ) < 13 ∨ 25 ≤ (y : ℕ)) → y ≠ 48 → y ≠ 49 → y ≠ 50 → Y.v y = Z0.v y) ∧
    Y.e = Z0.e
  have f1 := zsl_fdivV 49 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := zsl_fdivV 50 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 := zok_fdiv_eq w 49 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := zok_fdiv_eq w 50 48 6 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H := zfor (E := E) (w := w) 18 5 19 20 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) prodBody L 400 hLR Inv
    (by
      rintro j Y x u hx ⟨q1, q2, q3, q4⟩
      refine ⟨q1, q2, fun y hy y1 y2 y3 => ?_, q4⟩
      have : y ≠ x := by rintro rfl; rcases hx with rfl | rfl | rfl <;> (revert hy; decide)
      simp only [ZS.setv_v, this, if_false]; exact q3 y hy y1 y2 y3)
    (by
      rintro j hj Y ⟨q1, q2, q3, q4⟩ hi hone hn
      have y6 : Y.v 6 = S := by rw [q3 6 (by decide) (by decide) (by decide) (by decide), h6]
      have e0 : Y.a 0 j = (fa j).1 := by rw [q2 0 (by decide) (by decide)]; exact h0 j hj
      have e1 : Y.a 1 j = (fa j).2 := by rw [q2 1 (by decide) (by decide)]; exact h1 j hj
      have e2 : Y.a 2 j = (fb j).1 := by rw [q2 2 (by decide) (by decide)]; exact h2 j hj
      have e3 : Y.a 3 j = (fb j).2 := by rw [q2 3 (by decide) (by decide)]; exact h3 j hj
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hjR : (j : ℤ) < 2 ^ (w - 1) := by
        have : (j : ℤ) < L := by exact_mod_cast hj
        linarith
      have hjW : Win w j := hW.mono hj.le
      obtain ⟨m1, m2⟩ := hnum j hj
      have hok : zok w prodBody Y := by
        simp only [prodBody, seqs, zok, zok_seq, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_v, f1, f2, g1, g2,
          Fin.reduceEq, if_true, if_false, true_and, and_true, hi, y6, Int.toNat_natCast, e0, e1, e2, e3]
        refine ⟨⟨hj0, hjR, hjW⟩, ⟨hj0, hjR, hjW⟩, ⟨hj0, hjR, hjW⟩, ⟨hj0, hjR, hjW⟩,
          FDok_of hw ?_ ?_ hS' hSR, FDok_of hw ?_ ?_ hS' hSR, ⟨hj0, hjR, hjW⟩, ⟨hj0, hjR, hjW⟩⟩
        · linarith [(abs_lt.mp m1).1]
        · exact (abs_lt.mp m1).2
        · linarith [(abs_lt.mp m2).1]
        · exact (abs_lt.mp m2).2
      refine (zsl_runs _ Y hok ?_).mono zcost_prodBody (fun _ h => h)
      have hfa : ∀ t l, (zsl prodBody Y).a t l = if t = 5 ∧ l = j then -(fmul S (fa j) (fb j)).2 else
          if t = 4 ∧ l = j then (fmul S (fa j) (fb j)).1 else Y.a t l := by
        intro t l
        simp only [prodBody, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.seta_v, ZS.seta_a, f1, f2,
          Fin.reduceEq, if_true, if_false, hi, y6, Int.toNat_natCast, e0, e1, e2, e3, fmul,
          fdivV_eq _ _ hS']
        ring_nf
      have hfv' : ∀ y : Fin NV, y ≠ 13 → y ≠ 21 → y ≠ 22 → y ≠ 23 → y ≠ 24 → y ≠ 48 → y ≠ 49 →
          y ≠ 50 → (zsl prodBody Y).v y = Y.v y := by
        intro y n13 n21 n22 n23 n24 y1 y2 y3
        simp only [prodBody, seqs, zsl, ZS.setv_v, ZS.seta_v, f1, f2, y1, y2, y3, n13, n21, n22,
          n23, n24, if_false]
      have hfv : ∀ y : Fin NV, ((y : ℕ) < 13 ∨ 25 ≤ (y : ℕ)) → y ≠ 48 → y ≠ 49 → y ≠ 50 →
          (zsl prodBody Y).v y = Y.v y := by
        intro y hy y1 y2 y3
        exact hfv' y (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
          (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
          (by rintro rfl; revert hy; decide) y1 y2 y3
      refine ⟨⟨fun l hl => ?_, fun t t4 t5 => ?_, fun y hy y1 y2 y3 => ?_, ?_⟩,
        hfv' 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv' 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv' 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [hfa, hfa]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · have : l ≠ j := by omega
          simp only [this, and_false, if_false, Fin.reduceEq, false_and]; exact q1 l hl
        · simp
      · funext l; rw [hfa]; simp only [t4, t5, false_and, if_false]; exact congrFun (q2 t t4 t5) l
      · rw [hfv y hy y1 y2 y3]; exact q3 y hy y1 y2 y3
      · rw [zsl_e_frame _ (by decide) Y, q4])
    Z0 ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, rfl⟩ h5
  refine H.mono le_rfl ?_
  rintro Y ⟨⟨q1, q2, q3, q4⟩, -⟩
  exact ⟨q1, q2, q3, q4⟩

def foldBody : HS := seqs [.aget 48 4 58, .add 48 48 8, fdivHS 49 48 7 13, .add 50 58 0,
  .aget 48 4 50, .add 48 48 8, fdivHS 51 48 7 13, .add 49 49 51, .ite 49 (.setc 49 0) .skip,
  .eset 58 49]

theorem zcost_foldBody : zcost foldBody ≤ 250 := by
  have e : zcost foldBody = cA 4 + (1 + (zcost (fdivHS 49 48 7 13) + (1 + (cA 4 + (1 +
      (zcost (fdivHS 51 48 7 13) + (1 + (max (cC 0) 0 + 5 + (1 + 0))))))))) := rfl
  rw [e, cC_0]
  have := zcost_fdiv 49 48 7 13
  have := zcost_fdiv 51 48 7 13
  have := cA_le 4
  norm_num
  linarith

theorem foldLoop_runs {E : Env} {w : ℕ} (hw : 0 < w) (p L LS half : ℕ) (D : ℕ → ℤ) (Z0 : ZS)
    (hLS : 0 < LS) (h0 : Z0.v 0 = p) (h7 : Z0.v 7 = LS) (h8 : Z0.v 8 = half) (hpL : 2 * p ≤ L)
    (hLR : (L : ℤ) < 2 ^ (w - 1)) (hW : Win w L) (hLSR : (LS : ℤ) < 2 ^ (w - 1))
    (h4 : ∀ q < L, Z0.a 4 q = D q)
    (hnum : ∀ q < L, |D q + half| < 2 ^ (w - 1))
    (hsum : ∀ r < p, |(D r + half) / LS + (D (r + p) + half) / LS| < 2 ^ (w - 1)) :
    ZRuns E w (forLoop 58 0 59 60 foldBody) Z0 (p * (250 + 7) + 12) (fun Z' =>
      ∀ r < p, Z'.e r = max ((D r + half) / LS + (D (r + p) + half) / LS) 0) := by
  have hLS' : (0 : ℤ) < LS := by exact_mod_cast hLS
  have hpR : (p : ℤ) < 2 ^ (w - 1) := by
    have : (p : ℤ) ≤ L := by exact_mod_cast (by omega : p ≤ L)
    linarith
  let Inv : ℕ → ZS → Prop := fun j Y =>
    (∀ r < j, Y.e r = max ((D r + half) / LS + (D (r + p) + half) / LS) 0) ∧ Y.a = Z0.a ∧
    (∀ y : Fin NV, y ≠ 13 → y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 51 → y ≠ 58 → y ≠ 59 → y ≠ 60 →
      Y.v y = Z0.v y)
  have f1 := zsl_fdivV 49 48 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := zsl_fdivV 51 48 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 := zok_fdiv_eq w 49 48 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := zok_fdiv_eq w 51 48 7 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have H := zfor (E := E) (w := w) 58 0 59 60 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) foldBody p 250 hpR Inv
    (by
      rintro j Y x u hx ⟨q1, q2, q3⟩
      refine ⟨q1, q2, fun y y1 y2 y3 y4 y5 y6 y7 y8 => ?_⟩
      have : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      simp only [ZS.setv_v, this, if_false]; exact q3 y y1 y2 y3 y4 y5 y6 y7 y8)
    (by
      rintro j hj Y ⟨q1, q2, q3⟩ hi hone hn
      have y0 : Y.v 0 = p := by
        rw [q3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h0]
      have y7 : Y.v 7 = LS := by
        rw [q3 7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h7]
      have y8 : Y.v 8 = half := by
        rw [q3 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide), h8]
      have hjL : j < L := by omega
      have hjpL : j + p < L := by omega
      have e1 : Y.a 4 j = D j := by rw [q2]; exact h4 j hjL
      have e2 : Y.a 4 (j + p) = D (j + p) := by rw [q2]; exact h4 _ hjpL
      have eidx : ((j : ℤ) + p).toNat = j + p := by omega
      have hj0 : (0 : ℤ) ≤ j := by positivity
      have hjR : (j : ℤ) < 2 ^ (w - 1) := by
        have : (j : ℤ) < L := by exact_mod_cast hjL
        linarith
      have hjpR : ((j : ℤ) + p) < 2 ^ (w - 1) := by
        have : ((j + p : ℕ) : ℤ) < L := by exact_mod_cast hjpL
        push_cast at this; linarith
      have m1 := abs_lt.mp (hnum j hjL)
      have m2 := abs_lt.mp (hnum _ hjpL)
      have hs := hsum j hj
      have hok : zok w foldBody Y := by
        simp only [foldBody, seqs, zok, zok_seq, zsl, ZS.setv_v, ZS.setv_a, f1, f2, g1, g2,
          Fin.reduceEq, if_true, if_false, true_and, and_true, hi, y0, y7, y8, Int.toNat_natCast,
          e1, eidx, e2, fdivV_eq _ _ hLS']
        refine ⟨⟨hj0, hjR, hW.mono hjL.le⟩, FDok_of hw (by linarith) m1.2 hLS' hLSR,
          ⟨by positivity, hjpR, hW.mono hjpL.le⟩, FDok_of hw (by linarith) m2.2 hLS' hLSR, ?_, ?_⟩
        · refine ⟨toInt_iv' hw (by linarith [(abs_lt.mp hs).1]) (abs_lt.mp hs).2, ?_⟩
          split_ifs <;> trivial
        · split_ifs <;> simp only [ZS.setv_v, Fin.reduceEq, if_false, if_true, hi] <;>
            exact ⟨hj0, hjR⟩
      refine (zsl_runs _ Y hok ?_).mono zcost_foldBody (fun _ h => h)
      set v := (D j + half) / LS + (D (j + p) + half) / LS with hv
      have hfe : ∀ r, (zsl foldBody Y).e r = if r = j then max v 0 else Y.e r := by
        intro r
        have hm : (if v < 0 then (0 : ℤ) else v) = max v 0 := by
          split_ifs with h
          · exact (max_eq_right h.le).symm
          · exact (max_eq_left (not_lt.mp h)).symm
        by_cases hneg : v < 0
        · simp only [foldBody, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.setv_e, ZS.sete_e, f1, f2,
            Fin.reduceEq, if_true, if_false, hi, y0, y7, y8, Int.toNat_natCast, e1, eidx, e2,
            fdivV_eq _ _ hLS', ← hv, hneg]
          rw [max_eq_right hneg.le]
        · simp only [foldBody, seqs, zsl, ZS.setv_v, ZS.setv_a, ZS.setv_e, ZS.sete_e, f1, f2,
            Fin.reduceEq, if_true, if_false, hi, y0, y7, y8, Int.toNat_natCast, e1, eidx, e2,
            fdivV_eq _ _ hLS', ← hv, hneg]
          rw [max_eq_left (not_lt.mp hneg)]
      have hfv : ∀ y : Fin NV, y ≠ 13 → y ≠ 48 → y ≠ 49 → y ≠ 50 → y ≠ 51 →
          (zsl foldBody Y).v y = Y.v y := by
        intro y y1 y2 y3 y4 y5
        exact zsl_v_frame foldBody y (by revert y1 y2 y3 y4 y5; revert y; decide) Y
      have hfa : (zsl foldBody Y).a = Y.a := by
        funext t; exact zsl_a_frame foldBody t (by revert t; decide) Y
      refine ⟨⟨fun r hr => ?_, by rw [hfa, q2], fun y y1 y2 y3 y4 y5 y6 y7 y8 => ?_⟩,
        hfv 58 (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv 0 (by decide) (by decide) (by decide) (by decide) (by decide),
        hfv 60 (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      · rw [hfe]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
        · rw [if_neg (by omega)]; exact q1 r hr
        · rw [if_pos rfl]
      · rw [hfv y y1 y2 y3 y4 y5]; exact q3 y y1 y2 y3 y4 y5 y6 y7 y8)
    Z0 ⟨fun l hl => absurd hl (Nat.not_lt_zero _), rfl, fun _ _ _ _ _ _ _ _ _ => rfl⟩ h0
  refine H.mono le_rfl ?_
  rintro Y ⟨⟨q1, -, -⟩, -⟩
  exact q1

end RS3_RR
end


