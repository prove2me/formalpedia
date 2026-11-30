-- Prove2me | Definitions.hex_57.hex_8e.Def_RecoveryStorage3SUM_W2A2
-- name    : RecoveryStorage3SUM_W2A2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T07:43:24.51747+00:00
-- url     : https://prove2.me/theorems/578eee0c-1900-429e-85ff-750b5a6ef945
-- title:
--   Verified Stockham FFT program
-- statement:
--   A verified program for one Stockham radix-2 stage, and for the whole in-place fixed-point FFT on two arrays holding real and imaginary parts.
--
--   This is part of the machine-level proof of Lemma 2.1 (the fixed-point FFT program); it contains program fragments together with their verified run specifications.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Definitions.hex_80.hex_ae.Def_RecoveryStorage3SUM_W2A1
import Definitions.hex_cc.hex_d8.Def_RecoveryStorage3SUM_W2Bnd

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

def stageBody (Xr Xi : Fin NA) : HS :=
  seqs [.udiv 25 18 23, .umod 26 18 23, .umod 27 26 22, .mul 28 27 24,
    .mul 29 25 22, .add 29 29 27, .add 30 25 24, .mul 30 30 22, .add 30 30 27,
    .aget 31 8 28, .aget 32 9 28, .aget 33 Xr 30, .aget 34 Xi 30,
    .mul 35 31 33, .mul 43 32 34, .sub 35 35 43, fdivHS 36 35 6 44,
    .mul 35 31 34, .mul 43 32 33, .add 35 35 43, fdivHS 37 35 6 44,
    .aget 38 Xr 29, .aget 39 Xi 29, .sub 40 26 22,
    .ite 40 (seqs [.add 41 38 36, .add 42 39 37]) (seqs [.sub 41 38 36, .sub 42 39 37]),
    .aset 6 18 41, .aset 7 18 42]

theorem natCast_toNat' (n : ℕ) (z : ℤ) (h : z = n) : z.toNat = n := by rw [h]; simp

set_option maxHeartbeats 1000000 in
theorem stageBody_runs {E : Env} {w : ℕ} (hw : 0 < w) (Xr Xi : Fin NA) (hXr6 : Xr ≠ 6)
    (hXr7 : Xr ≠ 7) (hXi6 : Xi ≠ 6) (hXi7 : Xi ≠ 7)
    (S k s q m h : ℕ) (W X : ℕ → Fx) (Z : ZS)
    (hs : s < k) (hq : q < 2 ^ k) (hS : 0 < S) (hm : m = 2 ^ s) (hh : h = 2 ^ (k - s - 1))
    (hR : (2 : ℤ) ^ k < 2 ^ (w - 1)) (hWin : Win w (2 ^ k))
    (h18 : Z.v 18 = q) (h22 : Z.v 22 = m) (h23 : Z.v 23 = 2 * m) (h24 : Z.v 24 = h)
    (h6 : Z.v 6 = S) (hSR : (S : ℤ) < 2 ^ (w - 1))
    (hXr : ∀ l < 2 ^ k, Z.a Xr l = (X l).1) (hXi : ∀ l < 2 ^ k, Z.a Xi l = (X l).2)
    (hWr : ∀ j < 2 ^ k / 2, Z.a 8 j = (W j).1) (hWi : ∀ j < 2 ^ k / 2, Z.a 9 j = (W j).2)
    (hnum : ∀ j < 2 ^ k / 2, ∀ l < 2 ^ k,
      |(W j).1 * (X l).1 - (W j).2 * (X l).2| < 2 ^ (w - 1) ∧
      |(W j).1 * (X l).2 + (W j).2 * (X l).1| < 2 ^ (w - 1)) :
    ZRuns E w (stageBody Xr Xi) Z (zcost (stageBody Xr Xi)) (fun Z' =>
      Z'.a 6 q = (stage S k W s X q).1 ∧ Z'.a 7 q = (stage S k W s X q).2 ∧
      (∀ l, l ≠ q → Z'.a 6 l = Z.a 6 l ∧ Z'.a 7 l = Z.a 7 l) ∧
      (∀ t, t ≠ 6 → t ≠ 7 → Z'.a t = Z.a t) ∧
      (∀ y : Fin NV, (y : ℕ) < 25 ∨ 45 ≤ (y : ℕ) → Z'.v y = Z.v y) ∧ Z'.e = Z.e) := by
  have f1 := zsl_fdivV 36 35 6 44 (by decide) (by decide) (by decide) (by decide) (by decide)
  have f2 := zsl_fdivV 37 35 6 44 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g1 := zok_fdiv_eq w 36 35 6 44 (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := zok_fdiv_eq w 37 35 6 44 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  obtain ⟨i1, i2, i3, ir, ij, ihm⟩ := RS3_W2B.stage_idx k s q hs hq
  simp only [← hm, ← hh] at i1 i2 i3 ir ij ihm
  have hm0 : 0 < m := by rw [hm]; positivity
  have hmm : q % (2 * m) % m = q % m := Nat.mod_mod_of_dvd q (Dvd.intro_left 2 rfl)
  rw [hmm] at i1 i2 i3

  have e1 : ((q : ℤ) / (2 * m) * m + q % m).toNat = q / (2 * m) * m + q % m :=
    natCast_toNat' _ _ (by push_cast; ring)
  have e2 : (((q : ℤ) / (2 * m) + h) * m + q % m).toNat = (q / (2 * m) + h) * m + q % m :=
    natCast_toNat' _ _ (by push_cast; ring)
  have e3 : ((q : ℤ) % m * h).toNat = q % m * h := natCast_toNat' _ _ (by push_cast; ring)
  have hL : (2 : ℤ) ^ k = ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
  have hjm : q % (2 * m) < m ↔ (q : ℤ) % (2 * m) < m := by
    constructor <;> intro hh' <;> [exact_mod_cast hh'; exact_mod_cast hh']
  have hh0 : 0 < h := by rw [hh]; positivity
  have h2m : 2 * m ≤ 2 ^ k := by rw [← ihm]; nlinarith
  have r1 : ∀ N : ℕ, N < 2 ^ k → (N : ℤ) < 2 ^ (w - 1) := fun N hN =>
    lt_trans (by rw [hL]; exact_mod_cast hN) hR
  have wn : ∀ N : ℕ, N < 2 ^ k → Win w N := fun N hN => Win.mono hWin hN.le
  have hm2R : 2 * (m : ℤ) < 2 ^ (w - 1) := by
    have : ((2 * m : ℕ) : ℤ) ≤ 2 ^ k := by rw [hL]; exact_mod_cast h2m
    push_cast at this; linarith
  have hmR : (m : ℤ) < 2 ^ (w - 1) := by linarith
  have hok : zok w (stageBody Xr Xi) Z := by
    have A1 : Z.v 18 / Z.v 23 = ((q / (2 * m) : ℕ) : ℤ) := by rw [h18, h23]; push_cast; ring_nf
    have A2 : Z.v 18 % Z.v 23 = ((q % (2 * m) : ℕ) : ℤ) := by rw [h18, h23]; push_cast; ring_nf
    have A3 : Z.v 18 % Z.v 23 % Z.v 22 = ((q % m : ℕ) : ℤ) := by
      rw [A2, h22, ← hmm]; push_cast; ring_nf
    have A4 : ((q % (2 * m) : ℕ) : ℤ) % (m : ℤ) = ((q % m : ℕ) : ℤ) := by
      rw [← hmm]; push_cast; ring_nf
    have B1 : (((q / (2 * m) : ℕ) : ℤ) + h) * m + ((q % m : ℕ) : ℤ) =
        (((q / (2 * m) + h) * m + q % m : ℕ) : ℤ) := by push_cast; ring
    have B2 : ((q / (2 * m) : ℕ) : ℤ) * m + ((q % m : ℕ) : ℤ) = ((q / (2 * m) * m + q % m : ℕ) : ℤ) := by
      push_cast; ring
    have B3 : ((q % m : ℕ) : ℤ) * h = ((q % m * h : ℕ) : ℤ) := by push_cast; ring
    by_cases hc : q % (2 * m) < m
    · have hc' : ((q % (2 * m) : ℕ) : ℤ) - m < 0 := by omega
      simp only [stageBody, seqs, zok, zsl, zok_seq, ZS.setv_v, ZS.setv_a,
        ZS.seta_v, f1, f2, g1, g2, A1, A2, A4, B1, B2, B3, Int.toNat_natCast,
        Fin.reduceEq, ite_true, ite_false, true_and, and_true, hc', h22, h24]
      simp only [hXr _ i2, hXi _ i2, hWr _ i3, hWi _ i3, h18, h23, h6, Int.toNat_natCast]
      constructorm* _ ∧ _
      all_goals first
        | positivity
        | exact r1 _ (by omega)
        | exact wn _ (by omega)
        | exact r1 _ (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h2m)
        | linarith
        | (apply FDok_of hw
           · linarith [abs_lt.mp (hnum _ i3 _ i2).1, abs_lt.mp (hnum _ i3 _ i2).2]
           · linarith [abs_lt.mp (hnum _ i3 _ i2).1, abs_lt.mp (hnum _ i3 _ i2).2]
           · exact hS'
           · exact hSR)
        | (apply toInt_iv' hw <;>
            (have h1 := r1 _ (lt_of_lt_of_le (Nat.mod_lt q (show 0 < 2 * m by omega)) h2m)
             have h2 : (0 : ℤ) ≤ ((q % (2 * m) : ℕ) : ℤ) := by positivity
             have h3 : (0 : ℤ) ≤ (m : ℤ) := by positivity
             linarith))
    · have hc' : ¬ (((q % (2 * m) : ℕ) : ℤ) - m < 0) := by omega
      simp only [stageBody, seqs, zok, zsl, zok_seq, ZS.setv_v, ZS.setv_a,
        ZS.seta_v, f1, f2, g1, g2, A1, A2, A4, B1, B2, B3, Int.toNat_natCast,
        Fin.reduceEq, ite_true, ite_false, true_and, and_true, hc', h22, h24]
      simp only [hXr _ i2, hXi _ i2, hWr _ i3, hWi _ i3, h18, h23, h6, Int.toNat_natCast]
      constructorm* _ ∧ _
      all_goals first
        | positivity
        | exact r1 _ (by omega)
        | exact wn _ (by omega)
        | exact r1 _ (lt_of_lt_of_le (Nat.mod_lt _ (by omega)) h2m)
        | linarith
        | (apply FDok_of hw
           · linarith [abs_lt.mp (hnum _ i3 _ i2).1, abs_lt.mp (hnum _ i3 _ i2).2]
           · linarith [abs_lt.mp (hnum _ i3 _ i2).1, abs_lt.mp (hnum _ i3 _ i2).2]
           · exact hS'
           · exact hSR)
        | (apply toInt_iv' hw <;>
            (have h1 := r1 _ (lt_of_lt_of_le (Nat.mod_lt q (show 0 < 2 * m by omega)) h2m)
             have h2 : (0 : ℤ) ≤ ((q % (2 * m) : ℕ) : ℤ) := by positivity
             have h3 : (0 : ℤ) ≤ (m : ℤ) := by positivity
             linarith))
  refine zsl_runs _ Z hok ?_
  have A1 : Z.v 18 / Z.v 23 = ((q / (2 * m) : ℕ) : ℤ) := by rw [h18, h23]; push_cast; ring_nf
  have A2 : Z.v 18 % Z.v 23 = ((q % (2 * m) : ℕ) : ℤ) := by rw [h18, h23]; push_cast; ring_nf
  have A4 : ((q % (2 * m) : ℕ) : ℤ) % (m : ℤ) = ((q % m : ℕ) : ℤ) := by
    rw [← hmm]; push_cast; ring_nf
  have B1 : (((q / (2 * m) : ℕ) : ℤ) + h) * m + ((q % m : ℕ) : ℤ) =
      (((q / (2 * m) + h) * m + q % m : ℕ) : ℤ) := by push_cast; ring
  have B2 : ((q / (2 * m) : ℕ) : ℤ) * m + ((q % m : ℕ) : ℤ) = ((q / (2 * m) * m + q % m : ℕ) : ℤ) := by
    push_cast; ring
  have B3 : ((q % m : ℕ) : ℤ) * h = ((q % m * h : ℕ) : ℤ) := by push_cast; ring
  have hst : stage S k W s X q = if q % (2 * m) < m then
      X (q / (2 * m) * m + q % m) + fmul S (W (q % m * h)) (X ((q / (2 * m) + h) * m + q % m))
      else X (q / (2 * m) * m + q % m) - fmul S (W (q % m * h)) (X ((q / (2 * m) + h) * m + q % m)) := by
    simp only [stage]; rw [← hm, ← hh, hmm]
  have hfv : ∀ y : Fin NV, (y : ℕ) < 25 ∨ 45 ≤ (y : ℕ) → (stageBody Xr Xi).wv y = false := by
    have e : ∀ y, (stageBody Xr Xi).wv y = (stageBody 0 0).wv y := fun _ => rfl
    simp only [e]; decide
  have hfa : ∀ t : Fin NA, t ≠ 6 → t ≠ 7 → (stageBody Xr Xi).wa t = false := by
    intro t h6' h7'
    simp [stageBody, seqs, fdivHS, HS.wa, Ne.symm h6', Ne.symm h7']
  have hfe : (stageBody Xr Xi).we = false := by
    have e : (stageBody Xr Xi).we = (stageBody 0 0).we := rfl
    rw [e]; decide
  have hfin : ∀ l, (zsl (stageBody Xr Xi) Z).a 6 l = (if l = q then (stage S k W s X q).1 else Z.a 6 l) ∧
      (zsl (stageBody Xr Xi) Z).a 7 l = (if l = q then (stage S k W s X q).2 else Z.a 7 l) := by
    intro l
    rw [hst]
    by_cases hc : q % (2 * m) < m
    · have hc' : ((q % (2 * m) : ℕ) : ℤ) - m < 0 := by omega
      simp only [stageBody, seqs, zsl, zsl_seq, ZS.setv_v, ZS.setv_a,
        ZS.seta_v, ZS.seta_a, f1, f2, A1, A2, A4, B1, B2, B3, Int.toNat_natCast,
        Fin.reduceEq, ite_true, ite_false, true_and, and_true, false_and, hc', hc, h22, h24]
      simp only [hXr _ i2, hXi _ i2, hXr _ i1, hXi _ i1, hWr _ i3, hWi _ i3, h18, h23, h6,
        Int.toNat_natCast, fdivV_eq _ _ hS', fmul, Prod.fst_add, Prod.snd_add]
      exact ⟨trivial, trivial⟩
    · have hc' : ¬ (((q % (2 * m) : ℕ) : ℤ) - m < 0) := by omega
      simp only [stageBody, seqs, zsl, zsl_seq, ZS.setv_v, ZS.setv_a,
        ZS.seta_v, ZS.seta_a, f1, f2, A1, A2, A4, B1, B2, B3, Int.toNat_natCast,
        Fin.reduceEq, ite_true, ite_false, true_and, and_true, false_and, hc', hc, h22, h24]
      simp only [hXr _ i2, hXi _ i2, hXr _ i1, hXi _ i1, hWr _ i3, hWi _ i3, h18, h23, h6,
        Int.toNat_natCast, fdivV_eq _ _ hS', fmul, Prod.fst_sub, Prod.snd_sub]
      exact ⟨trivial, trivial⟩
  refine ⟨?_, ?_, ?_, fun t h6' h7' => funext fun l => zsl_a_frame _ t (hfa t h6' h7') Z ▸ rfl,
    fun y hy => zsl_v_frame _ y (hfv y hy) Z, zsl_e_frame _ hfe Z⟩
  · rw [(hfin q).1, if_pos rfl]
  · rw [(hfin q).2, if_pos rfl]
  · intro l hl; rw [(hfin l).1, (hfin l).2, if_neg hl, if_neg hl]; exact ⟨rfl, rfl⟩

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

theorem zcost_stageBody (Xr Xi : Fin NA) : zcost (stageBody Xr Xi) ≤ 500 := by
  have e : zcost (stageBody Xr Xi) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (cA 8 + (cA 9 +
      (cA Xr + (cA Xi + (1 + (1 + (1 + (zcost (fdivHS 36 35 6 44) + (1 + (1 + (1 +
      (zcost (fdivHS 37 35 6 44) + (cA Xr + (cA Xi + (1 + (max (1 + (1 + 0)) (1 + (1 + 0)) + 5 +
      (cA 6 + (cA 7 + 0)))))))))))))))))))))))))) := rfl
  rw [e]
  have := zcost_fdiv 36 35 6 44
  have := zcost_fdiv 37 35 6 44
  have := cA_le 8; have := cA_le 9; have := cA_le Xr; have := cA_le Xi; have := cA_le 6
  have := cA_le 7
  rw [max_self]
  linarith

def copyBody (Xr Xi : Fin NA) : HS :=
  seqs [.aget 21 6 18, .aset Xr 18 21, .aget 21 7 18, .aset Xi 18 21]

theorem zcost_copyBody (Xr Xi : Fin NA) : zcost (copyBody Xr Xi) ≤ 130 := by
  simp only [copyBody, seqs, zcost]
  have := cA_le Xr; have := cA_le Xi; have := cA_le 6; have := cA_le 7
  linarith

theorem stageLoop_runs {E : Env} {w : ℕ} (hw : 0 < w) (Xr Xi : Fin NA) (hXr6 : Xr ≠ 6)
    (hXr7 : Xr ≠ 7) (hXi6 : Xi ≠ 6) (hXi7 : Xi ≠ 7)
    (S k s m h : ℕ) (W X : ℕ → Fx) (Z0 : ZS)
    (hs : s < k) (hS : 0 < S) (hm : m = 2 ^ s) (hh : h = 2 ^ (k - s - 1))
    (hR : (2 : ℤ) ^ k < 2 ^ (w - 1)) (hWin : Win w (2 ^ k))
    (h5 : Z0.v 5 = (2 ^ k : ℕ)) (h22 : Z0.v 22 = m) (h23 : Z0.v 23 = 2 * m) (h24 : Z0.v 24 = h)
    (h6 : Z0.v 6 = S) (hSR : (S : ℤ) < 2 ^ (w - 1))
    (hXr : ∀ l < 2 ^ k, Z0.a Xr l = (X l).1) (hXi : ∀ l < 2 ^ k, Z0.a Xi l = (X l).2)
    (hWr : ∀ j < 2 ^ k / 2, Z0.a 8 j = (W j).1) (hWi : ∀ j < 2 ^ k / 2, Z0.a 9 j = (W j).2)
    (hnum : ∀ j < 2 ^ k / 2, ∀ l < 2 ^ k,
      |(W j).1 * (X l).1 - (W j).2 * (X l).2| < 2 ^ (w - 1) ∧
      |(W j).1 * (X l).2 + (W j).2 * (X l).1| < 2 ^ (w - 1)) :
    ZRuns E w (forLoop 18 5 19 20 (stageBody Xr Xi)) Z0
      (2 ^ k * (zcost (stageBody Xr Xi) + 7) + 12) (fun Z' =>
      (∀ l < 2 ^ k, Z'.a 6 l = (stage S k W s X l).1 ∧ Z'.a 7 l = (stage S k W s X l).2) ∧
      (∀ t, t ≠ 6 → t ≠ 7 → Z'.a t = Z0.a t) ∧
      (∀ y : Fin NV, y ≠ 18 → y ≠ 19 → y ≠ 20 → ((y : ℕ) < 25 ∨ 45 ≤ (y : ℕ)) →
        Z'.v y = Z0.v y) ∧ Z'.e = Z0.e) := by
  have hN : ((2 ^ k : ℕ) : ℤ) < 2 ^ (w - 1) := by push_cast; exact hR
  let Inv : ℕ → ZS → Prop := fun q Z =>
    (∀ l < q, Z.a 6 l = (stage S k W s X l).1 ∧ Z.a 7 l = (stage S k W s X l).2) ∧
    (∀ t, t ≠ 6 → t ≠ 7 → Z.a t = Z0.a t) ∧
    (∀ y : Fin NV, y ≠ 18 → y ≠ 19 → y ≠ 20 → ((y : ℕ) < 25 ∨ 45 ≤ (y : ℕ)) → Z.v y = Z0.v y) ∧
    Z.e = Z0.e
  have H := zfor (E := E) (w := w) 18 5 19 20 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (stageBody Xr Xi) (2 ^ k) (zcost (stageBody Xr Xi)) hN Inv
    (by
      rintro q Z x u hx ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, fun y y1 y2 y3 hy => ?_, h4⟩
      have : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      simp only [ZS.setv_v, this, if_false]; exact h3 y y1 y2 y3 hy)
    (by
      rintro q hq Z ⟨h1, h2, h3, h4⟩ hi hone hn
      have fv : ∀ y : Fin NV, y ≠ 18 → y ≠ 19 → y ≠ 20 → ((y : ℕ) < 25 ∨ 45 ≤ (y : ℕ)) →
          Z.v y = Z0.v y := h3
      have := stageBody_runs (E := E) hw Xr Xi hXr6 hXr7 hXi6 hXi7 S k s q m h W X Z hs hq hS hm hh
        hR hWin hi (by rw [fv 22 (by decide) (by decide) (by decide) (by decide), h22])
        (by rw [fv 23 (by decide) (by decide) (by decide) (by decide), h23])
        (by rw [fv 24 (by decide) (by decide) (by decide) (by decide), h24])
        (by rw [fv 6 (by decide) (by decide) (by decide) (by decide), h6]) hSR
        (fun l hl => by rw [h2 Xr hXr6 hXr7]; exact hXr l hl)
        (fun l hl => by rw [h2 Xi hXi6 hXi7]; exact hXi l hl)
        (fun l hl => by rw [h2 8 (by decide) (by decide)]; exact hWr l hl)
        (fun l hl => by rw [h2 9 (by decide) (by decide)]; exact hWi l hl) hnum
      refine this.mono le_rfl ?_
      rintro Z' ⟨p1, p2, p3, p4, p5, p6⟩
      refine ⟨⟨fun l hl => ?_, fun t t6 t7 => by rw [p4 t t6 t7, h2 t t6 t7],
        fun y y1 y2 y3 hy => by rw [p5 y hy, fv y y1 y2 y3 hy], by rw [p6, h4]⟩,
        p5 18 (by decide), p5 5 (by decide), p5 20 (by decide)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · rw [(p3 l (by omega)).1, (p3 l (by omega)).2]; exact h1 l hl
      · exact ⟨p1, p2⟩)
    Z0 ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, rfl⟩ h5
  refine H.mono le_rfl ?_
  rintro Z' ⟨⟨h1, h2, h3, h4⟩, -⟩
  exact ⟨h1, h2, h3, h4⟩

theorem copyLoop_runs {E : Env} {w : ℕ} (Xr Xi : Fin NA) (hXr6 : Xr ≠ 6)
    (hXr7 : Xr ≠ 7) (hXi6 : Xi ≠ 6) (hXi7 : Xi ≠ 7) (hXX : Xr ≠ Xi) (N : ℕ) (Z0 : ZS)
    (hN : (N : ℤ) < 2 ^ (w - 1)) (hWin : Win w N) (h5 : Z0.v 5 = N) :
    ZRuns E w (forLoop 18 5 19 20 (copyBody Xr Xi)) Z0
      (N * (zcost (copyBody Xr Xi) + 7) + 12) (fun Z' =>
      (∀ l < N, Z'.a Xr l = Z0.a 6 l ∧ Z'.a Xi l = Z0.a 7 l) ∧
      (∀ t, t ≠ Xr → t ≠ Xi → Z'.a t = Z0.a t) ∧
      (∀ y : Fin NV, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → Z'.v y = Z0.v y) ∧ Z'.e = Z0.e) := by
  let Inv : ℕ → ZS → Prop := fun q Z =>
    (∀ l < q, Z.a Xr l = Z0.a 6 l ∧ Z.a Xi l = Z0.a 7 l) ∧
    (∀ t, t ≠ Xr → t ≠ Xi → Z.a t = Z0.a t) ∧
    (∀ y : Fin NV, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → Z.v y = Z0.v y) ∧ Z.e = Z0.e
  have H := zfor (E := E) (w := w) 18 5 19 20 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (copyBody Xr Xi) N (zcost (copyBody Xr Xi)) hN Inv
    (by
      rintro q Z x u hx ⟨h1, h2, h3, h4⟩
      refine ⟨h1, h2, fun y y1 y2 y3 y4 => ?_, h4⟩
      have : y ≠ x := by rcases hx with rfl | rfl | rfl <;> assumption
      simp only [ZS.setv_v, this, if_false]; exact h3 y y1 y2 y3 y4)
    (by
      rintro q hq Z ⟨h1, h2, h3, h4⟩ hi hone hn
      have hq0 : (0 : ℤ) ≤ q := by positivity
      have hqR : (q : ℤ) < 2 ^ (w - 1) := by linarith [show (q : ℤ) < N by exact_mod_cast hq]
      have hok : zok w (copyBody Xr Xi) Z := by
        simp only [copyBody, seqs, zok, zsl, ZS.setv_v, ZS.seta_v, Fin.reduceEq, if_false, hi,
          Int.toNat_natCast, true_and, and_true]
        exact ⟨⟨hq0, hqR, hWin.mono hq.le⟩, ⟨hq0, hqR, hWin.mono hq.le⟩, ⟨hq0, hqR, hWin.mono hq.le⟩,
          ⟨hq0, hqR, hWin.mono hq.le⟩⟩
      refine zsl_runs _ Z hok ?_
      have e6 : Z.a 6 = Z0.a 6 := h2 6 (Ne.symm hXr6) (Ne.symm hXi6)
      have e7 : Z.a 7 = Z0.a 7 := h2 7 (Ne.symm hXr7) (Ne.symm hXi7)
      have hfv : ∀ y : Fin NV, y ≠ 21 → (zsl (copyBody Xr Xi) Z).v y = Z.v y := by
        intro y hy
        simp only [copyBody, seqs, zsl, ZS.setv_v, ZS.seta_v, hy, if_false]
      refine ⟨⟨fun l hl => ?_, fun t t1 t2 => ?_, fun y y1 y2 y3 y4 => by
        rw [hfv y y4]; exact h3 y y1 y2 y3 y4, ?_⟩, hfv 18 (by decide), hfv 5 (by decide),
        hfv 20 (by decide)⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
        · have hlq : l ≠ q := by omega
          simp [copyBody, seqs, zsl, hi, hXX, Ne.symm hXX, hlq, e6, e7]
          exact h1 l hl
        · simp [copyBody, seqs, zsl, hi, hXX, Ne.symm hXX, e6, e7, hXr7, hXi6, Ne.symm hXr7]
      · funext l
        simp [copyBody, seqs, zsl, t1, t2]
        exact congrFun (h2 t t1 t2) l
      · simp only [copyBody, seqs, zsl, ZS.setv_e, ZS.seta_e]; exact h4)
    Z0 ⟨fun l hl => absurd hl (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ _ _ _ => rfl, rfl⟩ h5
  refine H.mono le_rfl ?_
  rintro Z' ⟨⟨h1, h2, h3, h4⟩, -⟩
  exact ⟨h1, h2, h3, h4⟩

def fftOuter (Xr Xi : Fin NA) : HS :=
  .seq (.seq (.add 23 22 22) (.udiv 24 5 23))
    (.seq (forLoop 18 5 19 20 (stageBody Xr Xi)) (.seq (forLoop 18 5 19 20 (copyBody Xr Xi))
      (.mov 22 23)))

def fftHS (Xr Xi : Fin NA) : HS := .seq (.setc 22 1) (forLoop 14 4 16 17 (fftOuter Xr Xi))

def fftCost (k L : ℕ) : ℕ := cC 1 + (k * ((2 + (L * (500 + 7) + 12 + (L * (130 + 7) + 12 + 2))) + 7) + 12)

theorem pow_div_two_pow (k s : ℕ) (hs : s < k) :
    ((2 ^ k : ℕ) : ℤ) / (2 * (2 ^ s : ℕ)) = ((2 ^ (k - s - 1) : ℕ) : ℤ) := by
  have e : (2 ^ k : ℕ) = 2 ^ (k - s - 1) * (2 * 2 ^ s) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  rw [e]; push_cast
  exact Int.mul_ediv_cancel _ (by positivity)

theorem fftHS_runs {E : Env} {w : ℕ} (hw : 0 < w) (Xr Xi : Fin NA) (hXr6 : Xr ≠ 6)
    (hXr7 : Xr ≠ 7) (hXi6 : Xi ≠ 6) (hXi7 : Xi ≠ 7) (hXX : Xr ≠ Xi)
    (hXr8 : Xr ≠ 8) (hXr9 : Xr ≠ 9) (hXi8 : Xi ≠ 8) (hXi9 : Xi ≠ 9)
    (S k : ℕ) (W X : ℕ → Fx) (Z0 : ZS) (hS : 0 < S)
    (hR : (2 : ℤ) ^ k < 2 ^ (w - 1)) (hWin : Win w (2 ^ k))
    (h4 : Z0.v 4 = k) (h5 : Z0.v 5 = (2 ^ k : ℕ)) (h6 : Z0.v 6 = S) (hSR : (S : ℤ) < 2 ^ (w - 1))
    (hXr : ∀ l < 2 ^ k, Z0.a Xr l = (X l).1) (hXi : ∀ l < 2 ^ k, Z0.a Xi l = (X l).2)
    (hWr : ∀ j < 2 ^ k / 2, Z0.a 8 j = (W j).1) (hWi : ∀ j < 2 ^ k / 2, Z0.a 9 j = (W j).2)
    (hnum : ∀ s < k, ∀ j < 2 ^ k / 2, ∀ l < 2 ^ k,
      |(W j).1 * (fftAux S k W X s l).1 - (W j).2 * (fftAux S k W X s l).2| < 2 ^ (w - 1) ∧
      |(W j).1 * (fftAux S k W X s l).2 + (W j).2 * (fftAux S k W X s l).1| < 2 ^ (w - 1)) :
    ZRuns E w (fftHS Xr Xi) Z0 (fftCost k (2 ^ k)) (fun Z' =>
      (∀ l < 2 ^ k, Z'.a Xr l = (fft S k W X l).1 ∧ Z'.a Xi l = (fft S k W X l).2) ∧
      (∀ t, t ≠ Xr → t ≠ Xi → t ≠ 6 → t ≠ 7 → Z'.a t = Z0.a t) ∧
      (∀ y : Fin NV, ((y : ℕ) < 14 ∨ 45 ≤ (y : ℕ)) → Z'.v y = Z0.v y) ∧ Z'.e = Z0.e) := by
  have hkR : (k : ℤ) < 2 ^ (w - 1) := by
    have : (k : ℤ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    linarith
  have hLR : ((2 ^ k : ℕ) : ℤ) < 2 ^ (w - 1) := by push_cast; exact hR
  let Inv : ℕ → ZS → Prop := fun s Z =>
    Z.v 22 = ((2 ^ s : ℕ) : ℤ) ∧
    (∀ l < 2 ^ k, Z.a Xr l = (fftAux S k W X s l).1 ∧ Z.a Xi l = (fftAux S k W X s l).2) ∧
    (∀ t, t ≠ Xr → t ≠ Xi → t ≠ 6 → t ≠ 7 → Z.a t = Z0.a t) ∧
    (∀ y : Fin NV, ((y : ℕ) < 14 ∨ 45 ≤ (y : ℕ)) → Z.v y = Z0.v y) ∧ Z.e = Z0.e
  have hpre := zsl_runs (E := E) (w := w) (.setc 22 1) Z0 trivial
    (P := fun Z => Z = Z0.setv 22 1) rfl
  refine ZRuns.seq' hpre (fun Z1 hZ1 => ?_) (le_refl _)
  subst hZ1
  have H := zfor (E := E) (w := w) 14 4 16 17 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (fftOuter Xr Xi) k
    (2 + (2 ^ k * (500 + 7) + 12 + (2 ^ k * (130 + 7) + 12 + 2))) hkR Inv
    (by
      rintro q Z x u hx ⟨h1, h2, h3, h4, h5⟩
      have hx' : x ≠ 22 := by rcases hx with rfl | rfl | rfl <;> decide
      refine ⟨by simp only [ZS.setv_v, Ne.symm hx', if_false]; exact h1, h2, h3,
        fun y hy => ?_, h5⟩
      have : y ≠ x := by
        rintro rfl; rcases hx with rfl | rfl | rfl <;> (revert hy; decide)
      simp only [ZS.setv_v, this, if_false]; exact h4 y hy)
    (by
      rintro s hs Z ⟨h1, h2, h3, h4, h5'⟩ hi hone hn

      have hm0 : (0 : ℤ) < ((2 ^ s : ℕ) : ℤ) := by positivity
      have h2m : 2 * 2 ^ s ≤ 2 ^ k := by
        rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hs
      have h2mR : 2 * ((2 ^ s : ℕ) : ℤ) < 2 ^ (w - 1) := by
        have : ((2 * 2 ^ s : ℕ) : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h2m
        push_cast at this ⊢; linarith
      have hZ5 : Z.v 5 = ((2 ^ k : ℕ) : ℤ) := by rw [h4 5 (by decide)]; exact h5
      have hZ6 : Z.v 6 = S := by rw [h4 6 (by decide)]; exact h6
      have hp := zsl_runs (E := E) (w := w) (.seq (.add 23 22 22) (.udiv 24 5 23)) Z
        (by
          simp only [zok, zok_seq, zsl, ZS.setv_v, Fin.reduceEq, if_false, if_true, hZ5, h1,
            true_and]
          refine ⟨by positivity, hLR, by linarith, by linarith⟩)
        (P := fun Z' => Z' = zsl (.seq (.add 23 22 22) (.udiv 24 5 23)) Z) rfl
      refine ZRuns.seq' hp (fun Z1 hZ1 => ?_) (le_refl _)
      subst hZ1
      set Z1 := zsl (.seq (.add 23 22 22) (.udiv 24 5 23)) Z with hZ1d
      have hZ1v : ∀ y : Fin NV, y ≠ 23 → y ≠ 24 → Z1.v y = Z.v y := by
        intro y y1 y2; simp [hZ1d, zsl, y1, y2]
      have hZ1a : Z1.a = Z.a := by simp [hZ1d, zsl]
      have hZ1e : Z1.e = Z.e := by simp [hZ1d, zsl]
      have hZ123 : Z1.v 23 = 2 * ((2 ^ s : ℕ) : ℤ) := by simp [hZ1d, zsl, h1]; ring
      have hZ124 : Z1.v 24 = ((2 ^ (k - s - 1) : ℕ) : ℤ) := by
        simp only [hZ1d, zsl, zsl_seq, ZS.setv_v, Fin.reduceEq, if_true, if_false, hZ5, h1]
        rw [show ((2 ^ s : ℕ) : ℤ) + ((2 ^ s : ℕ) : ℤ) = 2 * ((2 ^ s : ℕ) : ℤ) by ring]
        exact pow_div_two_pow k s hs

      have HS1 := stageLoop_runs (E := E) hw Xr Xi hXr6 hXr7 hXi6 hXi7 S k s (2 ^ s)
        (2 ^ (k - s - 1)) W (fftAux S k W X s) Z1 hs hS rfl rfl hR hWin
        (by rw [hZ1v 5 (by decide) (by decide)]; exact hZ5)
        (by rw [hZ1v 22 (by decide) (by decide)]; exact h1) hZ123 hZ124
        (by rw [hZ1v 6 (by decide) (by decide)]; exact hZ6) hSR
        (fun l hl => by rw [hZ1a]; exact (h2 l hl).1)
        (fun l hl => by rw [hZ1a]; exact (h2 l hl).2)
        (fun l hl => by rw [hZ1a, h3 8 (Ne.symm hXr8) (Ne.symm hXi8) (by decide) (by decide)]; exact hWr l hl)
        (fun l hl => by rw [hZ1a, h3 9 (Ne.symm hXr9) (Ne.symm hXi9) (by decide) (by decide)]; exact hWi l hl)
        (hnum s hs)
      refine ZRuns.seq' (HS1.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (zcost_stageBody Xr Xi) 7)) 12) (fun _ h => h)) (fun Z2 hZ2 => ?_)
        (le_refl _)
      obtain ⟨q1, q2, q3, q4⟩ := hZ2
      have HS2 := copyLoop_runs (E := E) (w := w) Xr Xi hXr6 hXr7 hXi6 hXi7 hXX (2 ^ k) Z2 hLR hWin
        (by rw [q3 5 (by decide) (by decide) (by decide) (by decide), hZ1v 5 (by decide) (by decide)];
            exact hZ5)
      refine ZRuns.seq' (HS2.mono (Nat.add_le_add_right (Nat.mul_le_mul_left _
        (Nat.add_le_add_right (zcost_copyBody Xr Xi) 7)) 12) (fun _ h => h)) (fun Z3 hZ3 => ?_)
        (le_refl _)
      obtain ⟨c1, c2, c3, c4⟩ := hZ3
      refine (zsl_runs (E := E) (w := w) (.mov 22 23) Z3 trivial (P := fun Z' => Z' = Z3.setv 22 (Z3.v 23)) rfl).mono
        (le_refl _) ?_
      rintro Z4 rfl
      have v3 : ∀ y : Fin NV, y ≠ 18 → y ≠ 19 → y ≠ 20 → y ≠ 21 → ((y : ℕ) < 25 ∨ 45 ≤ (y : ℕ)) →
          y ≠ 23 → y ≠ 24 → Z3.v y = Z.v y := by
        intro y y1 y2 y3 y4 hy y5 y6
        rw [c3 y y1 y2 y3 y4, q3 y y1 y2 y3 hy, hZ1v y y5 y6]
      have hZ323 : Z3.v 23 = 2 * ((2 ^ s : ℕ) : ℤ) := by
        rw [c3 23 (by decide) (by decide) (by decide) (by decide),
          q3 23 (by decide) (by decide) (by decide) (by decide)]; exact hZ123
      refine ⟨⟨?_, fun l hl => ?_, fun t t1 t2 t6 t7 => ?_, fun y hy => ?_, ?_⟩, ?_, ?_, ?_⟩
      · simp only [ZS.setv_v, if_true, hZ323]; push_cast; ring
      · simp only [ZS.setv_a]
        rw [(c1 l hl).1, (c1 l hl).2, (q1 l hl).1, (q1 l hl).2]
        exact ⟨rfl, rfl⟩
      · simp only [ZS.setv_a]
        rw [c2 t t1 t2, q2 t t6 t7, hZ1a, h3 t t1 t2 t6 t7]
      · have hy22 : y ≠ 22 := by rintro rfl; revert hy; decide
        simp only [ZS.setv_v, hy22, if_false]
        rw [v3 y (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
          (by rintro rfl; revert hy; decide) (by rcases hy with hy | hy <;> [left; right] <;> omega)
          (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)]
        exact h4 y hy
      · simp only [ZS.setv_e]; rw [c4, q4, hZ1e, h5']
      · simp only [ZS.setv_v, Fin.reduceEq, if_false]
        exact v3 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [ZS.setv_v, Fin.reduceEq, if_false]
        exact v3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      · simp only [ZS.setv_v, Fin.reduceEq, if_false]
        exact v3 17 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (Z0.setv 22 1)
    ⟨by simp, fun l hl => ⟨by simp [fftAux, hXr l hl], by simp [fftAux, hXi l hl]⟩,
      fun t _ _ _ _ => rfl, fun y hy => by
        have : y ≠ 22 := by rintro rfl; revert hy; decide
        simp [this], rfl⟩
    (by simp [h4])
  refine (H.mono (by simp [fftCost]) ?_)
  rintro Z' ⟨⟨-, h2, h3, h4, h5⟩, -⟩
  refine ⟨fun l hl => h2 l hl, h3, fun y hy => ?_, h5⟩
  rw [h4 y hy]

end RS3_RR
end


