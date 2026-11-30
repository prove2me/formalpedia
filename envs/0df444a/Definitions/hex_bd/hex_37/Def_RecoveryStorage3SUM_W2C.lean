-- Prove2me | Definitions.hex_bd.hex_37.Def_RecoveryStorage3SUM_W2C
-- name    : RecoveryStorage3SUM_W2C
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T09:01:36.409269+00:00
-- url     : https://prove2.me/theorems/bd377c45-7d28-5be9-be75-52573d276972
-- title:
--   FFT program: assembly, cost bound and main theorem
-- statement:
--   Assembly of the whole FFT program, its step bound $O(n+p\log p)$, the word-width facts, and the theorem that the program computes the fixed-point pipeline within $\lceil C(n+p\log(p+1))\rceil$ steps.
--
--   This is part of the machine-level proof of Lemma 2.1 (the fixed-point FFT program); it contains program fragments together with their verified run specifications.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Definitions.hex_be.hex_cb.Def_RecoveryStorage3SUM_W2B2
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

def mainHS : HS :=
  .seq prologHS (.seq (.setc 57 3) (.seq (forLoop 50 1 51 52 (histBody 0)) (.seq (.add 57 57 1)
  (.seq (forLoop 50 2 51 52 (histBody 2)) (.seq haHS (.seq twHS (.seq (fftHS 0 1) (.seq (fftHS 2 3)
  (.seq (forLoop 18 5 19 20 prodBody) (.seq (fftHS 4 5) (forLoop 58 0 59 60 foldBody)))))))))))

def mainCost (p la lb : ℕ) : ℕ :=
  (zcost headHS + (((order p + 1) * (zcost orderBody + 5) + 5) + zcost scaleHS)) + (cC 3 +
  ((la * (100 + 7) + 12) + (1 + ((lb * (100 + 7) + 12) +
  ((zcost haInit + ((order p - 1) * (haBodyCost (scale (2 ^ order p) (max la lb)) + 7) + 12)) +
  ((zcost twInit + (2 ^ order p / 2 * (250 + 7) + 12)) + (fftCost (order p) (2 ^ order p) +
  (fftCost (order p) (2 ^ order p) + ((2 ^ order p * (400 + 7) + 12) +
  (fftCost (order p) (2 ^ order p) + (p * (250 + 7) + 12)))))))))))

theorem hist_ge (p : ℕ) (xs : List ℤ) (l : ℕ) (hp : 1 ≤ p) (hl : p ≤ l) : hist p xs l = 0 := by
  unfold hist
  have : xs.filter (fun a => residue p a = l) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a _ h
    have h1 : residue p a < p := by
      unfold residue
      have := Int.emod_lt_of_pos a (by exact_mod_cast hp : (0 : ℤ) < p)
      have h0 := Int.emod_nonneg a (by exact_mod_cast (by omega : p ≠ 0) : (p : ℤ) ≠ 0)
      omega
    simp at h; omega
  rw [this]; rfl

theorem hist_le (p : ℕ) (xs : List ℤ) (l : ℕ) : hist p xs l ≤ xs.length := by
  unfold hist
  exact_mod_cast List.length_filter_le _ _

theorem hist_nonneg (p : ℕ) (xs : List ℤ) (l : ℕ) : 0 ≤ hist p xs l := by
  unfold hist; positivity

theorem int_facts (s W : ℤ) (h20 : 2 ^ 20 ≤ s) (hR : 8 * s ^ 3 < W) :
    4 * (s + 1) ^ 2 < W ∧ s < W ∧ 4 * (s * s) < W ∧ 164 * s < W := by
  have hs0 : (0 : ℤ) ≤ s := le_trans (by norm_num) h20
  have a1 : (2 : ℤ) ^ 20 * s ≤ s * s := mul_le_mul_of_nonneg_right h20 hs0
  have a2 : (2 : ℤ) ^ 20 * (s * s) ≤ s ^ 3 := by
    have := mul_le_mul_of_nonneg_right h20 (mul_nonneg hs0 hs0)
    have e : s ^ 3 = s * (s * s) := by ring
    rw [e]; exact this
  have e : (s + 1) ^ 2 = s * s + 2 * s + 1 := by ring
  rw [e]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem real_facts (s W : ℝ) (h20 : 2 ^ 20 ≤ s) (hR : 8 * s ^ 3 < W) :
    3 * s ^ 2 < W ∧ 6 * s ^ 2 < W ∧ 2 * s ^ 3 < W ∧ 4 * s ^ 3 < W ∧ s ^ 3 < W := by
  have h1 : 0 ≤ s ^ 3 := by positivity
  refine ⟨by nlinarith, by nlinarith, by linarith, by linarith, by linarith⟩

set_option maxHeartbeats 4000000 in
theorem main_runs {E : Env} {w : ℕ} (hw : 0 < w) (p : ℕ) (as bs : List ℤ) (hp : 1 ≤ p) (Z0 : ZS)
    (ha : ∀ t l, Z0.a t l = 0) (he0 : Z0.e 0 = p) (he1 : Z0.e 1 = as.length)
    (he2 : Z0.e 2 = bs.length)
    (heA : ∀ i < as.length, Z0.e (3 + i) = as.getD i 0)
    (heB : ∀ i < bs.length, Z0.e (3 + as.length + i) = bs.getD i 0)
    (hxA : ∀ i < as.length, |as.getD i 0| < 2 ^ (w - 1))
    (hxB : ∀ i < bs.length, |bs.getD i 0| < 2 ^ (w - 1))
    (hoff : ((3 + as.length + bs.length : ℕ) : ℤ) < 2 ^ (w - 1))
    (hR : 8 * ((scale (2 ^ order p) (max as.length bs.length) : ℕ) : ℤ) ^ 3 < 2 ^ (w - 1)) :
    ZRuns E w mainHS Z0 (mainCost p as.length bs.length) (fun Z' =>
      ∀ r < p, Z'.e r = max (congPipeline (max as.length bs.length) p as bs r) 0 ∧
        max (congPipeline (max as.length bs.length) p as bs r) 0 < 2 ^ (w - 1)) := by
  set la := as.length with hla
  set lb := bs.length with hlb
  set n' := max la lb with hn'
  set k := order p with hk
  set L := 2 ^ k with hL
  set S := scale L n' with hS
  have hk1 : 1 ≤ k := order_pos p hp
  obtain ⟨hpL, hL4⟩ := order_spec p hp
  rw [← hk, ← hL] at hpL hL4
  have hL2 : 2 ≤ L := by omega
  have hS0 : 0 < S := by rw [hS, scale]; positivity
  have hLS6 : L ^ 8 * (n' + 2) ^ 8 ≤ S := by
    rw [hS, scale, mul_assoc]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hS20 : 2 ^ 20 ≤ S := by
    rw [hS, scale, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hLS : L ≤ S :=
    calc L ≤ L ^ 8 := Nat.le_self_pow (by norm_num) L
      _ ≤ L ^ 8 * (n' + 2) ^ 8 := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ S := hLS6
  have hS2 : 2 ≤ S := by omega
  have hSz : (2 : ℤ) ^ 20 ≤ S := by exact_mod_cast hS20
  have hS3 : (0 : ℤ) ≤ (S : ℤ) ^ 3 := by positivity
  obtain ⟨hSR4, hSR, hSSR, h164⟩ := int_facts (S : ℤ) _ hSz hR
  have hLz : (L : ℤ) ≤ S := by exact_mod_cast hLS
  have hLR : (L : ℤ) < 2 ^ (w - 1) := by linarith
  have hLSR : 4 * ((L * S : ℕ) : ℤ) < 2 ^ (w - 1) := by
    have : ((L * S : ℕ) : ℤ) ≤ (S : ℤ) * S := by
      push_cast; exact mul_le_mul_of_nonneg_right hLz (by positivity)
    linarith
  have hWL : Win w L := by
    unfold Win
    have h : ((100 + 32 * L + 32 : ℕ) : ℤ) ≤ 2 ^ (w - 1) := by push_cast; linarith
    exact_mod_cast h
  have hpW : Win w p := hWL.mono (by omega)
  have hpR : (p : ℤ) < 2 ^ (w - 1) := by
    have : (p : ℤ) ≤ L := by exact_mod_cast (by omega : p ≤ L)
    linarith
  have hkR : (k : ℤ) < 2 ^ (w - 1) := by
    have : (k : ℤ) < L := by rw [hL]; exact_mod_cast Nat.lt_two_pow_self
    linarith
  have h2kR : (2 : ℤ) ^ k < 2 ^ (w - 1) := by
    have : (2 : ℤ) ^ k = (L : ℤ) := by rw [hL]; push_cast; rfl
    rw [this]; exact hLR

  unfold mainHS mainCost
  refine ZRuns.seq (prolog_runs (E := E) hw Z0 p la lb hp he0 he1 he2 (by rw [← hk, ← hL, ← hn', ← hS]; exact hLSR))
    (fun Z1 hZ1 => ?_)
  rw [← hk, ← hL, ← hn', ← hS] at hZ1
  obtain ⟨z0, z1, z2, z3, z4, z5, z6, z7, z8, z1a, z1e⟩ := hZ1

  refine ZRuns.seq (zsl_runs (.setc 57 3) Z1 trivial (P := fun Y => Y = Z1.setv 57 3) rfl)
    (fun Z2 hZ2 => ?_)
  subst hZ2

  have H3 := histLoop_runs (E := E) hw 0 1 (Or.inl rfl) p S 3 as (Z1.setv 57 3) hp
    (by simp [z0]) (by simp [z6]) (by simp) (by simp [z1, hla])
    (fun i hi => by simp only [ZS.setv_e, z1e]; exact heA i hi) hxA
    (fun l => by simp only [ZS.setv_a, z1a, ha])
    (by push_cast at hoff ⊢; linarith [show (0 : ℤ) ≤ lb by positivity]) hpR hpW
  refine ZRuns.seq H3 (fun Z3 hZ3 => ?_)
  obtain ⟨q1, q2, q3, q4⟩ := hZ3
  have f3 : ∀ y : Fin NV, y ≠ 13 → y ≠ 50 → y ≠ 51 → y ≠ 52 → y ≠ 53 → y ≠ 54 → y ≠ 55 → y ≠ 56 →
      y ≠ 57 → Z3.v y = Z1.v y := by
    intro y y1 y2 y3 y4 y5 y6 y7 y8 y9
    rw [q3 y y1 y2 y3 y4 y5 y6 y7 y8]; simp [y9]

  refine ZRuns.seq (zsl_runs (.add 57 57 1) Z3 trivial (P := fun Y => Y = zsl (.add 57 57 1) Z3) rfl)
    (fun Z4 hZ4 => ?_)
  subst hZ4
  have z457 : (zsl (.add 57 57 1) Z3).v 57 = ((3 + la : ℕ) : ℤ) := by
    simp only [zsl, ZS.setv_v, if_true]
    rw [q3 57 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), q3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)]
    simp [z1]
  have f4 : ∀ y : Fin NV, y ≠ 13 → y ≠ 50 → y ≠ 51 → y ≠ 52 → y ≠ 53 → y ≠ 54 → y ≠ 55 → y ≠ 56 →
      y ≠ 57 → (zsl (.add 57 57 1) Z3).v y = Z1.v y := by
    intro y y1 y2 y3 y4 y5 y6 y7 y8 y9
    simp only [zsl, ZS.setv_v, y9, if_false]; exact f3 y y1 y2 y3 y4 y5 y6 y7 y8 y9

  have H5 := histLoop_runs (E := E) hw 2 2 (Or.inr rfl) p S (3 + la) bs (zsl (.add 57 57 1) Z3) hp
    (by rw [f4 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z0])
    (by rw [f4 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z6]) z457
    (by rw [f4 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z2])
    (fun i hi => by simp only [zsl, ZS.setv_e, q4, ZS.setv_e, z1e]; exact heB i hi) hxB
    (fun l => by simp only [zsl, ZS.setv_a]; rw [q2 2 (by decide)]; simp [z1a, ha])
    (by push_cast at hoff ⊢; linarith) hpR hpW
  refine ZRuns.seq H5 (fun Z5 hZ5 => ?_)
  obtain ⟨r1, r2, r3, r4⟩ := hZ5
  have f5 : ∀ y : Fin NV, y ≠ 13 → y ≠ 50 → y ≠ 51 → y ≠ 52 → y ≠ 53 → y ≠ 54 → y ≠ 55 → y ≠ 56 →
      y ≠ 57 → Z5.v y = Z1.v y := by
    intro y y1 y2 y3 y4 y5 y6 y7 y8 y9
    rw [r3 y y1 y2 y3 y4 y5 y6 y7 y8]; exact f4 y y1 y2 y3 y4 y5 y6 y7 y8 y9
  have a5 : ∀ t, t ≠ 0 → t ≠ 2 → ∀ l, Z5.a t l = 0 := by
    intro t t0 t2 l
    rw [r2 t t2]; simp only [zsl, ZS.setv_a]; rw [q2 t t0]; simp [z1a, ha]
  have a50 : ∀ l, Z5.a 0 l = hist p as l * S := by
    intro l; rw [r2 0 (by decide)]; simp only [zsl, ZS.setv_a]; exact q1 l
  have e5 : Z5.e = Z0.e := by rw [r4]; simp only [zsl, ZS.setv_e]; rw [q4]; simp [z1e]

  have H6 := haHS_runs (E := E) hw S k Z5 hS0 hk1
    (by rw [f5 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z4])
    (by rw [f5 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), z6]) hkR hSR4
  refine ZRuns.seq H6 (fun Z6 hZ6 => ?_)
  obtain ⟨s1, s2, s3, s4, s5⟩ := hZ6
  have g6 : ∀ y : Fin NV, (y : ℕ) < 10 → Z6.v y = Z1.v y := by
    intro y hy
    rw [s3 y (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)]
    exact f5 y (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide)

  set ω := halfAngle S (k - 1) with hω
  set W := tw S ω with hW
  have H7 := twHS_runs (E := E) hw S L ω Z6 hS0 hL2 hLS (RS3_W2B.nm_halfAngle S (k - 1))
    (by rw [g6 5 (by decide), z5]) (by rw [g6 6 (by decide), z6]) s1 s2 hSR4 hWL
  refine ZRuns.seq H7 (fun Z7 hZ7 => ?_)
  obtain ⟨t1, t2, t3, t4, t5⟩ := hZ7
  have g7 : ∀ y : Fin NV, (y : ℕ) < 10 → Z7.v y = Z1.v y := by
    intro y hy
    rw [t3 y (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)
      (by rintro rfl; revert hy; decide) (by rintro rfl; revert hy; decide)]
    exact g6 y hy
  have hWn : ∀ j < L / 2, RS3_W2B.nm (W j) ≤ 2 * S := by
    intro j hj
    have := RS3_W2B.nm_tw S hS0 ω (RS3_W2B.nm_halfAngle S (k - 1)) j
    have : (2 * j : ℝ) ≤ S := by
      have : ((2 * j : ℕ) : ℝ) ≤ (S : ℝ) := by exact_mod_cast (by omega : 2 * j ≤ S)
      push_cast at this; exact this
    linarith

  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := RS3_W2B.real_bounds S L n' k hL hL2 hLS6 hS20
  have hRr : 8 * (S : ℝ) ^ 3 < 2 ^ (w - 1) := by
    have : ((8 * (S : ℤ) ^ 3 : ℤ) : ℝ) < ((2 ^ (w - 1) : ℤ) : ℝ) := by exact_mod_cast hR
    push_cast at this; exact this
  have hS0r : (0 : ℝ) < S := by exact_mod_cast hS0
  have hS20r : (2 : ℝ) ^ 20 ≤ S := by exact_mod_cast hS20
  obtain ⟨rf1, rf2, rf3, rf4, rf5⟩ := real_facts (S : ℝ) _ hS20r hRr
  have hSz' : (0 : ℤ) < S := by exact_mod_cast hS0

  set xa : ℕ → Fx := fun i => if i < p then (hist p as i * S, 0) else (0, 0) with hxa
  set xb : ℕ → Fx := fun i => if i < p then (hist p bs i * S, 0) else (0, 0) with hxb
  have hxn : ∀ (xs : List ℤ), xs.length ≤ n' → ∀ q,
      RS3_W2B.nm (if q < p then (hist p xs q * S, 0) else (0, 0)) ≤ (n' : ℝ) * S := by
    intro xs hxs q
    split_ifs
    · rw [RS3_W2B.nm_real]
      have h1 := hist_le p xs q
      have h2 := hist_nonneg p xs q
      push_cast
      rw [abs_of_nonneg (by positivity)]
      have : (hist p xs q : ℝ) ≤ n' := by
        have : hist p xs q ≤ (n' : ℤ) := le_trans h1 (by exact_mod_cast hxs)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right this hS0r.le
    · rw [show ((0 : ℤ), (0 : ℤ)) = ((0 : ℤ), 0) from rfl, RS3_W2B.nm_real]; simp; positivity
  have hBa : 2 * (S : ℝ) * (3 ^ k * ((n' : ℝ) * S + 1)) < 2 ^ (w - 1) := by
    have : 2 * (S : ℝ) * (3 ^ k * ((n' : ℝ) * S + 1)) ≤ 2 * S * ((L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    linarith
  have hnumX : ∀ (X : ℕ → Fx) (M : ℝ), (∀ q < 2 ^ k, RS3_W2B.nm (X q) ≤ M) →
      2 * (S : ℝ) * (3 ^ k * (M + 1)) < 2 ^ (w - 1) → ∀ s < k, ∀ j < 2 ^ k / 2, ∀ l < 2 ^ k,
      |(W j).1 * (fftAux S k W X s l).1 - (W j).2 * (fftAux S k W X s l).2| < 2 ^ (w - 1) ∧
      |(W j).1 * (fftAux S k W X s l).2 + (W j).2 * (fftAux S k W X s l).1| < 2 ^ (w - 1) := by
    intro X M hX hB s hs j hj l hl
    obtain ⟨n1, n2⟩ := RS3_W2B.fft_num S k hS0 W X M hX hWn s hs j hj l hl
    exact ⟨RS3_W2B.int_abs_lt n1 hB, RS3_W2B.int_abs_lt n2 hB⟩
  have H8 := fftHS_runs (E := E) hw 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) S k W xa Z7 hS0 h2kR hWL
    (by rw [g7 4 (by decide), z4]) (by rw [g7 5 (by decide), z5]) (by rw [g7 6 (by decide), z6]) hSR
    (fun l hl => by
      rw [t2 0 (by decide) (by decide), s4, a50]; simp only [hxa]
      split_ifs with h
      · rfl
      · rw [hist_ge p as l hp (by omega)]; simp)
    (fun l hl => by
      rw [t2 1 (by decide) (by decide), s4, a5 1 (by decide) (by decide)]; simp only [hxa]
      split_ifs <;> rfl)
    (fun j hj => (t1 j hj).1) (fun j hj => (t1 j hj).2)
    (hnumX xa _ (fun q _ => hxn as (le_max_left _ _) q) hBa)
  refine ZRuns.seq H8 (fun Z8 hZ8 => ?_)
  obtain ⟨u1, u2, u3, u4⟩ := hZ8

  have H9 := fftHS_runs (E := E) hw 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) S k W xb Z8 hS0 h2kR hWL
    (by rw [u3 4 (by decide), g7 4 (by decide), z4]) (by rw [u3 5 (by decide), g7 5 (by decide), z5])
    (by rw [u3 6 (by decide), g7 6 (by decide), z6]) hSR
    (fun l hl => by
      rw [u2 2 (by decide) (by decide) (by decide) (by decide), t2 2 (by decide) (by decide), s4, r1]
      simp only [hxb]
      split_ifs with h
      · rfl
      · rw [hist_ge p bs l hp (by omega)]; simp)
    (fun l hl => by
      rw [u2 3 (by decide) (by decide) (by decide) (by decide), t2 3 (by decide) (by decide), s4,
        a5 3 (by decide) (by decide)]; simp only [hxb]
      split_ifs <;> rfl)
    (fun j hj => by rw [u2 8 (by decide) (by decide) (by decide) (by decide)]; exact (t1 j hj).1)
    (fun j hj => by rw [u2 9 (by decide) (by decide) (by decide) (by decide)]; exact (t1 j hj).2)
    (hnumX xb _ (fun q _ => hxn bs (le_max_right _ _) q) hBa)
  refine ZRuns.seq H9 (fun Z9 hZ9 => ?_)
  obtain ⟨v1, v2, v3, v4⟩ := hZ9
  set fa := fft S k W xa with hfa
  set fb := fft S k W xb with hfb
  set A : ℝ := (L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S with hA
  have hfaA : ∀ q < L, RS3_W2B.nm (fa q) ≤ A := fun q hq =>
    le_trans (RS3_W2B.fft_out S k hS0 W xa _ (fun q _ => hxn as (le_max_left _ _) q) hWn q hq) b1
  have hfbA : ∀ q < L, RS3_W2B.nm (fb q) ≤ A := fun q hq =>
    le_trans (RS3_W2B.fft_out S k hS0 W xb _ (fun q _ => hxn bs (le_max_right _ _) q) hWn q hq) b1
  have hA0 : 0 ≤ A := by positivity

  have H10 := prodLoop_runs (E := E) hw S L fa fb Z9 hS0
    (by rw [v3 5 (by decide), u3 5 (by decide), g7 5 (by decide), z5])
    (by rw [v3 6 (by decide), u3 6 (by decide), g7 6 (by decide), z6]) hSR hLR hWL
    (fun q hq => by rw [v2 0 (by decide) (by decide) (by decide) (by decide)]; exact (u1 q hq).1)
    (fun q hq => by rw [v2 1 (by decide) (by decide) (by decide) (by decide)]; exact (u1 q hq).2)
    (fun q hq => (v1 q hq).1) (fun q hq => (v1 q hq).2)
    (fun q hq => by
      obtain ⟨n1, n2⟩ := RS3_W2B.num_le (fa q) (fb q)
      have key : RS3_W2B.nm (fa q) * RS3_W2B.nm (fb q) ≤ A * A :=
        mul_le_mul (hfaA q hq) (hfbA q hq) (RS3_W2B.nm_nonneg _) hA0
      have hB : A * A < 2 ^ (w - 1) := by rw [← sq]; linarith
      exact ⟨RS3_W2B.int_abs_lt (le_trans n1 key) hB, RS3_W2B.int_abs_lt (le_trans n2 key) hB⟩)
  refine ZRuns.seq H10 (fun Z10 hZ10 => ?_)
  obtain ⟨w1, w2, w3, w4⟩ := hZ10

  set fc : ℕ → Fx := fun i => let c := fmul S (fa i) (fb i); (c.1, -c.2) with hfc
  have hfcM : ∀ q < 2 ^ k, RS3_W2B.nm (fc q) ≤ A ^ 2 / S + 2 := by
    intro q hq
    simp only [hfc]
    rw [RS3_W2B.nm_conj]
    refine le_trans (RS3_W2B.nm_fmul S hS0 _ _) ?_
    have key : RS3_W2B.nm (fa q) * RS3_W2B.nm (fb q) ≤ A * A :=
      mul_le_mul (hfaA q hq) (hfbA q hq) (RS3_W2B.nm_nonneg _) hA0
    have : RS3_W2B.nm (fa q) * RS3_W2B.nm (fb q) / S ≤ A ^ 2 / S := by
      rw [sq]; exact div_le_div_of_nonneg_right key hS0r.le
    linarith
  have hBc : 2 * (S : ℝ) * (3 ^ k * (A ^ 2 / S + 2 + 1)) < 2 ^ (w - 1) := by
    have : (3 : ℝ) ^ k * (A ^ 2 / S + 2 + 1) ≤ 2 * (S : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right b6 (by positivity)) b4
    have : 2 * (S : ℝ) * (3 ^ k * (A ^ 2 / S + 2 + 1)) ≤ 2 * S * (2 * (S : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have H11 := fftHS_runs (E := E) hw 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) S k W fc Z10 hS0 h2kR hWL
    (by rw [w3 4 (by decide) (by decide) (by decide) (by decide), v3 4 (by decide), u3 4 (by decide),
      g7 4 (by decide), z4])
    (by rw [w3 5 (by decide) (by decide) (by decide) (by decide), v3 5 (by decide), u3 5 (by decide),
      g7 5 (by decide), z5])
    (by rw [w3 6 (by decide) (by decide) (by decide) (by decide), v3 6 (by decide), u3 6 (by decide),
      g7 6 (by decide), z6]) hSR
    (fun l hl => (w1 l hl).1) (fun l hl => (w1 l hl).2)
    (fun j hj => by
      rw [w2 8 (by decide) (by decide), v2 8 (by decide) (by decide) (by decide) (by decide),
        u2 8 (by decide) (by decide) (by decide) (by decide)]; exact (t1 j hj).1)
    (fun j hj => by
      rw [w2 9 (by decide) (by decide), v2 9 (by decide) (by decide) (by decide) (by decide),
        u2 9 (by decide) (by decide) (by decide) (by decide)]; exact (t1 j hj).2)
    (hnumX fc _ hfcM hBc)
  refine ZRuns.seq H11 (fun Z11 hZ11 => ?_)
  obtain ⟨x1, x2, x3, x4⟩ := hZ11

  set D := fft S k W fc with hD
  have hDb : ∀ q < L, |((D q).1 : ℝ)| ≤ 2 * (S : ℝ) ^ 2 := by
    intro q hq
    have h1 := RS3_W2B.fft_out S k hS0 W fc _ hfcM hWn q hq
    have h2 := RS3_W2B.abs1_le (D q)
    have : (3 : ℝ) ^ k * (A ^ 2 / S + 2 + 1) ≤ 2 * (S : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right b6 (by positivity)) b4
    linarith
  have hhalf : ((L * S / 2 : ℕ) : ℝ) ≤ (S : ℝ) ^ 2 := by
    have : ((L * S / 2 : ℕ) : ℝ) ≤ ((L * S : ℕ) : ℝ) := by exact_mod_cast Nat.div_le_self _ _
    push_cast at this; linarith
  have hnumD : ∀ q < L, |(((D q).1 + ((L * S / 2 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 3 * (S : ℝ) ^ 2 := by
    intro q hq
    push_cast
    have h0 : (0 : ℝ) ≤ ((L * S / 2 : ℕ) : ℝ) := by positivity
    calc |((D q).1 : ℝ) + ((L * S / 2 : ℕ) : ℝ)| ≤ |((D q).1 : ℝ)| + |((L * S / 2 : ℕ) : ℝ)| :=
          abs_add_le _ _
      _ ≤ 2 * (S : ℝ) ^ 2 + (S : ℝ) ^ 2 := by rw [abs_of_nonneg h0]; push_cast at hhalf; linarith [hDb q hq]
      _ = 3 * (S : ℝ) ^ 2 := by ring
  have h3S : 3 * (S : ℝ) ^ 2 < 2 ^ (w - 1) := rf1
  have hsum : ∀ r < p, |((D r).1 + ((L * S / 2 : ℕ) : ℤ)) / ((L * S : ℕ) : ℤ) +
    ((D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)) / ((L * S : ℕ) : ℤ)| < 2 ^ (w - 1) := by
    intro r hr
    have i1 := Int.abs_ediv_le_abs ((D r).1 + ((L * S / 2 : ℕ) : ℤ)) ((L * S : ℕ) : ℤ)
    have i2 := Int.abs_ediv_le_abs ((D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)) ((L * S : ℕ) : ℤ)
    have j1 := hnumD r (by omega)
    have j2 := hnumD (r + p) (by omega)
    have : |(((D r).1 + ((L * S / 2 : ℕ) : ℤ)) / ((L * S : ℕ) : ℤ) +
        ((D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)) / ((L * S : ℕ) : ℤ) : ℤ)| ≤
        |(D r).1 + ((L * S / 2 : ℕ) : ℤ)| + |(D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)| :=
      le_trans (abs_add_le _ _) (add_le_add i1 i2)
    have k1 : |(((D r).1 + ((L * S / 2 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 3 * (S : ℝ) ^ 2 := by exact_mod_cast j1
    have k2 : |(((D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ) : ℤ) : ℝ)| ≤ 3 * (S : ℝ) ^ 2 := by
      exact_mod_cast j2
    have k3 : (|(D r).1 + ((L * S / 2 : ℕ) : ℤ)| : ℝ) + |(D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)| <
        (2 : ℝ) ^ (w - 1) := by push_cast at k1 k2 ⊢; linarith
    have k4 : ((|(D r).1 + ((L * S / 2 : ℕ) : ℤ)| + |(D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)| : ℤ) : ℝ) <
        ((2 ^ (w - 1) : ℤ) : ℝ) := by push_cast at k1 k2 ⊢; linarith
    have k5 : |(D r).1 + ((L * S / 2 : ℕ) : ℤ)| + |(D (r + p)).1 + ((L * S / 2 : ℕ) : ℤ)| <
        2 ^ (w - 1) := by exact_mod_cast k4
    exact lt_of_le_of_lt this k5
  have H12 := foldLoop_runs (E := E) hw p L (L * S) (L * S / 2) (fun q => (D q).1) Z11
    (Nat.mul_pos (by omega) hS0)
    (by rw [x3 0 (by decide), w3 0 (by decide) (by decide) (by decide) (by decide), v3 0 (by decide),
      u3 0 (by decide), g7 0 (by decide), z0])
    (by rw [x3 7 (by decide), w3 7 (by decide) (by decide) (by decide) (by decide), v3 7 (by decide),
      u3 7 (by decide), g7 7 (by decide), z7])
    (by rw [x3 8 (by decide), w3 8 (by decide) (by decide) (by decide) (by decide), v3 8 (by decide),
      u3 8 (by decide), g7 8 (by decide), z8]) hpL hLR hWL (by linarith)
    (fun q hq => (x1 q hq).1)
    (fun q hq => RS3_W2B.int_abs_lt (hnumD q hq) h3S)
    hsum
  refine H12.mono le_rfl ?_
  intro Z' hZ' r hr
  refine ⟨by rw [hZ' r hr]; rfl, ?_⟩
  have := abs_lt.mp (hsum r hr)
  exact max_lt this.2 (by positivity)

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

theorem zc_head : zcost headHS ≤ 200 := by decide
theorem zc_order : zcost orderBody ≤ 50 := by decide
theorem zc_scale : zcost scaleHS ≤ 200 := by decide
theorem zc_haInit : zcost haInit ≤ 100 := by decide
theorem zc_haPre1 : zcost haPre1 ≤ 100 := by decide
theorem zc_haMid : zcost haMid ≤ 100 := by decide
theorem zc_haPost : zcost haPost ≤ 100 := by decide
theorem zc_twInit : zcost twInit ≤ 100 := by decide
theorem zc_isqPre : zcost isqrtPre ≤ 100 := by decide
theorem zc_isqBody : zcost isqrtBody ≤ 100 := by decide
theorem cC3 : cC 3 ≤ 20 := by decide
theorem cC1' : cC 1 ≤ 20 := by decide

theorem sq_le_two_pow (j : ℕ) : j ^ 2 ≤ 2 * 2 ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rcases Nat.lt_or_ge j 3 with h | h
    · interval_cases j <;> norm_num
    · have e : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
      have h2 : 2 * j + 1 ≤ j ^ 2 := by nlinarith
      rw [e, show 2 ^ (j + 1) = 2 * 2 ^ j by ring]; omega

theorem log_sq_le (m : ℕ) : Nat.log 2 m ^ 2 ≤ 2 * m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have := Nat.pow_log_le_self 2 hm.ne'
    have := sq_le_two_pow (Nat.log 2 m)
    omega

theorem order_le_log (p : ℕ) : order p ≤ Nat.log 2 (p + 1) + 2 := by
  unfold order
  apply Nat.clog_le_of_le_pow
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (p + 1)
  rw [pow_succ, pow_succ] at *
  omega

theorem clog_scale_le (k n' n : ℕ) (hn : n' ≤ n) :
    Nat.clog 2 (scale (2 ^ k) n' + 1) ≤ 28 + 8 * k + 8 * Nat.log 2 (n + 2) := by
  apply Nat.clog_le_of_le_pow
  have h1 := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (n + 2)
  have h2 : n' + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := by omega
  have h3 : (n' + 2) ^ 8 < (2 ^ (Nat.log 2 (n + 2) + 1)) ^ 8 :=
    Nat.pow_lt_pow_left h2 (by norm_num)
  have e : 2 ^ (28 + 8 * k + 8 * Nat.log 2 (n + 2)) =
      2 ^ 20 * (2 ^ k) ^ 8 * (2 ^ (Nat.log 2 (n + 2) + 1)) ^ 8 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
  rw [e, scale]
  have : 0 < 2 ^ 20 * (2 ^ k) ^ 8 := by positivity
  have := Nat.mul_lt_mul_of_pos_left h3 this
  omega

theorem fftCost_eq (k L : ℕ) : fftCost k L = cC 1 + 12 + 35 * k + 644 * (k * L) := by
  unfold fftCost; ring

theorem haBodyCost_le (S : ℕ) : haBodyCost S ≤ 510 + 210 * Nat.clog 2 (S + 1) := by
  unfold haBodyCost isqCost
  have h1 := zc_haPre1; have h2 := zc_haMid; have h3 := zc_haPost; have h4 := zc_isqPre
  have h5 : Nat.clog 2 (S + 1) * (zcost isqrtBody + 5) ≤ Nat.clog 2 (S + 1) * 105 :=
    Nat.mul_le_mul_left _ (by have := zc_isqBody; omega)
  omega

theorem mainCost_le (n p la lb : ℕ) (hp : 1 ≤ p) (ha : la ≤ n) (hb : lb ≤ n) :
    mainCost p la lb + 1 ≤ 100000 * (n + p * (Nat.log 2 (p + 1) + 1)) := by
  unfold mainCost
  rw [fftCost_eq]
  have hk := order_le_log p
  obtain ⟨-, hL4⟩ := order_spec p hp
  have hc := clog_scale_le (order p) (max la lb) n (max_le ha hb)
  have hlp : Nat.log 2 (p + 1) < p + 1 := Nat.log_lt_self 2 (by omega)
  have hln := log_sq_le (n + 2)
  set k := order p
  set L := 2 ^ k
  set c := Nat.clog 2 (scale L (max la lb) + 1)
  set q := Nat.log 2 (p + 1) + 1
  set l := Nat.log 2 (n + 2)
  have hhb := haBodyCost_le (scale L (max la lb))
  rw [← show c = Nat.clog 2 (scale L (max la lb) + 1) from rfl] at hhb
  have hq1 : 1 ≤ q := by omega
  have hX : q ≤ p * q := Nat.le_mul_of_pos_left _ (by omega)
  have hpX : p ≤ p * q := Nat.le_mul_of_pos_right _ (by omega)
  have hkq : k ≤ 2 * q := by omega
  have hqq : q * q ≤ 2 * (p * q) := by
    have : q ≤ 2 * p := by omega
    calc q * q ≤ (2 * p) * q := Nat.mul_le_mul_right _ this
      _ = 2 * (p * q) := by ring
  have hkL : k * L ≤ 8 * (p * q) := by
    calc k * L ≤ (2 * q) * (4 * p) := Nat.mul_le_mul hkq hL4.le
      _ = 8 * (p * q) := by ring
  have hkk : k * k ≤ 8 * (p * q) := by
    calc k * k ≤ (2 * q) * (2 * q) := Nat.mul_le_mul hkq hkq
      _ = 4 * (q * q) := by ring
      _ ≤ 8 * (p * q) := by omega
  have hkl : k * l ≤ k * k + l * l := by nlinarith
  have hll : l * l ≤ 2 * (n + 2) := by rw [← sq]; exact hln
  have hkc : k * c ≤ 28 * k + 8 * (k * k) + 8 * (k * l) := by
    calc k * c ≤ k * (28 + 8 * k + 8 * l) := Nat.mul_le_mul_left _ hc
      _ = 28 * k + 8 * (k * k) + 8 * (k * l) := by ring
  have hT4 : (k - 1) * (haBodyCost (scale L (max la lb)) + 7) ≤ 517 * k + 210 * (k * c) := by
    calc (k - 1) * (haBodyCost (scale L (max la lb)) + 7) ≤ k * (517 + 210 * c) :=
          Nat.mul_le_mul (Nat.sub_le _ _) (by omega)
      _ = 517 * k + 210 * (k * c) := by ring
  have hT1 : (k + 1) * (zcost orderBody + 5) ≤ 55 * k + 55 := by
    have := zc_order
    calc (k + 1) * (zcost orderBody + 5) ≤ (k + 1) * 55 := Nat.mul_le_mul_left _ (by omega)
      _ = 55 * k + 55 := by ring
  have hL2 : L / 2 ≤ L := Nat.div_le_self _ _
  have := zc_head; have := zc_scale; have := zc_haInit; have := zc_twInit; have := cC3
  have := cC1'
  linarith

end RS3_RR
end

section
set_option autoImplicit false

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

theorem mainHS_evalFree : mainHS.EvalFree := by
  simp [mainHS, prologHS, headHS, orderBody, scaleHS, scale1, scale2, seqs, forLoop, histBody,
    resHS, haHS, haInit, haBody, haPre1, isqrtHS, isqrtPre, isqrtBody, haMid, haPost, twHS, twInit,
    twBody, fdivHS, fftHS, fftOuter, stageBody, copyBody, prodBody, foldBody, HS.EvalFree]

theorem width_facts (H κ n p la lb : ℕ) (hp : 1 ≤ p) (hpH : p ≤ H * (n + 2) ^ κ)
    (ha : la ≤ n) (hb : lb ≤ n) :
    let w := wordWidth (200 + 32 * (Nat.log 2 H + 1) + 32 * κ) n
    0 < w ∧ 8 * (scale (2 ^ order p) (max la lb)) ^ 3 < 2 ^ (w - 1) ∧
      H * (n + 2) ^ κ < 2 ^ (w - 1) ∧ 3 + la + lb < 2 ^ (w - 1) := by
  intro w
  set h := Nat.log 2 H
  set l := Nat.log 2 (n + 2)
  have hH : H < 2 ^ (h + 1) := Nat.lt_pow_succ_log_self (by norm_num) H
  have hn : n + 2 < 2 ^ (l + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n + 2)
  set E0 := h + 1 + (l + 1) * κ
  have hw : w = (200 + 32 * (h + 1) + 32 * κ) * (l + 1) := rfl
  have hHn : H * (n + 2) ^ κ < 2 ^ E0 := by
    have h1 : (n + 2) ^ κ ≤ (2 ^ (l + 1)) ^ κ := Nat.pow_le_pow_left hn.le κ
    have e : 2 ^ E0 = 2 ^ (h + 1) * (2 ^ (l + 1)) ^ κ := by rw [← pow_mul, ← pow_add]
    rw [e]
    calc H * (n + 2) ^ κ ≤ H * (2 ^ (l + 1)) ^ κ := Nat.mul_le_mul_left _ h1
      _ < 2 ^ (h + 1) * (2 ^ (l + 1)) ^ κ := Nat.mul_lt_mul_of_pos_right hH (by positivity)
  obtain ⟨-, hL4⟩ := order_spec p hp
  have hL : 2 ^ order p < 2 ^ (E0 + 2) := by
    have : 2 ^ (E0 + 2) = 4 * 2 ^ E0 := by ring
    omega
  have hn' : max la lb + 2 < 2 ^ (l + 1) := by have := max_le ha hb; omega
  have hS : scale (2 ^ order p) (max la lb) < 2 ^ (44 + 8 * E0 + 8 * l) := by
    unfold scale
    have h1 : (2 ^ order p) ^ 8 < (2 ^ (E0 + 2)) ^ 8 := Nat.pow_lt_pow_left hL (by norm_num)
    have h2 : (max la lb + 2) ^ 8 < (2 ^ (l + 1)) ^ 8 := Nat.pow_lt_pow_left hn' (by norm_num)
    have e : 2 ^ (44 + 8 * E0 + 8 * l) = 2 ^ 20 * (2 ^ (E0 + 2)) ^ 8 * (2 ^ (l + 1)) ^ 8 := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
    rw [e]
    calc 2 ^ 20 * (2 ^ order p) ^ 8 * (max la lb + 2) ^ 8
        < 2 ^ 20 * (2 ^ (E0 + 2)) ^ 8 * (max la lb + 2) ^ 8 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h1 (by positivity)) (by positivity)
      _ ≤ 2 ^ 20 * (2 ^ (E0 + 2)) ^ 8 * (2 ^ (l + 1)) ^ 8 := Nat.mul_le_mul_left _ h2.le
  have hS3 : 8 * (scale (2 ^ order p) (max la lb)) ^ 3 < 2 ^ (135 + 24 * E0 + 24 * l) := by
    have : (scale (2 ^ order p) (max la lb)) ^ 3 < (2 ^ (44 + 8 * E0 + 8 * l)) ^ 3 :=
      Nat.pow_lt_pow_left hS (by norm_num)
    have e : 2 ^ (135 + 24 * E0 + 24 * l) = 8 * (2 ^ (44 + 8 * E0 + 8 * l)) ^ 3 := by
      rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 by rfl, ← pow_add]; congr 1; ring
    omega
  have hexp : 135 + 24 * E0 + 24 * l ≤ w - 1 := by
    have e1 : w = 200 * (l + 1) + 32 * ((h + 1) * (l + 1)) + 32 * (κ * (l + 1)) := by rw [hw]; ring
    have e2 : E0 = h + 1 + κ * (l + 1) := by simp only [E0]; ring
    have : h + 1 ≤ (h + 1) * (l + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hexp2 : E0 ≤ w - 1 := by omega
  have hexp3 : l + 2 ≤ w - 1 := by omega
  refine ⟨by omega, lt_of_lt_of_le hS3 (Nat.pow_le_pow_right (by norm_num) hexp),
    lt_of_lt_of_le hHn (Nat.pow_le_pow_right (by norm_num) hexp2), ?_⟩
  have : 2 ^ (l + 2) ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by norm_num) hexp3
  have e : 2 ^ (l + 2) = 2 * 2 ^ (l + 1) := by ring
  omega

theorem time_bound (n p la lb : ℕ) (hp : 1 ≤ p) (ha : la ≤ n) (hb : lb ≤ n) :
    ((mainCost p la lb + 1 : ℕ) : ℝ) ≤ 300000 * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1)) := by
  have h1 := mainCost_le n p la lb hp ha hb
  have h1r : ((mainCost p la lb + 1 : ℕ) : ℝ) ≤ 100000 * ((n : ℝ) + p * ((Nat.log 2 (p + 1) : ℝ) + 1)) := by
    exact_mod_cast h1
  have hl2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hp1 : (2 : ℝ) ≤ (p : ℝ) + 1 := by
    have : (1 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hlog : Real.log 2 ≤ Real.log ((p : ℝ) + 1) := Real.log_le_log (by norm_num) hp1
  have hpow : ((2 ^ Nat.log 2 (p + 1) : ℕ) : ℝ) ≤ (p : ℝ) + 1 := by
    have := Nat.pow_log_le_self 2 (show p + 1 ≠ 0 by omega)
    exact_mod_cast this
  have hlp : (Nat.log 2 (p + 1) : ℝ) * Real.log 2 ≤ Real.log ((p : ℝ) + 1) := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    push_cast at hpow; exact hpow
  have hq : (Nat.log 2 (p + 1) : ℝ) + 1 ≤ 3 * Real.log ((p : ℝ) + 1) := by
    have h0 : (0 : ℝ) ≤ Nat.log 2 (p + 1) := by positivity
    nlinarith
  have hp0 : (0 : ℝ) ≤ p := by positivity
  have : (p : ℝ) * ((Nat.log 2 (p + 1) : ℝ) + 1) ≤ p * (3 * Real.log ((p : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hq hp0
  have hn0 : (0 : ℝ) ≤ n := by positivity
  nlinarith

end RS3_RR

namespace RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT

theorem max_toNat (x : ℤ) : (max x 0).toNat = x.toNat := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, Int.toNat_of_nonpos h]; rfl
  · rw [max_eq_left h]

theorem getD_bound (ws : List ℤ) (B : ℤ) (hB : 0 < B) (h : ∀ x ∈ ws, |x| < B) (i : ℕ) :
    |ws.getD i 0| < B := by
  rcases Nat.lt_or_ge i ws.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simpa using hB

end RS3_RR

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.FFT RS3_RR in
theorem congPipeline_ram_W2 (H κ : ℕ) :
    ∃ (b : ℕ) (P : List Instr) (C : ℝ), 0 < b ∧ 0 < C ∧
      ∀ (n p : ℕ) (as bs : List ℤ), 1 ≤ p → (p : ℤ) ≤ (H : ℤ) * ((n : ℤ) + 2) ^ κ →
        as.length ≤ n → bs.length ≤ n →
        (∀ a ∈ as, PolyBounded H κ n a) → (∀ b' ∈ bs, PolyBounded H κ n b') →
        ∀ ω : Coins, ∃ m,
          exec P ω ⌈C * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1))⌉₊ 0 0
              (loadWords (wordWidth b n)
                ((p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs))) = some m ∧
            ∀ r < p, (m (r : ℤ)).toNat = (congPipeline (max as.length bs.length) p as bs r).toNat := by
  refine ⟨200 + 32 * (Nat.log 2 H + 1) + 32 * κ, mainHS.prog.map unbase, 300000, by omega,
    by norm_num, ?_⟩
  intro n p as bs hp hpH ha hb hA hB ω
  have hpH' : p ≤ H * (n + 2) ^ κ := by exact_mod_cast hpH
  obtain ⟨hw, hR, hHn, hoff⟩ := width_facts H κ n p as.length bs.length hp hpH' ha hb
  set w := wordWidth (200 + 32 * (Nat.log 2 H + 1) + 32 * κ) n with hwdef
  set ws : List ℤ := (p : ℤ) :: (as.length : ℤ) :: (bs.length : ℤ) :: (as ++ bs) with hws
  have hbig : (H : ℤ) * ((n : ℤ) + 2) ^ κ < 2 ^ (w - 1) := by exact_mod_cast hHn
  have hoffz : ((3 + as.length + bs.length : ℕ) : ℤ) < 2 ^ (w - 1) := by exact_mod_cast hoff
  have hpos : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  have hws_b : ∀ x ∈ ws, |x| < 2 ^ (w - 1) := by
    intro x hx
    simp only [hws, List.mem_cons, List.mem_append] at hx
    rcases hx with rfl | rfl | rfl | hx | hx
    · rw [abs_of_nonneg (by positivity)]; linarith
    · rw [abs_of_nonneg (by positivity)]; push_cast at hoffz; linarith [show (0 : ℤ) ≤ bs.length by positivity]
    · rw [abs_of_nonneg (by positivity)]; push_cast at hoffz; linarith [show (0 : ℤ) ≤ as.length by positivity]
    · exact lt_of_le_of_lt (hA x hx) hbig
    · exact lt_of_le_of_lt (hB x hx) hbig
  let E : Env := ⟨0, fun _ => 0, ω⟩
  let Z0 : ZS := ⟨fun _ => 0, fun _ _ => 0, fun i => (loadWords w ws i).toInt⟩
  have hemb : Z0.emb w = St.init (loadWords w ws) := by
    simp only [ZS.emb, St.init, Z0, iv_zero, iv_toInt]
  have hZe : ∀ i : ℕ, Z0.e i = ws.getD i 0 := by
    intro i
    show (loadWords w ws (i : ℤ)).toInt = _
    rw [loadWords_nat]
    have := abs_lt.mp (getD_bound ws _ hpos hws_b i)
    exact toInt_iv' hw (by linarith) this.2
  have hxb : ∀ (xs : List ℤ), (∀ x ∈ xs, PolyBounded H κ n x) → ∀ i < xs.length,
      |xs.getD i 0| < 2 ^ (w - 1) := by
    intro xs hxs i hi
    rw [List.getD_eq_getElem _ _ hi]
    exact lt_of_le_of_lt (hxs _ (List.getElem_mem hi)) hbig
  have Hm := main_runs (E := E) hw p as bs hp Z0 (fun _ _ => rfl)
    (by rw [hZe]; rfl) (by rw [hZe]; rfl) (by rw [hZe]; rfl)
    (fun i hi => by
      rw [hZe, hws, show 3 + i = i + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
      exact List.getD_append _ _ _ _ hi)
    (fun i hi => by
      rw [hZe, hws, show 3 + as.length + i = (as.length + i) + 1 + 1 + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by omega)]
      congr 1; omega)
    (hxb as hA) (hxb bs hB) hoffz (by exact_mod_cast hR)
  have HR := Hm 0
  rw [hemb] at HR
  obtain ⟨m', A', c', ⟨-, Z', hA', hpost⟩, R, hrun⟩ := HR.run_le hw (loadWords w ws) (Rep.loadWords w ws)
  have hT : mainCost p as.length bs.length + 1 ≤
      ⌈(300000 : ℝ) * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1))⌉₊ := by
    have h1 := time_bound n p as.length bs.length hp ha hb
    have h2 := Nat.le_ceil ((300000 : ℝ) * ((n : ℝ) + (p : ℝ) * Real.log ((p : ℝ) + 1)))
    exact_mod_cast le_trans h1 h2
  refine ⟨m', ?_, ?_⟩
  · rw [HS.exec_prog mainHS mainHS_evalFree E.N E.f]
    exact hrun _ hT
  · intro r hr
    have h1 := R.2.2 r
    rw [h1, hA']
    obtain ⟨he, hlt⟩ := hpost r hr
    show (iv w (Z'.e r)).toNat = _
    rw [he, toNat_iv (le_max_right _ _) (lt_of_lt_of_le hlt
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le w 1))), max_toNat]
end


