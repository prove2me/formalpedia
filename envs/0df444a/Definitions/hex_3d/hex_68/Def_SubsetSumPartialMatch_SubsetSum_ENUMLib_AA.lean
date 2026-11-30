-- Prove2me | Definitions.hex_3d.hex_68.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_AA
-- name    : SubsetSumPartialMatch_SubsetSum_ENUMLib_AA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:39:05.317665+00:00
-- url     : https://prove2.me/theorems/3d68ed05-12ee-44bd-99ed-d60a24d5bbe9
-- title:
--   ENUM library AA: the cost is $2^{o(n)}$ times the list sizes
-- statement:
--   Supporting library for the enumeration step of Lemma 2.7 (p. 13) of the source, on the logarithmic-cost RAM. The growth lemma turning the explicit cost bound $\mathrm{poly}(n,W,\log K)\,S$ plus the split-call cost into $2^{g(n)}S$ with $g=o(n)$ when the instance bit length is bounded by a subexponential envelope.
-- source:
--   Subset Sum via Partial Match, proof of Lemma 2.7 (enumeration of the surviving records by meet in the middle, p. 13) and the abort rule of p. 14

import Definitions.hex_10.hex_33.Def_SubsetSumPartialMatch_SubsetSum_Problem
import Definitions.hex_28.hex_c1.Def_SubsetSumPartialMatch_SubsetSum_Thm22Iface
import Definitions.hex_f1.hex_75.Def_SubsetSumPartialMatch_SubsetSum_ENUMLib_B

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

noncomputable def totalCost (n Wb Lw nE A C k : ℕ) (S : ℝ) : ℝ :=
  (CP (n + 5) Lw : ℝ) + 16 * U (KofE (n + 5)) Wb +
    ((((n + 5 : ℕ) : ℝ) + 9) * (3 * U (KofE (n + 5)) Wb + oFor (KofE (n + 5)) Wb) +
    4 * oFor (KofE (n + 5)) Wb + 3 * U (KofE (n + 5)) Wb) +
    ((A : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Wb : ℝ) + 1) * S * U (KofE (n + 5)) Wb +
      200 * (2 * (wordLen ((KofE (n + 5) : ℕ) : ℤ) : ℝ) + 20) * ((C : ℝ) * ((padLen n : ℝ) + 1) ^ k)) +
    epiBound (KofE (n + 5)) nE 17 Wb
end VM
end SubsetSumPartialMatch.SubsetSum

set_option linter.unusedVariables false

namespace SubsetSumPartialMatch.SubsetSum
namespace VM

namespace G4b

def SubE (f : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N, f n ≤ (2 : ℝ) ^ (δ * n)

theorem SubE.mul {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) (hf0 : ∀ n, 0 ≤ f n)
    (hg0 : ∀ n, 0 ≤ g n) : SubE (fun n => f n * g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  rw [e]
  exact mul_le_mul (h1 n (le_of_max_le_left hn)) (h2 n (le_of_max_le_right hn)) (hg0 n)
    (by positivity)

theorem SubE.add {f g : ℕ → ℝ} (hf : SubE f) (hg : SubE g) : SubE (fun n => f n + g n) := by
  intro δ hδ
  obtain ⟨N1, h1⟩ := hf (δ / 2) (by positivity)
  obtain ⟨N2, h2⟩ := hg (δ / 2) (by positivity)
  obtain ⟨N3, h3⟩ : ∃ N3 : ℕ, 2 / δ ≤ N3 := exists_nat_ge _
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn3 : (2 / δ : ℝ) ≤ n := h3.trans (by exact_mod_cast le_of_max_le_right hn)
  have hδn : 1 ≤ δ / 2 * n := by
    rw [div_le_iff₀ hδ] at hn3
    have e2 : δ / 2 * (n : ℝ) = (n * δ) / 2 := by ring
    rw [e2]; linarith
  have e : (2 : ℝ) ^ (δ * n) = 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) := by
    rw [← Real.rpow_add (by norm_num)]; ring_nf
  have h2le : (2 : ℝ) ≤ 2 ^ (δ / 2 * n) := by
    calc (2 : ℝ) = 2 ^ (1 : ℝ) := by norm_num
      _ ≤ 2 ^ (δ / 2 * n) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδn
  have := h1 n (le_trans (le_max_left _ _) (le_of_max_le_left hn))
  have := h2 n (le_trans (le_max_right _ _) (le_of_max_le_left hn))
  rw [e]
  have h2X : 2 * (2 : ℝ) ^ (δ / 2 * n) ≤ 2 ^ (δ / 2 * n) * 2 ^ (δ / 2 * n) :=
    mul_le_mul_of_nonneg_right h2le (by positivity)
  linarith

theorem SubE.const (K : ℝ) : SubE (fun _ => K) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_atTop_atTop_of_one_lt hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop K)
  refine ⟨N, fun n hn => ?_⟩
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [← this]; exact hN n hn

theorem SubE.linear : SubE (fun n => (n : ℝ)) := by
  intro δ hδ
  have hr : (1 : ℝ) < 2 ^ δ := Real.one_lt_rpow (by norm_num) hδ
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 1 hr
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  have hpos : (0 : ℝ) < (2 ^ δ) ^ n := by positivity
  rw [pow_one, div_lt_one hpos] at h
  have : ((2 : ℝ) ^ δ) ^ n = 2 ^ (δ * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  linarith

theorem SubE.env {B : ℕ → ℕ} (hB : IsSubexpEnvelope B) : SubE (fun n => (B n : ℝ)) := by
  intro δ hδ
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hB.2.eventually (Iio_mem_nhds hδ))
  refine ⟨N + 1, fun n hn => ?_⟩
  have h := hN n (by omega)
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB1 : (1 : ℝ) ≤ B n := by exact_mod_cast hB.1 n
  have h' : Real.logb 2 (B n) / n < δ := h
  rw [div_lt_iff₀ hnpos] at h'
  have : (B n : ℝ) = 2 ^ (Real.logb 2 (B n)) := by
    rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
  show (B n : ℝ) ≤ _
  rw [this]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) h'.le

theorem SubE.pow {f : ℕ → ℝ} (hf : SubE f) (hf0 : ∀ n, 0 ≤ f n) :
    ∀ e : ℕ, SubE (fun n => f n ^ e)
  | 0 => by simpa using SubE.const 1
  | e + 1 => by
    have := SubE.mul (SubE.pow hf hf0 e) hf (fun n => pow_nonneg (hf0 n) e) hf0
    simpa [pow_succ] using this

theorem logb_littleO {f : ℕ → ℝ} (hf : SubE f) (h1 : ∀ n, 1 ≤ f n) :
    Asymptotics.IsLittleO Filter.atTop (fun n => Real.logb 2 (f n)) (fun n : ℕ => (n : ℝ)) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  obtain ⟨N, hN⟩ := hf c hc
  refine Filter.eventually_atTop.2 ⟨N, fun n hn => ?_⟩
  have hf0 : 0 < f n := lt_of_lt_of_le one_pos (h1 n)
  have hl0 : 0 ≤ Real.logb 2 (f n) := Real.logb_nonneg (by norm_num) (h1 n)
  have hl : Real.logb 2 (f n) ≤ c * n := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hf0]; exact hN n hn
  rw [Real.norm_of_nonneg hl0, Real.norm_of_nonneg (Nat.cast_nonneg n)]; exact hl

theorem wl {v m : ℕ} (h : v ≤ 2 ^ m) : (wordLen (v : ℤ) : ℝ) ≤ m + 2 := by
  have : wordLen (v : ℤ) ≤ m + 2 := wordLen_natAbs_le (by simpa using h)
  exact_mod_cast this

theorem Pc_le (K X : ℕ) (L : ℝ) (hK : (wordLen (K : ℤ) : ℝ) ≤ L) (hX : (X : ℝ) ≤ 3 * L)
    (hL : 120 ≤ L) : (Pc K X : ℝ) ≤ 25 * L ^ 2 := by
  unfold Pc; push_cast
  have h0 : (0 : ℝ) ≤ (wordLen (K : ℤ) : ℝ) + X + 120 := by positivity
  have : (wordLen (K : ℤ) : ℝ) + X + 120 ≤ 5 * L := by linarith
  exact le_trans (pow_le_pow_left₀ h0 this 2) (le_of_eq (by ring))

theorem CP_le (n Lw : ℕ) (L : ℝ) (h12 : (wordLen ((12 * KofE (n + 5) : ℕ) : ℤ) : ℝ) ≤ L)
    (hLw : (Lw : ℝ) ≤ L) (hn : (n : ℝ) + 22 ≤ L) (hn4 : 4 * (n : ℝ) + 100 ≤ L) (hL : 2200 ≤ L) :
    (CP (n + 5) Lw : ℝ) ≤ 2000 * L ^ 2 := by
  have hw21 : (wordLen ((n + 5 + 16 : ℕ) : ℤ) : ℝ) ≤ n + 5 + 16 + 2 := by
    have h : n + 5 + 16 ≤ 2 ^ (n + 5 + 16) := (Nat.lt_two_pow_self).le
    refine (wl h).trans ?_; push_cast; linarith
  have hw7 : (adrLen 7 : ℝ) ≤ 5 := by
    unfold adrLen; refine (wl (v := 7) (m := 3) (by norm_num)).trans ?_; norm_num
  have hw4 : (adrLen 4 : ℝ) ≤ 5 := by
    unfold adrLen; refine (wl (v := 4) (m := 3) (by norm_num)).trans ?_; norm_num
  unfold CP forCost
  generalize wordLen ((12 * KofE (n + 5) : ℕ) : ℤ) = X at *
  generalize wordLen ((n + 5 + 16 : ℕ) : ℤ) = Y at *
  generalize adrLen 7 = a7 at *
  generalize adrLen 4 = a4 at *
  push_cast
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have hL0 : (0 : ℝ) ≤ Lw := Nat.cast_nonneg Lw
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  have ha7 : (0 : ℝ) ≤ a7 := Nat.cast_nonneg _
  have ha4 : (0 : ℝ) ≤ a4 := Nat.cast_nonneg _
  have h1 : (X : ℝ) + Lw + 30 ≤ 3 * L := by linarith
  have h1' : 0 ≤ (X : ℝ) + Lw + 30 := by positivity
  have h3 : (4 * ((n : ℝ) + 5) + 66) * 6 + 100 + (3 * ((a7 : ℝ) + a4 + Y) + 5) ≤ 30 * L := by
    linarith
  have h2 : (n : ℝ) + 5 + 16 ≤ L := by linarith
  have h3' : 0 ≤ (4 * ((n : ℝ) + 5) + 66) * 6 + 100 + (3 * ((a7 : ℝ) + a4 + Y) + 5) := by positivity
  have hLsq : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith)
  linarith [mul_le_mul h2 h3 h3' (by linarith : (0 : ℝ) ≤ L), mul_le_mul h1 h1 h1' (by linarith : (0 : ℝ) ≤ 3 * L)]

theorem mbL (A n Bn : ℕ) (L : ℝ) (hLdef : L = 100 * ((A : ℝ) + 1) * ((n : ℝ) + Bn + 22)) :
    2200 ≤ L ∧ (A : ℝ) + 1 ≤ L ∧ (n : ℝ) + 22 ≤ L ∧ (A : ℝ) * ((n : ℝ) + Bn + 1) ≤ L ∧
      2 * (A : ℝ) * ((n : ℝ) + 1) + 4 * n + 100 ≤ L := by
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hB0 : (0 : ℝ) ≤ Bn := Nat.cast_nonneg Bn
  have hAn : (0 : ℝ) ≤ (A : ℝ) * n := mul_nonneg hA0 hn0
  have hAB : (0 : ℝ) ≤ (A : ℝ) * Bn := mul_nonneg hA0 hB0
  subst hLdef
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem mbK (n K : ℕ) (hKe : K = 2 ^ (4 * n + 84)) :
    (wordLen (K : ℤ) : ℝ) ≤ 4 * n + 86 ∧ (wordLen ((12 * K : ℕ) : ℤ) : ℝ) ≤ 4 * n + 90 ∧
      (wordLen ((frameAddr K 17 10 : ℕ) : ℤ) : ℝ) ≤ 4 * n + 91 ∧
      (wordLen ((frameAddr K 17 9 : ℕ) : ℤ) : ℝ) ≤ 4 * n + 91 := by
  have hK : (wordLen (K : ℤ) : ℝ) ≤ 4 * n + 86 := by
    exact (wl (v := K) (m := 4 * n + 84) hKe.le).trans (by push_cast; linarith)
  have h12 : (wordLen ((12 * K : ℕ) : ℤ) : ℝ) ≤ 4 * n + 90 := by
    have h : 12 * K ≤ 2 ^ (4 * n + 88) := by
      have h16 : (2 : ℕ) ^ (4 * n + 88) = 2 ^ (4 * n + 84) * 2 ^ 4 := by rw [← pow_add]
      rw [h16, ← hKe]; omega
    exact (wl h).trans (by push_cast; linarith)
  have hF : ∀ i, i ≤ 10 → (wordLen ((frameAddr K 17 i : ℕ) : ℤ) : ℝ) ≤ 4 * n + 91 := by
    intro i hi
    have h : frameAddr K 17 i ≤ 2 ^ (4 * n + 89) := by
      unfold frameAddr
      have h32 : (2 : ℕ) ^ (4 * n + 89) = 2 ^ (4 * n + 84) * 2 ^ 5 := by rw [← pow_add]
      rw [h32, ← hKe]
      have hK1 : 1 ≤ K := by rw [hKe]; exact Nat.one_le_two_pow
      have : (i + 1) * K ≤ 11 * K := Nat.mul_le_mul_right _ (by omega)
      omega
    exact (wl h).trans (by push_cast; linarith)
  exact ⟨hK, h12, hF 10 le_rfl, hF 9 (by norm_num)⟩

theorem mbE (A n nE K : ℕ) (S : ℝ) (hKe : K = 2 ^ (4 * n + 84)) (hS1 : 1 ≤ S)
    (hS2 : S ≤ (2 : ℝ) ^ (A * (n + 1))) (hnE : (nE : ℝ) ≤ A * ((n : ℝ) + 1) * S) :
    (wordLen (nE : ℤ) : ℝ) ≤ 2 * A * ((n : ℝ) + 1) + 2 ∧
      (wordLen (((nE + 13) * K : ℕ) : ℤ) : ℝ) ≤ 2 * A * ((n : ℝ) + 1) + 4 * n + 90 := by
  obtain ⟨m, hm⟩ : ∃ m, m = A * (n + 1) := ⟨_, rfl⟩
  rw [← hm] at hS2
  have hmR : (m : ℝ) = A * ((n : ℝ) + 1) := by rw [hm]; push_cast; ring
  have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self).le
  have hnE2 : nE ≤ 2 ^ (2 * m) := by
    have h : (nE : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      rw [two_mul, pow_add]
      calc (nE : ℝ) ≤ m * S := by rw [hmR]; exact hnE
        _ ≤ (2 : ℝ) ^ m * 2 ^ m := by
          apply mul_le_mul hm2 hS2 (by linarith) (by positivity)
    exact_mod_cast h
  refine ⟨?_, ?_⟩
  · exact (wl hnE2).trans (by push_cast; rw [hmR]; linarith)
  · have h : (nE + 13) * K ≤ 2 ^ (2 * m + 4 + (4 * n + 84)) := by
      rw [pow_add, pow_add, hKe]
      have : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      apply Nat.mul_le_mul_right; omega
    exact (wl h).trans (by push_cast; rw [hmR]; linarith)

theorem mbEpi (K nE Wb : ℕ) (L S : ℝ) (hL : 2200 ≤ L) (hS1 : 1 ≤ S)
    (hwK : (wordLen (K : ℤ) : ℝ) ≤ L) (hwnE : (wordLen (nE : ℤ) : ℝ) ≤ L)
    (hwnEK : (wordLen (((nE + 13) * K : ℕ) : ℤ) : ℝ) ≤ L)
    (hwF10 : (wordLen ((frameAddr K 17 10 : ℕ) : ℤ) : ℝ) ≤ L)
    (hwF9 : (wordLen ((frameAddr K 17 9 : ℕ) : ℤ) : ℝ) ≤ L)
    (hWb : (Wb : ℝ) ≤ L) (hnEL : (nE : ℝ) ≤ L ^ 2 * S) :
    epiBound K nE 17 Wb ≤ 2000 * L ^ 3 * S := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hw7 : (adrLen 7 : ℝ) ≤ 5 := by
    have := wl (v := 7) (m := 3) (by norm_num); unfold adrLen; push_cast at this ⊢; linarith
  have hw4 : (adrLen 4 : ℝ) ≤ 5 := by
    have := wl (v := 4) (m := 3) (by norm_num); unfold adrLen; push_cast at this ⊢; linarith
  have hw17 : (wordLen ((17 : ℕ) : ℤ) : ℝ) ≤ 7 := by
    have := wl (v := 17) (m := 5) (by norm_num); push_cast at this ⊢; linarith
  unfold epiBound forCost
  have p1 := Pc_le K (wordLen (nE : ℤ)) L hwK (by linarith) (by linarith)
  have p2 := Pc_le K (wordLen ((17 : ℕ) : ℤ)) L hwK (by push_cast at hw17 ⊢; linarith) (by linarith)
  have hin : (7 * (wordLen (((nE + 13) * K : ℕ) : ℤ) : ℝ) + 2 * Wb + 300 +
      (3 * ((adrLen 7 : ℝ) + adrLen 4 + wordLen (nE : ℤ)) + 5)) ≤ 14 * L := by linarith
  have hin0 : 0 ≤ (7 * (wordLen (((nE + 13) * K : ℕ) : ℤ) : ℝ) + 2 * Wb + 300 +
      (3 * ((adrLen 7 : ℝ) + adrLen 4 + wordLen (nE : ℤ)) + 5)) := by positivity
  have hprod := mul_le_mul hnEL hin hin0 (by positivity)
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL13 : L ≤ L ^ 3 := by simpa using (pow_le_pow_right₀ hL1 (by norm_num : 1 ≤ 3))
  have hL3S : L ^ 3 ≤ L ^ 3 * S := le_mul_of_one_le_right (by positivity) hS1
  have hL3 : L ^ 2 ≤ L ^ 3 * S := hL23.trans hL3S
  have hL3' : L ≤ L ^ 3 * S := hL13.trans hL3S
  have hL3'' : 1 ≤ L ^ 3 * S := hL1.trans hL3'
  have he : L ^ 2 * S * (14 * L) = 14 * (L ^ 3 * S) := by ring
  rw [he] at hprod
  push_cast at hprod p2 ⊢
  linarith

theorem mbSplit (C k : ℕ) (w p L : ℝ) (hw0 : 0 ≤ w) (hw : w ≤ L) (hp0 : 0 ≤ p) (hp : p + 1 ≤ L)
    (hL : 2200 ≤ L) :
    200 * (2 * w + 20) * ((C : ℝ) * (p + 1) ^ k) ≤ 600 * C * L ^ (k + 1) := by
  have hL0 : 0 ≤ L := by linarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hpk : (p + 1) ^ k ≤ L ^ k := pow_le_pow_left₀ (by positivity) hp k
  have h1 : 200 * (2 * w + 20) ≤ 600 * L := by linarith
  calc _ ≤ (600 * L) * ((C : ℝ) * L ^ k) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_left hpk hC0) (by positivity) (by positivity)
    _ = 600 * C * L ^ (k + 1) := by ring

theorem mbBody (A n Wb : ℕ) (S Uv L : ℝ) (hS0 : 0 ≤ S) (hU : Uv ≤ 350 * L ^ 2) (hU0 : 0 ≤ Uv)
    (ha : (A : ℝ) ≤ L) (hn : (n : ℝ) + 1 ≤ L) (hw : (Wb : ℝ) + 1 ≤ 2 * L) (hL0 : 0 ≤ L) :
    (A : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Wb : ℝ) + 1) * S * Uv ≤ 700 * L ^ 6 * S := by
  have h1 : (A : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Wb : ℝ) + 1) ≤ 2 * L ^ 4 := by
    calc (A : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Wb : ℝ) + 1) ≤ L * L ^ 2 * (2 * L) :=
          mul_le_mul (mul_le_mul ha (pow_le_pow_left₀ (by positivity) hn 2) (by positivity) hL0)
            hw (by positivity) (by positivity)
      _ = 2 * L ^ 4 := by ring
  calc (A : ℝ) * ((n : ℝ) + 1) ^ 2 * ((Wb : ℝ) + 1) * S * Uv ≤ 2 * L ^ 4 * S * (350 * L ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hS0) hU hU0 (by positivity)
    _ = 700 * L ^ 6 * S := by ring

theorem mbMid (n : ℕ) (Uv Ov L : ℝ) (hU : Uv ≤ 350 * L ^ 2) (hU0 : 0 ≤ Uv) (hO : Ov ≤ 750 * L ^ 2)
    (hO0 : 0 ≤ Ov) (hnL : (n : ℝ) + 22 ≤ L) (hL1 : 1 ≤ L) :
    16 * Uv + ((((n + 5 : ℕ) : ℝ) + 9) * (3 * Uv + Ov) + 4 * Ov + 3 * Uv) ≤ 2 * 10 ^ 4 * L ^ 3 := by
  have hL0 : 0 ≤ L := by linarith
  have h1 : (((n + 5 : ℕ) : ℝ) + 9) ≤ L := by push_cast; linarith
  have h2 : 3 * Uv + Ov ≤ 1800 * L ^ 2 := by linarith
  have := mul_le_mul h1 h2 (by positivity) hL0
  have hL23 : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  have he : L * (1800 * L ^ 2) = 1800 * L ^ 3 := by ring
  linarith

theorem mbPow (C k : ℕ) (L S : ℝ) (hL1 : 1 ≤ L) (hS1 : 1 ≤ S) :
    2000 * L ^ 2 + 2 * 10 ^ 4 * L ^ 3 + 700 * L ^ 6 * S + 600 * C * L ^ (k + 1) +
      2000 * L ^ 3 * S ≤ (10 ^ 6 * ((C : ℝ) + 1)) * L ^ (k + 6) * S := by
  have hS0 : 0 ≤ S := by linarith
  have hp3 : L ^ 2 ≤ L ^ (k + 6) := pow_le_pow_right₀ hL1 (by omega)
  have hp3' : L ^ 3 ≤ L ^ (k + 6) := pow_le_pow_right₀ hL1 (by omega)
  have hp5 : L ^ 6 ≤ L ^ (k + 6) := pow_le_pow_right₀ hL1 (by omega)
  have hpk1 : L ^ (k + 1) ≤ L ^ (k + 6) := pow_le_pow_right₀ hL1 (by omega)
  have hPk0 : 0 ≤ L ^ (k + 6) := by positivity
  have hLS : L ^ (k + 6) ≤ L ^ (k + 6) * S := le_mul_of_one_le_right hPk0 hS1
  obtain ⟨P, hP⟩ : ∃ P, P = L ^ (k + 6) := ⟨_, rfl⟩
  rw [← hP] at hp3 hp3' hp5 hpk1 hPk0 hLS ⊢
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have e3 := mul_le_mul_of_nonneg_right hp5 hS0
  have e5 := mul_le_mul_of_nonneg_right hp3' hS0
  have e4 := mul_le_mul_of_nonneg_left (hpk1.trans hLS) hC0
  have h0 : 0 ≤ P * S := by positivity
  have e6 : (C : ℝ) * (P * S) * 600 ≤ C * (P * S) * 10 ^ 6 :=
    mul_le_mul_of_nonneg_left (by norm_num) (mul_nonneg hC0 h0)
  have e : (10 ^ 6 * ((C : ℝ) + 1)) * P * S = 10 ^ 6 * (C * (P * S)) + 10 ^ 6 * (P * S) := by ring
  rw [e]
  linarith

theorem main_bound (A C k n Bn bits Wb Lw nE : ℕ) (S : ℝ) (hb : bits ≤ Bn)
    (hWb : Wb ≤ A * (n + bits + 1)) (hLw : Lw ≤ A * (n + bits + 1)) (hS1 : 1 ≤ S)
    (hS2 : S ≤ (2 : ℝ) ^ (A * (n + 1))) (hnE : (nE : ℝ) ≤ A * ((n : ℝ) + 1) * S) :
    totalCost n Wb Lw nE A C k S ≤
      (10 ^ 6 * ((C : ℝ) + 1)) * ((100 * ((A : ℝ) + 1) * ((n : ℝ) + Bn + 22)) ^ (k + 6)) * S := by
  unfold totalCost
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = 100 * ((A : ℝ) + 1) * ((n : ℝ) + Bn + 22) := ⟨_, rfl⟩
  rw [← hLdef]
  obtain ⟨hL2200, hAL, hnL, hAnL, hAn2⟩ := mbL A n Bn L hLdef
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hbR : (bits : ℝ) ≤ Bn := by exact_mod_cast hb
  have hAb := mul_le_mul_of_nonneg_left hbR hA0
  have hWbR : (Wb : ℝ) ≤ L := by
    have : (Wb : ℝ) ≤ A * ((n : ℝ) + bits + 1) := by exact_mod_cast hWb
    linarith
  have hLwR : (Lw : ℝ) ≤ L := by
    have : (Lw : ℝ) ≤ A * ((n : ℝ) + bits + 1) := by exact_mod_cast hLw
    linarith
  obtain ⟨K, hKdef⟩ : ∃ K, K = KofE (n + 5) := ⟨_, rfl⟩
  rw [← hKdef]
  have hKe : K = 2 ^ (4 * n + 84) := by
    rw [hKdef]; unfold KofE
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]; ring_nf
  obtain ⟨hwK', hw12K', hwF10', hwF9'⟩ := mbK n K hKe
  obtain ⟨hwnE', hwnEK'⟩ := mbE A n nE K S hKe hS1 hS2 hnE
  have hAn0 : 0 ≤ 2 * (A : ℝ) * ((n : ℝ) + 1) := mul_nonneg (mul_nonneg (by norm_num) hA0) (by linarith)
  have hwK : (wordLen (K : ℤ) : ℝ) ≤ L := by linarith
  have hCP : (CP (n + 5) Lw : ℝ) ≤ 2000 * L ^ 2 :=
    CP_le n Lw L (by rw [← hKdef]; linarith) hLwR hnL (by linarith) hL2200
  clear hKe hKdef hS2 hb hWb hLw hLdef
  have hnEL : (nE : ℝ) ≤ L ^ 2 * S := by
    calc (nE : ℝ) ≤ A * ((n : ℝ) + 1) * S := hnE
      _ ≤ L * L * S := by
        have ha : (A : ℝ) ≤ L := by linarith only [hAL]
        have hn : (n : ℝ) + 1 ≤ L := by linarith only [hnL]
        exact mul_le_mul_of_nonneg_right (mul_le_mul ha hn (by positivity) hL0) (by linarith)
      _ = L ^ 2 * S := by ring
  have hEpi := mbEpi K nE Wb L S hL2200 hS1 hwK (by linarith) (by linarith) (by linarith)
    (by linarith) hWbR hnEL
  have hU : U K Wb ≤ 350 * L ^ 2 := by
    unfold U; have := Pc_le K (3 * Wb) L hwK (by push_cast; linarith) (by linarith); linarith
  have hU0 : 0 ≤ U K Wb := by unfold U; positivity
  have hO : oFor K Wb ≤ 750 * L ^ 2 := by
    unfold oFor; have := Pc_le K (2 * Wb + 2) L hwK (by push_cast; linarith) (by linarith)
    linarith
  have hO0 : 0 ≤ oFor K Wb := by unfold oFor; positivity
  have hS0 : 0 ≤ S := by linarith
  have hpad : (padLen n : ℝ) + 1 ≤ L := by
    have : padLen n ≤ n + 5 := by unfold padLen; omega
    have : (padLen n : ℝ) ≤ n + 5 := by exact_mod_cast this
    linarith
  have hsplit := mbSplit C k (wordLen ((K : ℕ) : ℤ) : ℝ) (padLen n : ℝ) L (Nat.cast_nonneg _)
    hwK (Nat.cast_nonneg _) hpad hL2200
  have hbody := mbBody A n Wb S (U K Wb) L hS0 hU hU0 (by linarith) (by linarith) (by linarith) hL0
  have hmid := mbMid n (U K Wb) (oFor K Wb) L hU hU0 hO hO0 hnL hL1
  have hpow := mbPow C k L S hL1 hS1
  linarith

end G4b

theorem cost_glue_G4b (B : ℕ → ℕ) (hB : IsSubexpEnvelope B) (A C k : ℕ) :
    ∃ g : ℕ → ℝ, Asymptotics.IsLittleO Filter.atTop g (fun n : ℕ => (n : ℝ)) ∧
      ∀ (n bits Wb Lw nE : ℕ) (S : ℝ), bits ≤ B n → Wb ≤ A * (n + bits + 1) →
        Lw ≤ A * (n + bits + 1) → 1 ≤ S → S ≤ (2 : ℝ) ^ (A * (n + 1)) →
        (nE : ℝ) ≤ A * ((n : ℝ) + 1) * S →
        totalCost n Wb Lw nE A C k S ≤ (2 : ℝ) ^ g n * S := by
  set F : ℕ → ℝ := fun n : ℕ =>
    (10 ^ 6 * ((C : ℝ) + 1)) * ((100 * ((A : ℝ) + 1) * ((n : ℝ) + B n + 22)) ^ (k + 6)) with hF
  have hL1 : ∀ n : ℕ, 1 ≤ 100 * ((A : ℝ) + 1) * ((n : ℝ) + B n + 22) := by
    intro n
    have : (0 : ℝ) ≤ A := Nat.cast_nonneg A
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (0 : ℝ) ≤ B n := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ (A : ℝ) * n := by positivity
    have : (0 : ℝ) ≤ (A : ℝ) * B n := by positivity
    linarith
  have hF1 : ∀ n : ℕ, 1 ≤ F n := by
    intro n
    have h1 : 1 ≤ (100 * ((A : ℝ) + 1) * ((n : ℝ) + B n + 22)) ^ (k + 6) := one_le_pow₀ (hL1 n)
    have h2 : (1 : ℝ) ≤ 10 ^ 6 * ((C : ℝ) + 1) := by
      have : (0 : ℝ) ≤ C := Nat.cast_nonneg C
      linarith
    simp only [hF]; exact one_le_mul_of_one_le_of_one_le h2 h1
  have hSubL : G4b.SubE (fun n : ℕ => 100 * ((A : ℝ) + 1) * ((n : ℝ) + B n + 22)) := by
    have := G4b.SubE.mul (G4b.SubE.const (100 * ((A : ℝ) + 1)))
      (G4b.SubE.add (G4b.SubE.add G4b.SubE.linear (G4b.SubE.env hB)) (G4b.SubE.const 22))
      (fun _ => by positivity) (fun n => by positivity)
    simpa [mul_assoc] using this
  have hSubF : G4b.SubE F := by
    have := G4b.SubE.mul (G4b.SubE.const (10 ^ 6 * ((C : ℝ) + 1)))
      (G4b.SubE.pow hSubL (fun n => by positivity) (k + 6)) (fun _ => by positivity)
      (fun n => by positivity)
    simpa [hF] using this
  refine ⟨fun n => Real.logb 2 (F n), G4b.logb_littleO hSubF hF1, ?_⟩
  intro n bits Wb Lw nE S hb hWb hLw hS1 hS2 hnE
  have hpos : 0 < F n := lt_of_lt_of_le one_pos (hF1 n)
  rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
  exact G4b.main_bound A C k n (B n) bits Wb Lw nE S hb hWb hLw hS1 hS2 hnE
end VM
end SubsetSumPartialMatch.SubsetSum


