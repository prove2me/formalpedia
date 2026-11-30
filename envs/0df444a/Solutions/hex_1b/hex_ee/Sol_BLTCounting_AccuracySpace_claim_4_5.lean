-- Prove2me | solution 1 for BLTCounting.AccuracySpace.claim_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:19:45.474053+00:00
-- url     : https://prove2.me/submissions/4f119d38-c49c-403b-9bd2-85d88bb81774

import Mathlib
import Definitions.hex_ac.hex_8f.Def_BLTCounting_AccuracySpace_FourierKernel
import Definitions.hex_52.hex_3a.Def_BLTCounting_AccuracySpace_GeometricBlocks
import Definitions.hex_ac.hex_9a.Def_BLTCounting_AccuracySpace_Sequences
import Theorems.hex_f1.hex_89.Thm_BLTCounting_AccuracySpace_claim_4_4
open BLTCounting.AccuracySpace
namespace C45Aux
noncomputable def fR (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4 ^ k
lemma fR_nonneg (k : ℕ) : 0 ≤ fR k := by unfold fR; positivity
lemma fR_sq_mul_W (k : ℕ) : fR k ^ 2 * (Real.Wallis.W k * (2 * k + 1)) = 1 := by
  rw [Real.Wallis.W_eq_factorial_ratio]
  have h1 : ((k.centralBinom : ℝ)) * (k.factorial : ℝ) * (k.factorial : ℝ) = ((2 * k).factorial : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have := Nat.choose_mul_factorial_mul_factorial (n := 2 * k) (k := k) (by omega)
    rw [show 2 * k - k = k by omega] at this
    exact_mod_cast this
  have hf : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hk : (0 : ℝ) < (2 * k + 1 : ℝ) := by positivity
  unfold fR
  rw [← h1]
  have hc : (0 : ℝ) < (k.centralBinom : ℝ) := by exact_mod_cast Nat.centralBinom_pos k
  have hkf : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  field_simp
  rw [show (4 : ℝ) ^ k = 2 ^ (2 * k) by rw [pow_mul]; norm_num]
  rw [show (2 : ℝ) ^ (4 * k) = (2 ^ (2 * k)) ^ 2 by rw [← pow_mul]; ring_nf]
lemma fR_upper (k : ℕ) (hk : 1 ≤ k) : Real.pi * k * fR k ^ 2 ≤ 1 := by
  have hW := Real.Wallis.le_W k
  have hWp := Real.Wallis.W_pos k
  have e := fR_sq_mul_W k
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpi := Real.pi_pos
  have hf2 : fR k ^ 2 = 1 / (Real.Wallis.W k * (2 * k + 1)) := by
    rw [eq_div_iff (by positivity)]; exact e
  rw [hf2, mul_one_div, div_le_one (by positivity)]
  have : ((2 : ℝ) * k + 1) / (2 * k + 2) * (Real.pi / 2) * (2 * k + 1) ≤ Real.Wallis.W k * (2 * k + 1) :=
    mul_le_mul_of_nonneg_right hW (by positivity)
  refine le_trans ?_ this
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [hpi]
lemma fR_lower (k : ℕ) : 2 * (k : ℝ) / (2 * k + 1) ≤ Real.pi * k * fR k ^ 2 := by
  have hW := Real.Wallis.W_le k
  have hWp := Real.Wallis.W_pos k
  have e := fR_sq_mul_W k
  have hpi := Real.pi_pos
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hf2 : fR k ^ 2 = 1 / (Real.Wallis.W k * (2 * k + 1)) := by
    rw [eq_div_iff (by positivity)]; exact e
  rw [hf2, div_le_iff₀ (by positivity)]
  rw [show Real.pi * k * (1 / (Real.Wallis.W k * (2 * k + 1))) * (2 * k + 1) = Real.pi * k / Real.Wallis.W k by
    field_simp]
  rw [le_div_iff₀ hWp]
  nlinarith [mul_le_mul_of_nonneg_left hW hk0]
lemma c0_nonneg (t : ℝ) : 0 ≤ c0 t := by unfold c0; positivity
lemma c0_sq (t : ℝ) : c0 t ^ 2 = (2 * Real.pi)⁻¹ / Real.cosh (t / 2) := by
  unfold c0
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring
lemma cosh_add_le (a b : ℝ) : Real.cosh (a + b) ≤ Real.cosh a * Real.exp |b| := by
  rw [Real.cosh_add]
  have h1 : |Real.sinh a| ≤ Real.cosh a := by
    have := Real.cosh_sq a
    have hc := Real.cosh_pos a
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (Real.sinh a + Real.cosh a), sq_nonneg (Real.sinh a - Real.cosh a)]
  have h2 : Real.cosh b + |Real.sinh b| = Real.exp |b| := by
    rw [← Real.cosh_abs b, ← Real.cosh_add_sinh]
    congr 1
    rcases le_total 0 b with hb | hb
    · rw [abs_of_nonneg hb, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hb)]
    · rw [abs_of_nonpos hb, abs_of_nonpos (Real.sinh_nonpos_iff.mpr hb), Real.sinh_neg]
  have hc := Real.cosh_pos a
  calc Real.cosh a * Real.cosh b + Real.sinh a * Real.sinh b
      ≤ Real.cosh a * Real.cosh b + |Real.sinh a| * |Real.sinh b| := by
        have := le_abs_self (Real.sinh a * Real.sinh b); rw [abs_mul] at this; linarith
    _ ≤ Real.cosh a * Real.cosh b + Real.cosh a * |Real.sinh b| := by gcongr
    _ = Real.cosh a * Real.exp |b| := by rw [← h2]; ring
lemma exp_half_le (h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : Real.exp (h / 2) ≤ 1 + h := by
  have := Real.add_one_le_exp (-(h / 2))
  have hp := Real.exp_pos (h / 2)
  have e : Real.exp (-(h / 2)) * Real.exp (h / 2) = 1 := by rw [← Real.exp_add]; simp
  nlinarith
lemma c0_ratio (x y h : ℝ) (hxy : |x - y| ≤ h) (h1 : h ≤ 1) :
    c0 x ≤ c0 y * (1 + h / 2) ∧ c0 y * (1 - h / 2) ≤ c0 x := by
  have h0 : 0 ≤ h := le_trans (abs_nonneg _) hxy
  have hE : Real.exp (|x - y| / 2) ≤ 1 + h :=
    le_trans (Real.exp_le_exp.mpr (by linarith)) (exp_half_le h h0 h1)
  have hcx := Real.cosh_pos (x / 2)
  have hcy := Real.cosh_pos (y / 2)
  have hA : Real.cosh (y / 2) ≤ Real.cosh (x / 2) * Real.exp (|x - y| / 2) := by
    have := cosh_add_le (x / 2) ((y - x) / 2)
    rw [show x / 2 + (y - x) / 2 = y / 2 by ring, abs_div, abs_two, abs_sub_comm] at this
    exact this
  have hB : Real.cosh (x / 2) ≤ Real.cosh (y / 2) * Real.exp (|x - y| / 2) := by
    have := cosh_add_le (y / 2) ((x - y) / 2)
    rw [show y / 2 + (x - y) / 2 = x / 2 by ring, abs_div, abs_two] at this
    exact this
  have hp : (0 : ℝ) < (2 * Real.pi)⁻¹ := by positivity
  have hex := Real.exp_pos (|x - y| / 2)
  have sx := c0_sq x
  have sy := c0_sq y
  have nx := c0_nonneg x
  have ny := c0_nonneg y
  constructor
  · 
    have k1 : c0 x ^ 2 ≤ c0 y ^ 2 * (1 + h) := by
      rw [sx, sy, div_mul_eq_mul_div, div_le_div_iff₀ hcx hcy]
      calc (2 * Real.pi)⁻¹ * Real.cosh (y / 2) ≤ (2 * Real.pi)⁻¹ * (Real.cosh (x / 2) * (1 + h)) := by
            gcongr; exact le_trans hA (by gcongr)
        _ = _ := by ring
    have k2 : c0 y ^ 2 * (1 + h) ≤ (c0 y * (1 + h / 2)) ^ 2 := by
      nlinarith [sq_nonneg (c0 y * h)]
    exact (pow_le_pow_iff_left₀ nx (by positivity) two_ne_zero).mp (le_trans k1 k2)
  · have k1 : c0 y ^ 2 * (1 - h / 2) ≤ c0 x ^ 2 := by
      have hE' : Real.exp (|x - y| / 2) * (1 - h / 2) ≤ 1 := by
        have a1 := Real.add_one_le_exp (-(|x - y| / 2))
        have e : Real.exp (|x - y| / 2) * Real.exp (-(|x - y| / 2)) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      rw [sx, sy, div_mul_eq_mul_div, div_le_div_iff₀ hcy hcx]
      calc (2 * Real.pi)⁻¹ * (1 - h / 2) * Real.cosh (x / 2)
          ≤ (2 * Real.pi)⁻¹ * (1 - h / 2) * (Real.cosh (y / 2) * Real.exp (|x - y| / 2)) := by
            have : 0 ≤ (2 * Real.pi)⁻¹ * (1 - h / 2) := mul_nonneg hp.le (by linarith)
            exact mul_le_mul_of_nonneg_left hB this
        _ = (2 * Real.pi)⁻¹ * Real.cosh (y / 2) * (Real.exp (|x - y| / 2) * (1 - h / 2)) := by ring
        _ ≤ (2 * Real.pi)⁻¹ * Real.cosh (y / 2) * 1 := by gcongr
        _ = _ := by ring
    have k2 : (c0 y * (1 - h / 2)) ^ 2 ≤ c0 y ^ 2 * (1 - h / 2) := by
      have : (1 - h / 2) ^ 2 ≤ 1 - h / 2 := by nlinarith
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left this (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (by nlinarith) nx two_ne_zero).mp (le_trans k2 k1)
lemma exp_half_log (r : ℝ) (hr : 0 < r) : Real.exp (Real.log r / 2) = Real.sqrt r := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr]; ring_nf
lemma c0_log (r s : ℝ) (hr : 0 < r) (hs : 0 < s) :
    c0 (Real.log r - Real.log s) ^ 2 = Real.sqrt r * Real.sqrt s / (Real.pi * (r + s)) := by
  rw [c0_sq, Real.cosh_eq]
  have e1 : Real.exp ((Real.log r - Real.log s) / 2) = Real.sqrt r / Real.sqrt s := by
    rw [sub_div, Real.exp_sub, exp_half_log r hr, exp_half_log s hs]
  have e2 : Real.exp (-((Real.log r - Real.log s) / 2)) = Real.sqrt s / Real.sqrt r := by
    rw [show -((Real.log r - Real.log s) / 2) = Real.log s / 2 - Real.log r / 2 by ring,
      Real.exp_sub, exp_half_log r hr, exp_half_log s hs]
  rw [e1, e2]
  have a := Real.sqrt_pos.mpr hr
  have b := Real.sqrt_pos.mpr hs
  have ar := Real.sq_sqrt hr.le
  have bs := Real.sq_sqrt hs.le
  have hpi := Real.pi_pos
  rw [show r + s = √r ^ 2 + √s ^ 2 by rw [ar, bs]]
  field_simp
noncomputable def tau (r s : ℕ) : ℝ :=
  (Real.sqrt r)⁻¹ * (r : ℝ) ^ (-(1 / 4 : ℝ)) * fR (r + s) * (s : ℝ) ^ (-(1 / 4 : ℝ)) * (Real.sqrt s)⁻¹
lemma quarter_facts (r : ℝ) (hr : 0 < r) :
    0 < r ^ (1 / 4 : ℝ) ∧ r ^ (-(1 / 4 : ℝ)) = (r ^ (1 / 4 : ℝ))⁻¹ ∧
      Real.sqrt r = (r ^ (1 / 4 : ℝ)) ^ 2 ∧ r = (r ^ (1 / 4 : ℝ)) ^ 4 := by
  refine ⟨Real.rpow_pos_of_pos hr _, Real.rpow_neg hr.le _, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
lemma tau_sq (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    0 ≤ tau r s * ((r : ℝ) * s) ∧
    (tau r s * ((r : ℝ) * s)) ^ 2 = Real.pi * ((r + s : ℕ) : ℝ) * fR (r + s) ^ 2 *
      c0 (Real.log r - Real.log s) ^ 2 := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  obtain ⟨ap, an, asq, a4⟩ := quarter_facts (r : ℝ) hr'
  obtain ⟨bp, bn, bsq, b4⟩ := quarter_facts (s : ℝ) hs'
  rw [c0_log _ _ hr' hs']
  unfold tau
  rw [an, bn, asq, bsq]
  set a := (r : ℝ) ^ (1 / 4 : ℝ)
  set b := (s : ℝ) ^ (1 / 4 : ℝ)
  have hf := fR_nonneg (r + s)
  have hpi := Real.pi_pos
  constructor
  · positivity
  · have hk : ((r + s : ℕ) : ℝ) = (r : ℝ) + s := by push_cast; ring
    rw [hk]
    rw [a4, b4] at *
    have : a ^ 4 + b ^ 4 ≠ 0 := by positivity
    field_simp
lemma tau_bounds (r s : ℕ) (hr : 1 ≤ r) (hs : 1 ≤ s) (L : ℝ) (hL : 1 ≤ L) (hLr : L ≤ r) :
    tau r s * ((r : ℝ) * s) ≤ c0 (Real.log r - Real.log s) ∧
      (1 - 1 / L) * c0 (Real.log r - Real.log s) ≤ tau r s * ((r : ℝ) * s) := by
  obtain ⟨hnn, hsq⟩ := tau_sq r s hr hs
  have hk1 : 1 ≤ r + s := by omega
  have up := fR_upper (r + s) hk1
  have lo := fR_lower (r + s)
  have nc := c0_nonneg (Real.log r - Real.log s)
  set c := c0 (Real.log r - Real.log s)
  set k : ℝ := ((r + s : ℕ) : ℝ)
  have hkL : L ≤ k := by
    have h1 : (r : ℝ) ≤ k := by
      simp only [k]; push_cast; linarith [(by positivity : (0:ℝ) ≤ s)]
    linarith
  constructor
  · have : (tau r s * ((r : ℝ) * s)) ^ 2 ≤ c ^ 2 := by
      rw [hsq]; nlinarith [sq_nonneg c]
    exact (pow_le_pow_iff_left₀ hnn nc two_ne_zero).mp this
  · have hL0 : 0 ≤ 1 - 1 / L := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hL
    have hL1 : 1 - 1 / L ≤ 2 * k / (2 * k + 1) := by
      have hk0 : 0 < k := by linarith
      rw [show 2 * k / (2 * k + 1) = 1 - 1 / (2 * k + 1) by field_simp; ring]
      have : 1 / (2 * k + 1) ≤ 1 / L := one_div_le_one_div_of_le (by linarith) (by linarith)
      linarith
    have hsq' : (1 - 1 / L) ^ 2 ≤ 2 * k / (2 * k + 1) := by
      have : (1 - 1 / L) ^ 2 ≤ 1 - 1 / L := by
        have : 1 - 1 / L ≤ 1 := by linarith [(by positivity : (0:ℝ) ≤ 1 / L)]
        nlinarith
      linarith
    have : ((1 - 1 / L) * c) ^ 2 ≤ (tau r s * ((r : ℝ) * s)) ^ 2 := by
      rw [hsq, mul_pow]
      have := mul_le_mul_of_nonneg_right (le_trans hsq' lo) (sq_nonneg c)
      linarith
    exact (pow_le_pow_iff_left₀ (mul_nonneg hL0 nc) hnn two_ne_zero).mp this
noncomputable def qR (R : ℕ) (h : ℝ) (r i : ℕ) : ℝ :=
  if r ∈ block R h i then (Real.sqrt ((r : ℝ) * blockMass R h i))⁻¹ else 0
lemma entry_real (R : ℕ) (h : ℝ) (K : ℕ) (i j : Fin K) :
    blockCompression R h K sqrtSeq i j =
      ((∑ s ∈ blockUnion R h K, ∑ r ∈ blockUnion R h K,
        qR R h r i * ((r : ℝ) ^ (-(1 / 4 : ℝ)) * fR (r + s) * (s : ℝ) ^ (-(1 / 4 : ℝ))) * qR R h s j : ℝ) : ℂ) := by
  have hQ : ∀ (r : blockUnion R h K) (i : Fin K), blockIsometry R h K r i = ((qR R h r i : ℝ) : ℂ) := by
    intro r i; unfold blockIsometry qR; simp only [Matrix.of_apply]; split_ifs <;> simp
  have hW : ∀ r s : blockUnion R h K, weightedHankel (blockUnion R h K) sqrtSeq r s =
      ((((r : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) * fR (r + s) * ((s : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
    intro r s
    simp only [weightedHankel, weightDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, hankelOn,
      Matrix.of_apply, sqrtSeq, fR]
    push_cast; ring
  unfold blockCompression
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hW, hQ]
  push_cast
  rw [← Finset.sum_coe_sort (blockUnion R h K)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_mul, ← Finset.sum_coe_sort (blockUnion R h K)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp [Complex.conj_ofReal]
lemma block_sub (R : ℕ) (h : ℝ) (K : ℕ) (i : ℕ) (hi : i < K) : block R h i ⊆ blockUnion R h K :=
  Finset.subset_biUnion_of_mem (block R h) (Finset.mem_range.mpr hi)
lemma entry_blocks (R : ℕ) (h : ℝ) (K : ℕ) (i j : Fin K) :
    blockCompression R h K sqrtSeq i j =
      ((∑ r ∈ block R h i, ∑ s ∈ block R h j,
        (Real.sqrt ((r : ℝ) * blockMass R h i))⁻¹ *
          ((r : ℝ) ^ (-(1 / 4 : ℝ)) * fR (r + s) * (s : ℝ) ^ (-(1 / 4 : ℝ))) *
          (Real.sqrt ((s : ℝ) * blockMass R h j))⁻¹ : ℝ) : ℂ) := by
  rw [entry_real]
  congr 1
  have hBi := block_sub R h K i i.2
  have hBj := block_sub R h K j j.2
  rw [Finset.sum_comm]
  calc _ = ∑ r ∈ blockUnion R h K, (if r ∈ block R h i then ∑ s ∈ block R h j,
        (Real.sqrt ((r : ℝ) * blockMass R h i))⁻¹ *
          ((r : ℝ) ^ (-(1 / 4 : ℝ)) * fR (r + s) * (s : ℝ) ^ (-(1 / 4 : ℝ))) *
          (Real.sqrt ((s : ℝ) * blockMass R h j))⁻¹ else 0) := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        by_cases hr : r ∈ block R h i
        · simp only [qR, hr, if_true, mul_ite, mul_zero]
          rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBj]
        · simp [qR, hr]
    _ = _ := by rw [Finset.sum_ite_mem, Finset.inter_eq_right.mpr hBi]
lemma mem_block (R : ℕ) (hR : 1 ≤ R) (h : ℝ) (h0 : 0 < h) (i r : ℕ) (hr : r ∈ block R h i) :
    (R : ℝ) ≤ r ∧ 1 ≤ r ∧ Real.log R + i * h ≤ Real.log r ∧ Real.log r < Real.log R + i * h + h := by
  rw [block, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil] at hr
  obtain ⟨h1, h2⟩ := hr
  unfold blockPoint at h1 h2
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hRr : (R : ℝ) ≤ r := by
    refine le_trans ?_ h1
    calc (R : ℝ) = Real.exp (Real.log R) := (Real.exp_log hR').symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [(by positivity : (0:ℝ) ≤ i * h)])
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le hR' hRr
  refine ⟨hRr, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ r := le_trans (by exact_mod_cast hR) hRr
    exact_mod_cast this
  · have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  · have := Real.log_lt_log hr0 h2
    rw [Real.log_exp] at this
    push_cast at this
    linarith
lemma final_arith (X P cy h x Rinv : ℝ) (hcy : 0 ≤ cy) (h0 : 0 < h) (h1 : h ≤ 1) (hx : 0 ≤ x)
    (hR0 : 0 ≤ Rinv) (hR1 : Rinv ≤ 1) (hP0 : 0 ≤ P) (hPu : P ≤ h * (1 + x))
    (hPl : x ≤ 1 → h * (1 - x) ≤ P) (hXu : X ≤ (1 + h / 2) * cy * P)
    (hXl : (1 - Rinv) * (1 - h / 2) * cy * P ≤ X) :
    |X - h * cy| ≤ (2 * x + h + Rinv) * (h * cy) := by
  have hhc : 0 ≤ h * cy := by positivity
  rw [abs_le]
  constructor
  · rcases le_or_gt x 1 with hx1 | hx1
    · have hp := hPl hx1
      have hA : 0 ≤ (1 - Rinv) * (1 - h / 2) * cy := by
        apply mul_nonneg (mul_nonneg (by linarith) (by linarith)) hcy
      have k1 := mul_le_mul_of_nonneg_left hp hA
      have k2 : 1 - Rinv - h / 2 - x ≤ (1 - Rinv) * (1 - h / 2) * (1 - x) := by
        have a1 : 0 ≤ Rinv * (h / 2) := by positivity
        have a2 : 0 ≤ (1 - Rinv) * (1 - h / 2) := mul_nonneg (by linarith) (by linarith)
        have a3 : (1 - Rinv) * (1 - h / 2) ≤ 1 := by nlinarith
        nlinarith
      have k3 := mul_le_mul_of_nonneg_left k2 hhc
      nlinarith
    · have : 0 ≤ X := le_trans (by
        apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) hcy) hP0) hXl
      nlinarith
  · have k1 := mul_le_mul_of_nonneg_left hPu (by positivity : 0 ≤ (1 + h / 2) * cy)
    have k2 : (1 + h / 2) * (1 + x) - 1 ≤ 2 * x + h + Rinv := by nlinarith
    have k3 := mul_le_mul_of_nonneg_left k2 hhc
    nlinarith
lemma sqrt_prod_bounds (wi wj h x : ℝ) (h0 : 0 < h) (hi : |wi / h - 1| ≤ x) (hj : |wj / h - 1| ≤ x)
    (hwi : 0 ≤ wi) (hwj : 0 ≤ wj) :
    Real.sqrt wi * Real.sqrt wj ≤ h * (1 + x) ∧ (x ≤ 1 → h * (1 - x) ≤ Real.sqrt wi * Real.sqrt wj) := by
  rw [abs_le] at hi hj
  obtain ⟨hi1, hi2⟩ := hi
  obtain ⟨hj1, hj2⟩ := hj
  have hiu : wi ≤ h * (1 + x) := by
    have := (div_le_iff₀ h0).mp (by linarith : wi / h ≤ 1 + x); linarith
  have hju : wj ≤ h * (1 + x) := by
    have := (div_le_iff₀ h0).mp (by linarith : wj / h ≤ 1 + x); linarith
  have hil : h * (1 - x) ≤ wi := by
    have := (le_div_iff₀ h0).mp (by linarith : 1 - x ≤ wi / h); linarith
  have hjl : h * (1 - x) ≤ wj := by
    have := (le_div_iff₀ h0).mp (by linarith : 1 - x ≤ wj / h); linarith
  have hP0 : 0 ≤ Real.sqrt wi * Real.sqrt wj := by positivity
  have hsq : (Real.sqrt wi * Real.sqrt wj) ^ 2 = wi * wj := by
    rw [mul_pow, Real.sq_sqrt hwi, Real.sq_sqrt hwj]
  have hx0 : 0 ≤ x := by linarith
  constructor
  · have : (Real.sqrt wi * Real.sqrt wj) ^ 2 ≤ (h * (1 + x)) ^ 2 := by
      rw [hsq, sq]; exact mul_le_mul hiu hju hwj (by positivity)
    exact (pow_le_pow_iff_left₀ hP0 (by positivity) two_ne_zero).mp this
  · intro hx1
    have hl0 : 0 ≤ h * (1 - x) := mul_nonneg h0.le (by linarith)
    have : (h * (1 - x)) ^ 2 ≤ (Real.sqrt wi * Real.sqrt wj) ^ 2 := by
      rw [hsq, sq]; exact mul_le_mul hil hjl hl0 hwi
    exact (pow_le_pow_iff_left₀ hl0 hP0 two_ne_zero).mp this
end C45Aux
open C45Aux in
theorem solution :
    ∃ c : ℝ, 0 < c ∧ ∀ (R : ℕ) (h : ℝ) (K : ℕ), 1 ≤ R → 0 < h → h ≤ 1 → 1 < (R : ℝ) * h →
      ∀ i j : Fin K,
        ‖blockCompression R h K sqrtSeq i j -
            ((h * c0 ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h) : ℝ) : ℂ)‖ ≤
          c * (h + 1 / ((R : ℝ) * h) + 1 / (R : ℝ)) *
            (h * c0 ((((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h)) := by
  obtain ⟨C, hC, hw⟩ := claim_4_4
  refine ⟨2 * C + 1, by linarith, ?_⟩
  intro R h K hR h0 h1 hRh i j
  set y := (((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)) * h with hy
  set cy := c0 y with hcy
  have cy0 : 0 ≤ cy := c0_nonneg y
  set wi := blockMass R h i
  set wj := blockMass R h j
  have hwi : 0 ≤ wi := Finset.sum_nonneg (fun r _ => by positivity)
  have hwj : 0 ≤ wj := Finset.sum_nonneg (fun r _ => by positivity)
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [entry_blocks, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set S := ∑ r ∈ block R h i, ∑ s ∈ block R h j, tau r s with hS
  have hX : (∑ r ∈ block R h i, ∑ s ∈ block R h j,
        (Real.sqrt ((r : ℝ) * wi))⁻¹ *
          ((r : ℝ) ^ (-(1 / 4 : ℝ)) * fR (r + s) * (s : ℝ) ^ (-(1 / 4 : ℝ))) *
          (Real.sqrt ((s : ℝ) * wj))⁻¹) = (Real.sqrt wi * Real.sqrt wj)⁻¹ * S := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), tau]
    simp only [mul_inv]; ring
  rw [hX]
  have hpt : ∀ r ∈ block R h i, ∀ s ∈ block R h j,
      (1 - 1 / (R : ℝ)) * (1 - h / 2) * cy * ((r : ℝ)⁻¹ * (s : ℝ)⁻¹) ≤ tau r s ∧
        tau r s ≤ (1 + h / 2) * cy * ((r : ℝ)⁻¹ * (s : ℝ)⁻¹) := by
    intro r hr s hs
    obtain ⟨hRr, hr1, lr1, lr2⟩ := mem_block R hR h h0 i r hr
    obtain ⟨hRs, hs1, ls1, ls2⟩ := mem_block R hR h h0 j s hs
    have hxy : |(Real.log r - Real.log s) - y| ≤ h := by
      rw [abs_le, hy]; constructor <;> nlinarith
    obtain ⟨c1, c2⟩ := c0_ratio _ _ h hxy h1
    obtain ⟨t1, t2⟩ := tau_bounds r s hr1 hs1 R hR1 hRr
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
    have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
    have hrs : (0 : ℝ) < r * s := mul_pos hr0 hs0
    have e : (r : ℝ)⁻¹ * (s : ℝ)⁻¹ = 1 / (r * s) := by rw [one_div, mul_inv]
    rw [e]
    have hL0 : 0 ≤ 1 - 1 / (R : ℝ) := by
      rw [sub_nonneg, div_le_one hR']; exact hR1
    constructor
    · rw [← mul_div_assoc, mul_one, div_le_iff₀ hrs]
      calc (1 - 1 / (R : ℝ)) * (1 - h / 2) * cy = (1 - 1 / (R : ℝ)) * (cy * (1 - h / 2)) := by ring
        _ ≤ (1 - 1 / (R : ℝ)) * c0 (Real.log r - Real.log s) := mul_le_mul_of_nonneg_left c2 hL0
        _ ≤ _ := t2
    · rw [← mul_div_assoc, mul_one, le_div_iff₀ hrs]
      calc tau r s * (r * s) ≤ c0 (Real.log r - Real.log s) := t1
        _ ≤ cy * (1 + h / 2) := c1
        _ = _ := by ring
  have hsumw : ∑ r ∈ block R h i, ∑ s ∈ block R h j, ((r : ℝ)⁻¹ * (s : ℝ)⁻¹) = wi * wj := by
    simp only [wi, wj, blockMass]; rw [Finset.sum_mul_sum]
  have hSu : S ≤ (1 + h / 2) * cy * (wi * wj) := by
    rw [← hsumw, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun s hs => (hpt r hr s hs).2))
  have hSl : (1 - 1 / (R : ℝ)) * (1 - h / 2) * cy * (wi * wj) ≤ S := by
    rw [← hsumw, Finset.mul_sum]
    exact Finset.sum_le_sum (fun r hr => by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun s hs => (hpt r hr s hs).1))
  set P := Real.sqrt wi * Real.sqrt wj with hP
  have hP0 : 0 ≤ P := by positivity
  have hPw : P⁻¹ * (wi * wj) = P := by
    have : wi * wj = P ^ 2 := by rw [hP, mul_pow, Real.sq_sqrt hwi, Real.sq_sqrt hwj]
    rw [this]
    rcases eq_or_lt_of_le hP0 with h' | h'
    · rw [← h']; simp
    · field_simp
  have hXu : P⁻¹ * S ≤ (1 + h / 2) * cy * P := by
    calc P⁻¹ * S ≤ P⁻¹ * ((1 + h / 2) * cy * (wi * wj)) :=
          mul_le_mul_of_nonneg_left hSu (inv_nonneg.mpr hP0)
      _ = (1 + h / 2) * cy * (P⁻¹ * (wi * wj)) := by ring
      _ = _ := by rw [hPw]
  have hXl : (1 - 1 / (R : ℝ)) * (1 - h / 2) * cy * P ≤ P⁻¹ * S := by
    calc (1 - 1 / (R : ℝ)) * (1 - h / 2) * cy * P
        = (1 - 1 / (R : ℝ)) * (1 - h / 2) * cy * (P⁻¹ * (wi * wj)) := by rw [hPw]
      _ = P⁻¹ * ((1 - 1 / (R : ℝ)) * (1 - h / 2) * cy * (wi * wj)) := by ring
      _ ≤ P⁻¹ * S := mul_le_mul_of_nonneg_left hSl (inv_nonneg.mpr hP0)
  obtain ⟨_, hwi'⟩ := hw R h hR h0 h1 i
  obtain ⟨_, hwj'⟩ := hw R h hR h0 h1 j
  have hx0 : 0 ≤ C / ((R : ℝ) * h) := by positivity
  obtain ⟨hPu, hPl⟩ := sqrt_prod_bounds wi wj h _ h0 hwi' hwj' hwi hwj
  have hRinv0 : 0 ≤ 1 / (R : ℝ) := by positivity
  have hRinv1 : 1 / (R : ℝ) ≤ 1 := by rw [div_le_one hR']; exact hR1
  have key := final_arith (P⁻¹ * S) P cy h (C / ((R : ℝ) * h)) (1 / (R : ℝ)) cy0 h0 h1 hx0
    hRinv0 hRinv1 hP0 hPu hPl hXu hXl
  refine le_trans key ?_
  have hhc : 0 ≤ h * cy := by positivity
  apply mul_le_mul_of_nonneg_right _ hhc
  have e : C / ((R : ℝ) * h) = C * (1 / ((R : ℝ) * h)) := by ring
  have hq : 0 ≤ 1 / ((R : ℝ) * h) := by positivity
  rw [e]
  nlinarith
