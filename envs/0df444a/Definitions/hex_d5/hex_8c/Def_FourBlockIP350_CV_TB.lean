-- Prove2me | Definitions.hex_d5.hex_8c.Def_FourBlockIP350_CV_TB
-- name    : FourBlockIP350_CV_TB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:15:07.348548+00:00
-- url     : https://prove2.me/theorems/d58c035e-5737-4371-a886-fa6447e95c60
-- title:
--   Convic minimization: preservation of the size invariant
-- statement:
--   Preservation of the size invariant $\mathrm{Good}$ along the convic minimization algorithm (VGZC20 with LLL).
--
--   1. In a fat section, the cut counter $k$ is bounded by $\mathrm{cmax}(m, r_0)$.
--   2. $\mathrm{Good}$ is preserved by shallow cuts. In particular $|B_{ij}| \le r_0 2^{k}$, because the column sums of the update matrix are at most 2.
--   3. $\mathrm{Good}$ holds for the children of a thin step. The child radius satisfies $r'\le m^3 2^{m^2} r_0 2^{k} + m + 2$ (Cramer, Hadamard and the LLL defect bound).
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_49.hex_90.Def_FourBlockIP350_CV_G13A
import Definitions.hex_23.hex_26.Def_FourBlockIP350_CV_G13
import Definitions.hex_76.hex_45.Def_FourBlockIP350_CV_LB
import Definitions.hex_57.hex_ec.Def_FourBlockIP350_CV_TA
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem fat_detBi_le {n L : ℕ} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll)
    (hD : DetSpec detL) (S : Sec) (hG : Good n L S) (hm : 0 < S.m)
    (hfat : isThin S (basisH lll S) = false) : |(toMQ S.m S.Bi).det| ≤ 1 := by
  obtain ⟨hH, hHi, hinv, -⟩ := lll_unimod lll detL hL hD S hG.1 hm
  have hBi : IsSqM S.m S.Bi := hG.1.2.2.2.2.2.1
  set H := basisH lll S
  set C := toMQ S.m S.Bi * (toMZ S.m H).map (Int.cast : ℤ → ℚ) with hC
  set σ : ℚ := 1 / ((2 : ℚ) ^ 22 * (S.m : ℚ) ^ 4) with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hent : ∀ i j, |C i j| ≤ σ := by
    intro i j
    have hmem : (tauSq S H).getD j 0 ∈ tauSq S H := by
      rw [List.getD_eq_getElem _ _ (by rw [tauSq_length]; exact j.2)]
      exact List.getElem_mem _
    have h1 := isThin_false S H hfat _ hmem
    rw [tauSq_getD S H hBi hH j] at h1
    have h2 : C i j ^ 2 ≤ ∑ l : Fin S.m, C l j ^ 2 :=
      Finset.single_le_sum (f := fun l => C l j ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ i)
    have h3 : |C i j| ^ 2 ≤ σ ^ 2 := by
      rw [sq_abs]; refine h2.trans (h1.trans (le_of_eq ?_)); unfold sigSq; rw [hσ]; ring
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) hσ0 two_ne_zero).mp h3
  have hdetC : |C.det| ≤ 1 := by
    have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := C) (x := σ) (fun i j => hent i j)
    simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
    refine h.trans ?_
    have hf : ((S.m.factorial : ℕ) : ℚ) ≤ (S.m : ℚ) ^ S.m := by exact_mod_cast Nat.factorial_le_pow S.m
    have hm1 : (1 : ℚ) ≤ S.m := by exact_mod_cast hm
    have hms : (S.m : ℚ) * σ ≤ 1 := by
      rw [hσ, mul_one_div, div_le_one (by positivity)]
      have : (S.m : ℚ) ≤ (S.m : ℚ) ^ 4 := le_self_pow₀ hm1 (by norm_num)
      have : (1 : ℚ) ≤ 2 ^ 22 := by norm_num
      nlinarith
    calc ((S.m.factorial : ℕ) : ℚ) * σ ^ S.m ≤ (S.m : ℚ) ^ S.m * σ ^ S.m :=
          mul_le_mul_of_nonneg_right hf (by positivity)
      _ = ((S.m : ℚ) * σ) ^ S.m := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) hms
  have hdetH : (toMZ S.m H).det * (toMZ S.m (hiOf detL S.m H)).det = 1 := by
    rw [← Matrix.det_mul, hinv, Matrix.det_one]
  have hH1 : (1 : ℚ) ≤ |((toMZ S.m H).det : ℚ)| := by
    have hne : (toMZ S.m H).det ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hdetH; exact zero_ne_one hdetH
    have : (1 : ℤ) ≤ |(toMZ S.m H).det| := Int.one_le_abs hne
    exact_mod_cast this
  have hCdet : C.det = (toMQ S.m S.Bi).det * ((toMZ S.m H).det : ℚ) := by
    rw [hC, Matrix.det_mul]
    congr 1
    have := (Int.castRingHom ℚ).map_det (toMZ S.m H)
    simpa [RingHom.mapMatrix_apply] using this.symm
  rw [hCdet, abs_mul] at hdetC
  have h0 : 0 ≤ |(toMQ S.m S.Bi).det| := abs_nonneg _
  nlinarith
theorem fat_k' {n L : ℕ} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll) (hD : DetSpec detL)
    (S : Sec) (hG : Good n L S) (hm : 0 < S.m) (hfat : isThin S (basisH lll S) = false) :
    S.kc ≤ cmax S.m S.r0 := by
  have hBi := fat_detBi_le lll detL hL hD S hG hm hfat
  have hmul : (toMQ S.m S.B).det * (toMQ S.m S.Bi).det = 1 := by
    rw [← Matrix.det_mul, hG.1.2.2.2.2.2.2, Matrix.det_one]
  have hdet := hG.2.2.2.2.2.1
  have hg0 := gam_pos S.m hm
  have hg1 := gam_le_one S.m hm
  have hB1 : 1 ≤ (S.r0 : ℚ) ^ S.m * gam S.m ^ S.kc := by
    rw [← hdet]
    have h1 : |(toMQ S.m S.B).det| * |(toMQ S.m S.Bi).det| = 1 := by rw [← abs_mul, hmul, abs_one]
    have : 1 ≤ |(toMQ S.m S.B).det| := by nlinarith [abs_nonneg (toMQ S.m S.B).det]
    rwa [abs_of_nonneg (by rw [hdet]; positivity)] at this
  by_contra hlt
  rw [not_le] at hlt
  set t := S.m * S.r0.size
  have hk : 16 * S.m * t ≤ S.kc := by
    unfold cmax at hlt; have : 16 * S.m * t = 16 * S.m ^ 2 * S.r0.size := by ring
    omega
  have hgk : gam S.m ^ S.kc ≤ (1 / 2) ^ t := by
    calc gam S.m ^ S.kc ≤ gam S.m ^ (16 * S.m * t) := pow_le_pow_of_le_one hg0.le hg1 hk
      _ = (gam S.m ^ (16 * S.m)) ^ t := pow_mul _ _ _
      _ ≤ (1 / 2) ^ t := pow_le_pow_left₀ (by positivity) (gam_pow_le_half S.m hm) _
  have hr : (S.r0 : ℚ) ^ S.m < 2 ^ t := by
    have : S.r0 ^ S.m < 2 ^ t := by
      rw [show t = S.r0.size * S.m by ring, pow_mul]
      exact Nat.pow_lt_pow_left (Nat.lt_size_self _) hm.ne'
    exact_mod_cast this
  have : (S.r0 : ℚ) ^ S.m * gam S.m ^ S.kc < 1 := by
    calc (S.r0 : ℚ) ^ S.m * gam S.m ^ S.kc ≤ (S.r0 : ℚ) ^ S.m * (1 / 2) ^ t :=
          mul_le_mul_of_nonneg_left hgk (by positivity)
      _ < 2 ^ t * (1 / 2) ^ t := mul_lt_mul_of_pos_right hr (by positivity)
      _ = 1 := by rw [← mul_pow]; norm_num
  linarith
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem Q_pos (m : ℕ) (q : QV) (hq : q.length = m) (hq0 : ∃ x ∈ q, x ≠ 0) : 0 < sqNormQ q := by
  rw [sqNormQ_eq_sum m q hq]
  obtain ⟨x, hx, hx0⟩ := hq0
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  have h1 : 0 < (q.getD (⟨i, hq ▸ hi⟩ : Fin m) 0) ^ 2 := by
    simp only; rw [List.getD_eq_getElem _ _ hi]; positivity
  exact h1.trans_le (Finset.single_le_sum (f := fun l : Fin m => q.getD l 0 ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
theorem grid_pos (m : ℕ) (hm : 0 < m) : 0 < grid m := by
  unfold grid; have : (0 : ℚ) < m := by exact_mod_cast hm
  positivity
theorem N_le {m : ℕ} (hm : 0 < m) (q : QV) (hq : q.length = m) (hq0 : ∃ x ∈ q, x ≠ 0) :
    ∑ l, ((zC m q l : ℚ)) ^ 2 ≤ 16 * grid m ^ 2 + m / 2 := by
  have hQ := Q_pos m q hq hq0
  have hnu : nuC q ^ 2 * sqNormQ q ≤ 8 := nu_sq_le _ hQ
  calc ∑ l, ((zC m q l : ℚ)) ^ 2 ≤ ∑ l : Fin m, (2 * (grid m * nuC q * q.getD l 0) ^ 2 + 1 / 2) :=
        Finset.sum_le_sum (fun l _ => rnd_sq_le _)
    _ = 2 * grid m ^ 2 * (nuC q ^ 2 * sqNormQ q) + m / 2 := by
        rw [Finset.sum_add_distrib, sqNormQ_eq_sum m q hq, Finset.mul_sum, Finset.mul_sum]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        congr 1
        · exact Finset.sum_congr rfl (fun l _ => by ring)
        · ring
    _ ≤ 2 * grid m ^ 2 * 8 + m / 2 := by gcongr
    _ = 16 * grid m ^ 2 + m / 2 := by ring
theorem Nn_le {m : ℕ} (hm : 0 < m) (q : QV) (hq : q.length = m) (hq0 : ∃ x ∈ q, x ≠ 0) :
    Nn (zC m q) ≤ 2 ^ 21 * m ^ 4 := by
  unfold Nn
  have h1 : 1 ≤ 2 ^ 21 * m ^ 4 := Nat.one_le_iff_ne_zero.mpr (by positivity)
  refine max_le ?_ h1
  have h := N_le hm q hq hq0
  rw [← Nn_cast] at h
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have : ((∑ l, (zC m q l).natAbs ^ 2 : ℕ) : ℚ) ≤ ((2 ^ 21 * m ^ 4 : ℕ) : ℚ) := by
    refine h.trans ?_
    unfold grid; push_cast
    have : (m : ℚ) ≤ m ^ 4 := le_self_pow₀ hm1 (by norm_num)
    nlinarith
  exact_mod_cast this
theorem np2_le {m : ℕ} (hm : 0 < m) (q : QV) (hq : q.length = m) (hq0 : ∃ x ∈ q, x ≠ 0) :
    sqNormQ (ptC m q) ≤ 17 := by
  rw [np2_eq q hq, div_le_iff₀ (by have := grid_pos m hm; positivity)]
  refine (N_le hm q hq hq0).trans ?_
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  unfold grid
  have : (m : ℚ) ≤ m ^ 4 := le_self_pow₀ hm1 (by norm_num)
  nlinarith
theorem sum_abs_pt_le {m : ℕ} (hm : 0 < m) (q : QV) (hq : q.length = m) (hq0 : ∃ x ∈ q, x ≠ 0) :
    ∑ l : Fin m, |(ptC m q).getD l 0| ≤ ((m : ℚ) + 17) / 2 := by
  have hn := np2_le hm q hq hq0
  rw [sqNormQ_eq_sum m _ (ptC_len q hq)] at hn
  calc ∑ l : Fin m, |(ptC m q).getD l 0| ≤ ∑ l : Fin m, (1 + (ptC m q).getD l 0 ^ 2) / 2 := by
        refine Finset.sum_le_sum (fun l _ => ?_)
        nlinarith [sq_nonneg (|(ptC m q).getD l 0| - 1), sq_abs ((ptC m q).getD l 0)]
    _ = ((m : ℚ) + ∑ l : Fin m, (ptC m q).getD l 0 ^ 2) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib]; simp
    _ ≤ ((m : ℚ) + 17) / 2 := by linarith
theorem sC_cases (m : ℕ) (q : QV) : sC m q = 1 ∨ sC m q = 2 ∨ sC m q = 3 := by
  unfold sC; split_ifs <;> simp
theorem IM_shift (m : ℕ) (hm : 0 < m) (q : QV) :
    IM (2 * dlt m / sC m q / grid m) (12288 * m ^ 3) := by
  have : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  rcases sC_cases m q with h | h | h <;> rw [h]
  · exact ⟨6, by unfold dlt grid; push_cast; field_simp; ring⟩
  · exact ⟨3, by unfold dlt grid; push_cast; field_simp; ring⟩
  · exact ⟨2, by unfold dlt grid; push_cast; field_simp; ring⟩
theorem t_le (m : ℕ) (hm : 0 < m) (q : QV) :
    0 ≤ 2 * dlt m / sC m q ∧ 2 * dlt m / sC m q ≤ 1 / (8 * m) := by
  have : (0 : ℚ) < m := by exact_mod_cast hm
  have hs : 1 ≤ sC m q := by rcases sC_cases m q with h | h | h <;> rw [h] <;> norm_num
  have e : 2 * dlt m / sC m q = 1 / (8 * m * sC m q) := by
    unfold dlt; field_simp; ring
  rw [e]
  refine ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by nlinarith)⟩
theorem Dc_pos (m N : ℕ) (hm : 0 < m) (hN : 0 < N) : 0 < Dc m N := by
  unfold Dc; have : 0 < 16 * m - 1 := by omega
  positivity
theorem Nn_pos {m : ℕ} (z : Fin m → ℤ) : 0 < Nn z := by unfold Nn; omega
theorem denB_succ (m k : ℕ) : denB m (k + 1) = denB m k * 2 ^ (40 + 10 * m.size) := by
  unfold denB; rw [mul_add, mul_one, pow_add]
theorem cut_c_entry (S : Sec) (q : QV) (hq : q.length = S.m) (hB : IsSqM S.m S.B) (i : Fin S.m) :
    (cutUpd S q).c.getD i 0 = S.c.getD i 0 -
      2 * dlt S.m / sC S.m q * ∑ l : Fin S.m, toMQ S.m S.B i l * ((zC S.m q l : ℚ) / grid S.m) := by
  rw [cut_c]
  have hmv : (mvQ S.B (ptC S.m q)).length = S.m := by rw [mvQ_length, hB.1]
  unfold vsubQ
  rw [getD_zipWith_lt _ _ _ _ _ (by exact i.2) (by simp [smulQ, hmv])]
  unfold smulQ
  rw [getD_map_lt _ _ 0 _ _ (by rw [hmv]; exact i.2), mvQ_entry S.m _ _ hB (ptC_len q hq)]
  congr 2
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [ptC_entry q hq]
theorem cutB_abs_le {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin m) ℚ) (z : Fin m → ℤ) (Y : ℚ)
    (hY : ∀ i l, |B i l| ≤ Y) (i j : Fin m) : |(B * MtM z) i j| ≤ 2 * Y := by
  rw [Matrix.mul_apply]
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY i i)
  calc |∑ l, B i l * MtM z l j| ≤ ∑ l, |B i l * MtM z l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, Y * |MtM z l j| := Finset.sum_le_sum (fun l _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hY i l) (abs_nonneg _))
    _ = Y * ∑ l, |MtM z l j| := (Finset.mul_sum _ _ _).symm
    _ ≤ Y * 2 := mul_le_mul_of_nonneg_left (col_sum_Mt hm z j) hY0
    _ = 2 * Y := by ring
theorem cutBi_abs_le {m : ℕ} (hm : 0 < m) (Bi : Matrix (Fin m) (Fin m) ℚ) (z : Fin m → ℤ) (Y : ℚ)
    (hY : ∀ l j, |Bi l j| ≤ Y) (i j : Fin m) : |(MtiM z * Bi) i j| ≤ 2 * Y := by
  rw [Matrix.mul_apply]
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans (hY i i)
  calc |∑ l, MtiM z i l * Bi l j| ≤ ∑ l, |MtiM z i l * Bi l j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l, |MtiM z i l| * Y := Finset.sum_le_sum (fun l _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY l j) (abs_nonneg _))
    _ = (∑ l, |MtiM z i l|) * Y := (Finset.sum_mul _ _ _).symm
    _ ≤ 2 * Y := mul_le_mul_of_nonneg_right (row_sum_Mti hm z i) hY0
theorem cut_Bmat (S : Sec) (q : QV) (hq : q.length = S.m) (hm : 0 < S.m) (hB : IsSqM S.m S.B) :
    toMQ S.m (cutUpd S q).B = toMQ S.m S.B * MtM (zC S.m q) := by
  rw [cut_B, toMQ_mmQ S.m S.B (MtC S.m q) hB.1 (fun i hi => hB.2 _ (getD_lt_mem _ _ _ (by rw [hB.1]; exact hi)))
    (addM_len q hq _ _), toMQ_MtC q hq hm]
theorem cut_Bimat (S : Sec) (q : QV) (hq : q.length = S.m) (hm : 0 < S.m) (hBi : IsSqM S.m S.Bi) :
    toMQ S.m (cutUpd S q).Bi = MtiM (zC S.m q) * toMQ S.m S.Bi := by
  rw [cut_Bi, toMQ_mmQ S.m (MtiC S.m q) S.Bi (addM_len q hq _ _) (fun i hi => addM_row_len q hq _ _ i hi) hBi.1,
    toMQ_MtiC q hq hm]
theorem cut_B_bound {n : ℕ} (S : Sec) (q : QV) (hWF : WF n S) (hm : 0 < S.m)
    (hq : q.length = S.m) (hq0 : ∃ x ∈ q, x ≠ 0)
    (hY : ∀ r ∈ S.B, ∀ x ∈ r, |x| ≤ (S.r0 : ℚ) * 2 ^ S.kc) :
    ∀ r ∈ (cutUpd S q).B, ∀ x ∈ r, |x| ≤ ((cutUpd S q).r0 : ℚ) * 2 ^ (cutUpd S q).kc := by
  obtain ⟨hWF', hm', -, -⟩ := cut_contain S q hWF hm hq hq0
  have hBsq : IsSqM S.m S.B := hWF.2.2.2.2.1
  have hBsq' : IsSqM S.m (cutUpd S q).B := hm' ▸ hWF'.2.2.2.2.1
  have hB := (sq_forall_iff S.m S.B hBsq _).mp hY
  refine (sq_forall_iff S.m _ hBsq' _).mpr (fun i j => ?_)
  rw [cut_Bmat S q hq hm hBsq, cut_r0, cut_kc]
  refine (cutB_abs_le hm _ _ _ hB i j).trans (le_of_eq ?_)
  rw [pow_succ]; ring
theorem good_cut' {n L : ℕ} (S : Sec) (q : QV) (hG : Good n L S) (hm : 0 < S.m)
    (hq : q.length = S.m) (hq0 : ∃ x ∈ q, x ≠ 0) (hk : S.kc ≤ cmax S.m S.r0) :
    Good n L (cutUpd S q) := by
  obtain ⟨hWF, hr1, hr2, -, -, hdet, hX0, hMc, ⟨DB, hDB0, hDBle, hBent, hcent⟩,
    ⟨DBi, hDBi0, hDBile, hBient⟩, hBr⟩ := hG
  have hBr' := cut_B_bound S q hWF hm hq hq0 hBr
  obtain ⟨hWF', hm', hdet', -⟩ := cut_contain S q hWF hm hq hq0
  have hBsq : IsSqM S.m S.B := hWF.2.2.2.2.1
  have hBisq : IsSqM S.m S.Bi := hWF.2.2.2.2.2.1
  have hBsq' : IsSqM S.m (cutUpd S q).B := hm' ▸ hWF'.2.2.2.2.1
  have hBisq' : IsSqM S.m (cutUpd S q).Bi := hm' ▸ hWF'.2.2.2.2.2.1
  have hB := (sq_forall_iff S.m S.B hBsq _).mp hBent
  have hBi := (sq_forall_iff S.m S.Bi hBisq _).mp hBient
  have hc := (vec_forall_iff S.m S.c rfl _).mp hcent
  have hDc := Dc_le S.m (Nn (zC S.m q)) hm (Nn_le hm q hq hq0)
  have hDc0 := Dc_pos S.m _ hm (Nn_pos (zC S.m q))
  set D := Dc S.m (Nn (zC S.m q)) with hDdef
  set z := zC S.m q with hz
  set X : ℚ := 2 ^ (levA n L S.m + S.kc) with hX
  have hX0' : 0 ≤ X := by positivity
  have hBmat := cut_Bmat S q hq hm hBsq
  have hBimat := cut_Bimat S q hq hm hBisq
  unfold Good
  rw [hm', cut_r0, cut_kc, cut_X0, cut_Mc]
  refine ⟨hWF', hr1, hr2, fun h => absurd h hm.ne', by omega, ?_, hX0, hMc,
    ⟨DB * D, by positivity, ?_, ?_, ?_⟩, ⟨DBi * D, by positivity, ?_, ?_⟩, ?_⟩
  · rw [hdet', hdet]; ring
  · rw [denB_succ]; exact Nat.mul_le_mul hDBle hDc
  · refine (sq_forall_iff S.m _ hBsq' _).mpr (fun i j => ⟨?_, ?_⟩)
    · rw [den_dvd_iff_IM _ _ (by positivity), hBmat, Matrix.mul_apply]
      refine IM_sum _ _ _ (fun l _ => IM_mul ?_ (IM_MtM hm z l j))
      exact (den_dvd_iff_IM _ _ hDB0).mp (hB i l).1
    · rw [hBmat]
      refine (cutB_abs_le hm _ z X (fun i l => (hB i l).2) i j).trans (le_of_eq ?_)
      rw [hX, ← add_assoc, pow_succ]; ring
  · refine (vec_forall_iff S.m _ hm' _).mpr (fun i => ⟨?_, ?_⟩)
    · rw [den_dvd_iff_IM _ _ (by positivity), cut_c_entry S q hq hBsq i]
      apply IM_sub
      · exact IM_dvd ((den_dvd_iff_IM _ _ (by positivity)).mp (hc i).1)
          (Nat.mul_dvd_mul_left _ (Dvd.intro _ rfl))
      · have e : 2 * dlt S.m / sC S.m q * ∑ l : Fin S.m, toMQ S.m S.B i l * ((z l : ℚ) / grid S.m)
            = (∑ l : Fin S.m, toMQ S.m S.B i l * (z l : ℚ)) * (2 * dlt S.m / sC S.m q / grid S.m) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          field_simp
        rw [e]
        refine IM_dvd (IM_mul (D := DB * 1) ?_ (IM_shift S.m hm q)) ?_
        · refine IM_sum _ _ _ (fun l _ => IM_mul ?_ (IM_int _ 1))
          exact (den_dvd_iff_IM _ _ hDB0).mp (hB i l).1
        · exact ⟨D, by ring⟩
    · rw [cut_c_entry S q hq hBsq i]
      have ht := t_le S.m hm q
      have hpt := sum_abs_pt_le hm q hq hq0
      have hm1 : (1 : ℚ) ≤ S.m := by exact_mod_cast hm
      have hsh : |2 * dlt S.m / sC S.m q * ∑ l : Fin S.m, toMQ S.m S.B i l * ((z l : ℚ) / grid S.m)|
          ≤ 2 * X := by
        rw [abs_mul, abs_of_nonneg ht.1]
        have h1 : |∑ l : Fin S.m, toMQ S.m S.B i l * ((z l : ℚ) / grid S.m)| ≤
            X * (((S.m : ℚ) + 17) / 2) := by
          calc _ ≤ ∑ l : Fin S.m, |toMQ S.m S.B i l * ((z l : ℚ) / grid S.m)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ l : Fin S.m, X * |(ptC S.m q).getD l 0| := Finset.sum_le_sum (fun l _ => by
                rw [abs_mul, ptC_entry q hq]
                exact mul_le_mul_of_nonneg_right (hB i l).2 (abs_nonneg _))
            _ = X * ∑ l : Fin S.m, |(ptC S.m q).getD l 0| := (Finset.mul_sum _ _ _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left hpt hX0'
        calc 2 * dlt S.m / sC S.m q * |∑ l : Fin S.m, toMQ S.m S.B i l * ((z l : ℚ) / grid S.m)|
            ≤ 1 / (8 * S.m) * (X * (((S.m : ℚ) + 17) / 2)) :=
              mul_le_mul ht.2 h1 (abs_nonneg _) (by positivity)
          _ ≤ 2 * X := by
              rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
              nlinarith
      have hci := (hc i).2
      have e2 : (2 : ℚ) ^ (levA n L S.m + (S.kc + 1) + 1) = 4 * X := by
        rw [hX, show levA n L S.m + (S.kc + 1) + 1 = levA n L S.m + S.kc + 2 by ring, pow_add]
        ring
      have e1 : (2 : ℚ) ^ (levA n L S.m + S.kc + 1) = 2 * X := by rw [hX, pow_succ]; ring
      rw [e2]; rw [e1] at hci
      calc |S.c.getD i 0 - _| ≤ |S.c.getD i 0| + |_| := abs_sub _ _
        _ ≤ 2 * X + 2 * X := add_le_add hci hsh
        _ = 4 * X := by ring
  · rw [denB_succ, ← mul_assoc]; exact Nat.mul_le_mul hDBile hDc
  · refine (sq_forall_iff S.m _ hBisq' _).mpr (fun i j => ⟨?_, ?_⟩)
    · rw [den_dvd_iff_IM _ _ (by positivity), hBimat, Matrix.mul_apply]
      refine IM_sum _ _ _ (fun l _ => ?_)
      rw [mul_comm DBi D]
      exact IM_mul (IM_MtiM hm z i l) ((den_dvd_iff_IM _ _ hDBi0).mp (hBi l j).1)
    · rw [hBimat]
      refine (cutBi_abs_le hm _ z _ (fun l j => (hBi l j).2) i j).trans (le_of_eq ?_)
      rw [pow_succ]; ring
  · rw [cut_r0, cut_kc] at hBr'; exact hBr'
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
def Kx (m a : ℕ) : ℕ := 16 * m ^ 2 * (a + 1) + 1
def Zx (m a : ℕ) : ℕ := 3 * m ^ 2 + 3 * Kx m a + m * (a + Kx m a) + 3 * m + 2 * a + 2
theorem Zx_fin (m n a : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) (ha : 1 ≤ a) :
    10 * Zx m a + 4 ≤ 2 ^ 20 * (n + 1) ^ 4 * a := by
  unfold Zx Kx
  have h1 : 1 ≤ m ^ 2 := Nat.one_le_pow _ _ hm
  have h2 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right hm (by norm_num)
  have h3 : m ≤ m ^ 2 := by nlinarith
  have hK : 16 * m ^ 2 * (a + 1) + 1 ≤ 33 * (m ^ 2 * a) := by nlinarith
  have hmK : m * (a + (16 * m ^ 2 * (a + 1) + 1)) ≤ 34 * (m ^ 3 * a) := by
    have : m * (16 * m ^ 2 * (a + 1) + 1) ≤ m * (33 * (m ^ 2 * a)) := Nat.mul_le_mul_left _ hK
    have e : m * (33 * (m ^ 2 * a)) = 33 * (m ^ 3 * a) := by ring
    have : m * a ≤ m ^ 3 * a := Nat.mul_le_mul_right _ (h3.trans h2)
    nlinarith
  have hma : m ^ 2 * a ≤ m ^ 3 * a := Nat.mul_le_mul_right _ h2
  have h4 : 1 ≤ m ^ 3 * a := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h5 : a ≤ m ^ 3 * a := Nat.le_mul_of_pos_left _ (by positivity)
  have h6 : m ^ 2 ≤ m ^ 3 * a := h2.trans (Nat.le_mul_of_pos_right _ ha)
  have h7 : m ≤ m ^ 3 * a := (h3.trans h2).trans (Nat.le_mul_of_pos_right _ ha)
  have hn4 : m ^ 3 ≤ (n + 1) ^ 4 := by
    calc m ^ 3 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h8 : m ^ 3 * a ≤ (n + 1) ^ 4 * a := Nat.mul_le_mul_right _ hn4
  have : 10 * (3 * m ^ 2 + 3 * (16 * m ^ 2 * (a + 1) + 1) + m * (a + (16 * m ^ 2 * (a + 1) + 1)) +
      3 * m + 2 * a + 2) + 4 ≤ 2048 * (m ^ 3 * a) := by nlinarith
  calc _ ≤ 2048 * (m ^ 3 * a) := this
    _ ≤ 2048 * ((n + 1) ^ 4 * a) := Nat.mul_le_mul_left _ h8
    _ ≤ 2 ^ 20 * ((n + 1) ^ 4 * a) := Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring
theorem levA_pred (n L m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n) :
    levA n L (m - 1) = 2 ^ 20 * (n + 1) ^ 4 * levA n L m := by
  unfold levA
  rw [show n - (m - 1) = (n - m) + 1 by omega, pow_succ]; ring
theorem abs_le_of_sq_le_two_pow (x : ℚ) (e : ℕ) (h : x ^ 2 ≤ 2 ^ (2 * e)) : |x| ≤ 2 ^ e := by
  have h' : |x| ^ 2 ≤ (2 ^ e) ^ 2 := by rw [sq_abs, ← pow_mul, mul_comm]; exact h
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp h'
theorem natcast_le_two_pow (m : ℕ) : (m : ℚ) ≤ 2 ^ m := by
  exact_mod_cast Nat.lt_two_pow_self.le
theorem good_mat_bounds {n L : ℕ} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll)
    (hD : DetSpec detL) (S : Sec) (hG : Good n L S) (hm : 0 < S.m) :
    (∀ i j, |((toMZ S.m (hiOf detL S.m (basisH lll S))).map (Int.cast : ℤ → ℚ) *
        toMQ S.m S.B) i j| ≤ 2 ^ (S.m ^ 2) * S.m * ((S.r0 : ℚ) * 2 ^ S.kc)) ∧
    (∀ i j, |((toMZ S.m (hiOf detL S.m (basisH lll S)) i j : ℤ) : ℚ)| ≤
        2 ^ Zx S.m (levA n L S.m)) ∧
    (∀ i j, |((toMZ S.m (basisH lll S) i j : ℤ) : ℚ)| ≤ 2 ^ Zx S.m (levA n L S.m)) := by
  obtain ⟨hWF, hr1, hr2, -, hk1, hdet, -, -, -, ⟨DBi, -, -, hBient⟩, hBr⟩ := hG
  obtain ⟨hH, hHi, hinv, -⟩ := lll_unimod lll detL hL hD S hWF hm
  have hdef0 := tau_defect lll detL hL hD S hWF hm
  set H := basisH lll S
  set Hi := hiOf detL S.m H
  set m := S.m with hmdef
  set a := levA n L S.m
  set k := S.kc
  set Bm := toMQ m S.B
  set Bim := toMQ m S.Bi
  set Hm := toMZ m H
  set Him := toMZ m Hi
  have hBsq : IsSqM m S.B := hWF.2.2.2.2.1
  have hBisq : IsSqM m S.Bi := hWF.2.2.2.2.2.1
  have hBBi : Bm * Bim = 1 := hWF.2.2.2.2.2.2
  set Y : ℚ := (S.r0 : ℚ) * 2 ^ k with hYdef
  have hY : ∀ i j, |Bm i j| ≤ Y := (sq_forall_iff m S.B hBsq _).mp hBr
  have hBi : ∀ i j, |Bim i j| ≤ 2 ^ k := fun i j =>
    ((sq_forall_iff m S.Bi hBisq (fun x => x.den ∣ DBi ∧ |x| ≤ 2 ^ k)).mp hBient i j).2
  have hdef : ∏ j, cs (Bim * Hm.map (Int.cast : ℤ → ℚ)) j ≤ 2 ^ (2 * m ^ 2) * Bim.det ^ 2 := by
    rw [← tau_prod S H hBisq hH]; exact hdef0
  have hm1 : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hY0 : 0 ≤ Y := by positivity
  have hr0s : S.r0.size ≤ a + 1 := size_add_one_le_of_le_two_pow _ _ hr2
  have hkK : k ≤ Kx m a := by
    unfold Kx
    have : 16 * m ^ 2 * S.r0.size ≤ 16 * m ^ 2 * (a + 1) := Nat.mul_le_mul_left _ hr0s
    unfold cmax at hk1; omega
  have hYe : Y ≤ 2 ^ (a + Kx m a) := by
    rw [hYdef, pow_add]
    exact mul_le_mul (by exact_mod_cast hr2) (pow_le_pow_right₀ (by norm_num) hkK)
      (by positivity) (by positivity)
  have hYm : Y ^ 2 * m ≤ 2 ^ (2 * (a + Kx m a) + m) := by
    rw [pow_add, pow_mul']
    exact mul_le_mul (pow_le_pow_left₀ hY0 hYe 2) (natcast_le_two_pow m) (by positivity)
      (by positivity)
  have hX := X_sq_le Bm Bim Hm Him hBBi hinv Y hY hdef
  have hX1 : ∀ i j, |(Him.map (Int.cast : ℤ → ℚ) * Bm) i j| ≤ 2 ^ (m ^ 2) * m * Y := by
    intro i j
    have h := hX i j
    have hmm : (m : ℚ) ≤ (m : ℚ) ^ 2 := by nlinarith
    have : (2 : ℚ) ^ (2 * m ^ 2) * (Y ^ 2 * m) ≤ (2 ^ (m ^ 2) * m * Y) ^ 2 := by
      rw [show (2 ^ (m ^ 2) * (m : ℚ) * Y) ^ 2 = 2 ^ (2 * m ^ 2) * (Y ^ 2 * m ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmm (sq_nonneg _)) (by positivity)
    have h2 := h.trans this
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by positivity) two_ne_zero).mp
      (by rw [sq_abs]; exact h2)
  refine ⟨hX1, ?_, ?_⟩
  · 
    intro i j
    set X := Him.map (Int.cast : ℤ → ℚ) * Bm
    have hHiX : Him.map (Int.cast : ℤ → ℚ) = X * Bim := by
      simp only [X]; rw [Matrix.mul_assoc, hBBi, Matrix.mul_one]
    have e : ((Him i j : ℤ) : ℚ) = (X * Bim) i j := by rw [← hHiX]; rfl
    rw [e, Matrix.mul_apply]
    have hXe : ∀ i l, |X i l| ≤ 2 ^ (m ^ 2) * 2 ^ m * 2 ^ (a + Kx m a) := fun i l =>
      (hX1 i l).trans (mul_le_mul (mul_le_mul_of_nonneg_left (natcast_le_two_pow m) (by positivity))
        hYe hY0 (by positivity))
    calc |∑ l, X i l * Bim l j| ≤ ∑ l, |X i l * Bim l j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin m, (2 ^ (m ^ 2) * 2 ^ m * 2 ^ (a + Kx m a)) * 2 ^ Kx m a :=
          Finset.sum_le_sum (fun l _ => by
            rw [abs_mul]
            exact mul_le_mul (hXe i l) ((hBi l j).trans (pow_le_pow_right₀ (by norm_num) hkK))
              (abs_nonneg _) (by positivity))
      _ = m * (2 ^ (m ^ 2) * 2 ^ m * 2 ^ (a + Kx m a) * 2 ^ Kx m a) := by simp
      _ ≤ 2 ^ m * (2 ^ (m ^ 2) * 2 ^ m * 2 ^ (a + Kx m a) * 2 ^ Kx m a) :=
          mul_le_mul_of_nonneg_right (natcast_le_two_pow m) (by positivity)
      _ = 2 ^ (m + m ^ 2 + m + (a + Kx m a) + Kx m a) := by simp only [pow_add]; ring
      _ ≤ 2 ^ Zx m a := pow_le_pow_right₀ (by norm_num) (by unfold Zx; nlinarith)
  · 
    intro kk i
    have h1 := Hcol_sq_le Bm Bim Hm hBBi Y hY kk i
    have h2 := tau_upper Bm Bim Hm Him hBBi hinv Y hY hdef i
    have hdB : Bim.det ^ 2 ≤ 4 ^ k := by
      have hmul : Bm.det * Bim.det = 1 := by rw [← Matrix.det_mul, hBBi, Matrix.det_one]
      have hBd : (1 / 2 : ℚ) ^ k ≤ Bm.det := by
        rw [hdet]
        calc (1 / 2 : ℚ) ^ k = 1 * (1 / 2) ^ k := by ring
          _ ≤ (S.r0 : ℚ) ^ S.m * gam S.m ^ S.kc :=
            mul_le_mul (one_le_pow₀ (by exact_mod_cast hr1))
              (pow_le_pow_left₀ (by norm_num) (gam_ge_half S.m hm) _) (by positivity) (by positivity)
      have hpos : (0 : ℚ) < (1 / 2) ^ k := by positivity
      have hBd2 : ((1 / 2 : ℚ) ^ k) ^ 2 ≤ Bm.det ^ 2 := pow_le_pow_left₀ hpos.le hBd 2
      have e1 : Bm.det ^ 2 * Bim.det ^ 2 = 1 := by rw [← mul_pow, hmul, one_pow]
      have e2 : ((1 / 2 : ℚ) ^ k) ^ 2 * 4 ^ k = 1 := by
        rw [← pow_mul, mul_comm k 2, pow_mul, ← mul_pow]; norm_num
      have h3 : ((1 / 2 : ℚ) ^ k) ^ 2 * Bim.det ^ 2 ≤ 1 := by
        exact (mul_le_mul_of_nonneg_right hBd2 (sq_nonneg _)).trans (le_of_eq e1)
      calc Bim.det ^ 2 = (((1 / 2 : ℚ) ^ k) ^ 2 * 4 ^ k) * Bim.det ^ 2 := by rw [e2, one_mul]
        _ = 4 ^ k * (((1 / 2 : ℚ) ^ k) ^ 2 * Bim.det ^ 2) := by ring
        _ ≤ 4 ^ k * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 4 ^ k := mul_one _
    have hfin : ((Hm kk i : ℤ) : ℚ) ^ 2 ≤ 2 ^ (2 * Zx m a) := by
      calc ((Hm kk i : ℤ) : ℚ) ^ 2 ≤ Y ^ 2 * m * cs (Bim * Hm.map (Int.cast : ℤ → ℚ)) i := h1
        _ ≤ Y ^ 2 * m * (2 ^ (2 * m ^ 2) * Bim.det ^ 2 * (Y ^ 2 * m) ^ (m - 1)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 ^ (2 * m ^ 2) * Bim.det ^ 2 * (Y ^ 2 * m) ^ m := by
            have e : (Y ^ 2 * (m : ℚ)) ^ m = (Y ^ 2 * m) ^ (m - 1) * (Y ^ 2 * m) := by
              rw [← pow_succ, Nat.sub_add_cancel hm]
            rw [e]; ring
        _ ≤ 2 ^ (2 * m ^ 2) * 4 ^ Kx m a * (2 ^ (2 * (a + Kx m a) + m)) ^ m := by
            gcongr
            · exact hdB.trans (pow_le_pow_right₀ (by norm_num) hkK)
        _ = 2 ^ (2 * m ^ 2 + 2 * Kx m a + (2 * (a + Kx m a) + m) * m) := by
            rw [show (4 : ℚ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
        _ ≤ 2 ^ (2 * Zx m a) := pow_le_pow_right₀ (by norm_num) (by unfold Zx; nlinarith)
    exact abs_le_of_sq_le_two_pow _ _ hfin
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem sqNormQ_nonneg : ∀ v : QV, 0 ≤ sqNormQ v
  | [] => by simp [sqNormQ, dotQ]
  | x :: v => by
    have := sqNormQ_nonneg v
    have e : sqNormQ (x :: v) = x * x + sqNormQ v := by simp [sqNormQ, dotQ]
    rw [e]; nlinarith [mul_self_nonneg x]
theorem sumAbsQ_nonneg (l : QV) : 0 ≤ sumAbsQ l := by
  unfold sumAbsQ
  exact List.sum_nonneg (fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; exact abs_nonneg y)
theorem eraseAt_length_le {α : Type} (l : List α) (i : ℕ) : (eraseAt l i).length ≤ l.length := by
  unfold eraseAt; simp; omega
theorem two_pow_mul_le (x y : ℚ) (e f : ℕ) (hx : |x| ≤ 2 ^ e) (hy : |y| ≤ 2 ^ f) :
    |x * y| ≤ 2 ^ (e + f) := by
  rw [abs_mul, pow_add]; exact mul_le_mul hx hy (abs_nonneg _) (by positivity)
theorem rN_le (S : Sec) (Hi : ZM) (i0 : ℕ) (hHi : IsSqM S.m Hi) (hB : IsSqM S.m S.B) (Λ : ℚ)
    (hΛ0 : 0 ≤ Λ)
    (hX : ∀ i j, |((toMZ S.m Hi).map (Int.cast : ℤ → ℚ) * toMQ S.m S.B) i j| ≤ Λ) :
    (rNof S Hi i0 : ℚ) ≤ (S.m : ℚ) ^ 2 * Λ + S.m + 2 := by
  set A := mmQ S.m (castM Hi) S.B
  have hAsq : IsSqM S.m A := isSq_mm _ _ _ (by rw [castM_len, hHi.1])
  have hAe : ∀ r ∈ A, ∀ x ∈ r, |x| ≤ Λ := (sq_forall_iff _ _ hAsq (fun x => |x| ≤ Λ)).mpr
    (fun i j => by rw [toMQ_mm_castM _ _ _ hHi hB.1]; exact hX i j)
  set l := (eraseAt A i0).flatten
  have hle : ∀ x ∈ l, |x| ≤ Λ := by
    intro x hx
    obtain ⟨r, hr, hxr⟩ := List.mem_flatten.mp hx
    exact hAe r (mem_eraseAt hr) x hxr
  have hlen : l.length ≤ S.m * S.m := by
    simp only [l, List.length_flatten]
    have h1 : ∀ x ∈ (eraseAt A i0).map List.length, x ≤ S.m := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact le_of_eq (hAsq.2 r (mem_eraseAt hr))
    have h2 := List.sum_le_card_nsmul _ _ h1
    rw [List.length_map, smul_eq_mul] at h2
    have h3 := eraseAt_length_le A i0
    rw [hAsq.1] at h3
    exact h2.trans (Nat.mul_le_mul_right _ h3)
  have hs := sumAbsQ_le Λ l hle
  have hs0 := sumAbsQ_nonneg l
  have hceil : ((⌈sumAbsQ l⌉.toNat : ℕ) : ℚ) ≤ sumAbsQ l + 1 := by
    have h0 : 0 ≤ ⌈sumAbsQ l⌉ := Int.ceil_nonneg hs0
    have : ((⌈sumAbsQ l⌉.toNat : ℕ) : ℤ) = ⌈sumAbsQ l⌉ := Int.toNat_of_nonneg h0
    have h1 : ((⌈sumAbsQ l⌉.toNat : ℕ) : ℚ) = ((⌈sumAbsQ l⌉ : ℤ) : ℚ) := by exact_mod_cast this
    rw [h1]; exact (Int.ceil_lt_add_one _).le
  have hlenq : (l.length : ℚ) ≤ (S.m : ℚ) ^ 2 := by
    rw [sq]; exact_mod_cast hlen
  unfold rNof
  push_cast
  calc ((⌈sumAbsQ l⌉.toNat : ℕ) : ℚ) + S.m + 1 ≤ sumAbsQ l + 1 + S.m + 1 := by linarith
    _ ≤ (l.length : ℚ) * Λ + 1 + S.m + 1 := by linarith
    _ ≤ (S.m : ℚ) ^ 2 * Λ + S.m + 2 := by nlinarith
theorem floor_abs_le (x : ℚ) : |((⌊x⌋ : ℤ) : ℚ)| ≤ |x| + 1 := by
  have h1 := Int.floor_le x
  have h2 := Int.lt_floor_add_one x
  rw [abs_le]; constructor <;> cases abs_cases x <;> linarith
theorem rnd_abs_le (x : ℚ) : |((rnd x : ℤ) : ℚ)| ≤ |x| + 1 := by
  have h := rnd_sub_le x
  rw [abs_le] at h ⊢; constructor <;> cases abs_cases x <;> linarith
theorem brW_bounds (S : Sec) (Hi : ZM) (i0 Z : ℕ) (hB : IsSqM S.m S.B) (hmZ : (S.m : ℚ) ≤ 2 ^ Z)
    (hBe : ∀ r ∈ S.B, ∀ x ∈ r, |x| ≤ 2 ^ Z) (hdvZ : ∀ x ∈ Hi.getD i0 [], |x| ≤ (2 : ℤ) ^ Z) :
    2 ≤ brW S Hi i0 ∧ (brW S Hi i0 : ℚ) ≤ 2 ^ (7 * Z) + 2 := by
  set v := mvQ (trQ S.m S.B) (castV (Hi.getD i0 []))
  have hve : ∀ x ∈ v, |x| ≤ 2 ^ (3 * Z) := by
    intro x hx
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hx
    unfold trQ at hrow
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hrow
    have h := abs_dotQ_le (2 ^ Z) (2 ^ Z) (by positivity) (by positivity) (colQ S.B j)
      (castV (Hi.getD i0 []))
      (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
        exact abs_getD_leQ r j _ (by positivity) (hBe r hr))
      (fun x hx => by
        rw [castV_eq] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact_mod_cast hdvZ y hy)
    have hl : (colQ S.B j).length = S.m := by simp [colQ, hB.1]
    rw [hl] at h
    refine h.trans ?_
    rw [show 3 * Z = Z + Z + Z by ring, pow_add, pow_add]
    have : (0 : ℚ) ≤ 2 ^ Z * 2 ^ Z := by positivity
    nlinarith
  have hvl : v.length = S.m := by simp [v, mvQ, trQ]
  have hsq : sqNormQ v ≤ 2 ^ (7 * Z) := by
    have h := abs_dotQ_le _ _ (by positivity) (by positivity) v v hve hve
    rw [hvl] at h
    unfold sqNormQ
    refine (le_abs_self _).trans (h.trans ?_)
    rw [show 7 * Z = Z + (3 * Z + 3 * Z) by ring, pow_add, pow_add]
    exact mul_le_mul_of_nonneg_right hmZ (by positivity)
  have h0 := sqNormQ_nonneg v
  have hbw : brW S Hi i0 = ⌊sqNormQ v⌋ + 2 := rfl
  rw [hbw]
  constructor
  · have := Int.floor_nonneg.mpr h0; omega
  · push_cast
    have := Int.floor_le (sqNormQ v)
    linarith
end FourBlockIP350.CV.T
end
section
namespace FourBlockIP350.CV.T
open FourBlockIP350.CV
open scoped BigOperators
theorem pow_two_le_of_le {e f : ℕ} (h : e ≤ f) : (2 : ℚ) ^ e ≤ 2 ^ f :=
  pow_le_pow_right₀ (by norm_num) h
theorem pow_two_le_of_leZ {e f : ℕ} (h : e ≤ f) : (2 : ℤ) ^ e ≤ 2 ^ f :=
  pow_le_pow_right₀ (by norm_num) h
theorem good_children' {n L : ℕ} (lll : ZM → ZM) (detL : ZM → ℤ) (hL : LLLSpec lll)
    (hD : DetSpec detL) (P : ℕ) (S : Sec) (hG : Good n L S) (hm : 0 < S.m)
    (hthin : isThin S (basisH lll S) = true) :
    ∀ S' ∈ children n P S (basisH lll S) (hiOf detL S.m (basisH lll S))
        (argmaxQ (tauSq S (basisH lll S))),
      Good n L S' ∧ S'.m = S.m - 1 ∧ S'.kc = 0 ∧ S'.r0 ≤ Rch S.m S.r0 := by
  intro S' hS'
  obtain ⟨hX1, hHiZ, hHZ⟩ := good_mat_bounds lll detL hL hD S hG hm
  obtain ⟨hWF, hr1, hr2, -, hk1, -, hX0, hMc, ⟨DB, -, -, hBent, hcent⟩, -, hBr⟩ := hG
  obtain ⟨hH, hHi, -, -⟩ := lll_unimod lll detL hL hD S hWF hm
  set H := basisH lll S
  set Hi := hiOf detL S.m H
  have hi0 : argmaxQ (tauSq S H) < S.m := by
    have hne : tauSq S H ≠ [] := by
      intro h; have := congrArg List.length h; rw [tauSq_length] at this; simp at this; omega
    have := argmaxQ_lt (tauSq S H) hne
    rwa [tauSq_length] at this
  set i0 := argmaxQ (tauSq S H)
  obtain ⟨kk, hk0, hkW, rfl⟩ := mem_children hS'
  set a := levA n L S.m with ha
  set K := Kx S.m a
  set Z := Zx S.m a with hZ
  have hmn : S.m ≤ n := hWF.1
  have ha1 : 1 ≤ a := by
    simp only [ha, levA]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hZfin := Zx_fin S.m n a hm hmn ha1
  have hlev : levA n L (S.m - 1) = 2 ^ 20 * (n + 1) ^ 4 * a := levA_pred n L S.m hm hmn
  have hZlev : 10 * Z + 4 ≤ levA n L (S.m - 1) := by rw [hlev]; exact hZfin
  have hZ3 : 10 * Z + 3 ≤ levA n L (S.m - 1) := by omega
  have hZ4 : 3 * Z + 1 ≤ levA n L (S.m - 1) + 0 + 1 := by omega
  have hZ5 : 5 * Z + 2 ≤ levA n L (S.m - 1) := by omega
  have hr0s : S.r0.size ≤ a + 1 := size_add_one_le_of_le_two_pow _ _ hr2
  have hkK : S.kc ≤ K := by
    simp only [K, Kx]
    have : 16 * S.m ^ 2 * S.r0.size ≤ 16 * S.m ^ 2 * (a + 1) := Nat.mul_le_mul_left _ hr0s
    unfold cmax at hk1; omega
  have hZ1 : a + K + 1 ≤ Z := by simp only [hZ, Zx]; omega
  have hZm : S.m ≤ Z := by simp only [hZ, Zx]; omega
  have hZ2 : S.m ^ 2 + S.m + a + K ≤ Z := by simp only [hZ, Zx]; omega
  have hZ1' : 1 ≤ Z := by omega
  have hmZ : (S.m : ℚ) ≤ 2 ^ Z := (natcast_le_two_pow _).trans (pow_two_le_of_le hZm)
  have hmZi : (S.m : ℤ) ≤ 2 ^ Z := by exact_mod_cast hmZ
  have hHl : ∀ r ∈ H, ∀ x ∈ r, |x| ≤ (2 : ℤ) ^ Z :=
    (sq_forall_iffZ _ _ hH _).mpr (fun i j => by exact_mod_cast hHZ i j)
  have hHil : ∀ r ∈ Hi, ∀ x ∈ r, |x| ≤ (2 : ℤ) ^ Z :=
    (sq_forall_iffZ _ _ hHi _).mpr (fun i j => by exact_mod_cast hHiZ i j)
  have hYZ : (S.r0 : ℚ) * 2 ^ S.kc ≤ 2 ^ Z := by
    calc (S.r0 : ℚ) * 2 ^ S.kc ≤ 2 ^ a * 2 ^ K :=
          mul_le_mul (by exact_mod_cast hr2) (pow_two_le_of_le hkK) (by positivity) (by positivity)
      _ = 2 ^ (a + K) := (pow_add _ _ _).symm
      _ ≤ 2 ^ Z := pow_two_le_of_le (by omega)
  have hBl : ∀ r ∈ S.B, ∀ x ∈ r, |x| ≤ (2 : ℚ) ^ Z := fun r hr x hx => (hBr r hr x hx).trans hYZ
  have hcl : ∀ x ∈ S.c, |x| ≤ (2 : ℚ) ^ Z := fun x hx =>
    (hcent x hx).2.trans (pow_two_le_of_le (by omega))
  have hX0l : ∀ x ∈ S.X0, |x| ≤ (2 : ℤ) ^ Z := fun x hx =>
    (hX0 x hx).trans (pow_two_le_of_leZ (by omega))
  have hMcl : ∀ col ∈ S.Mc, ∀ x ∈ col, |x| ≤ (2 : ℤ) ^ Z := fun col hc x hx =>
    (hMc col hc x hx).trans (pow_two_le_of_leZ (by omega))
  have hdvl : (Hi.getD i0 []).length = S.m := hHi.2 _ (getD_lt_mem _ _ _ (by rw [hHi.1]; exact hi0))
  have hdvZ : ∀ x ∈ Hi.getD i0 [], |x| ≤ (2 : ℤ) ^ Z := hHil _ (getD_lt_mem _ _ _ (by rw [hHi.1]; exact hi0))
  obtain ⟨hW2, hWle⟩ := brW_bounds S Hi i0 Z hWF.2.2.2.2.1 hmZ hBl hdvZ
  set W := brW S Hi i0
  set a0 := ⌊dotQ (castV (Hi.getD i0 [])) S.c⌋
  have ha0 : |(a0 : ℚ)| ≤ 2 ^ (3 * Z) + 1 :=
    (floor_abs_le _).trans (by linarith [dotQ_castV_bound _ _ S.m Z hdvl hmZ hdvZ hcl])
  set α := a0 - W + kk
  have hα : |(α : ℚ)| ≤ 2 ^ (7 * Z + 2) := by
    have e1 : (2 : ℚ) ^ (3 * Z) ≤ 2 ^ (7 * Z) := pow_two_le_of_le (by omega)
    have e2 : (8 : ℚ) ≤ 2 ^ (7 * Z) := by
      calc (8 : ℚ) = 2 ^ 3 := by norm_num
        _ ≤ _ := pow_two_le_of_le (by omega)
    have e3 : (2 : ℚ) ^ (7 * Z + 2) = 4 * 2 ^ (7 * Z) := by rw [pow_add]; ring
    have hk0' : (0 : ℚ) ≤ kk := by exact_mod_cast hk0
    have hkW' : (kk : ℚ) < 2 * W + 2 := by exact_mod_cast hkW
    have hW2' : (2 : ℚ) ≤ W := by exact_mod_cast hW2
    simp only [α]; push_cast
    rw [abs_le] at ha0 ⊢
    constructor <;> nlinarith
  have hαZ : |α| ≤ (2 : ℤ) ^ (7 * Z + 2) := by exact_mod_cast hα
  have hm' := child_m n S H Hi i0 α hHi.1 hi0
  set rN := rNof S Hi i0 with hrN
  have hrN1 : 1 ≤ rN := rNof_pos S Hi i0
  have hΛ0 : (0 : ℚ) ≤ 2 ^ (S.m ^ 2) * S.m * ((S.r0 : ℚ) * 2 ^ S.kc) := by positivity
  have hrNq := rN_le S Hi i0 hHi hWF.2.2.2.2.1 _ hΛ0 hX1
  have hrRch : rN ≤ Rch S.m S.r0 := by
    have hq : (rN : ℚ) ≤ (Rch S.m S.r0 : ℚ) := by
      refine hrNq.trans ?_
      unfold Rch; push_cast
      have h2k : (2 : ℚ) ^ S.kc ≤ 2 ^ (cmax S.m S.r0 + 2) := pow_two_le_of_le (by omega)
      have : (S.m : ℚ) ^ 2 * (2 ^ (S.m ^ 2) * S.m * ((S.r0 : ℚ) * 2 ^ S.kc)) ≤
          (S.m : ℚ) ^ 3 * 2 ^ (S.m ^ 2) * S.r0 * 2 ^ (cmax S.m S.r0 + 2) := by
        rw [show (S.m : ℚ) ^ 2 * (2 ^ (S.m ^ 2) * S.m * ((S.r0 : ℚ) * 2 ^ S.kc)) =
          (S.m : ℚ) ^ 3 * 2 ^ (S.m ^ 2) * S.r0 * 2 ^ S.kc by ring]
        exact mul_le_mul_of_nonneg_left h2k (by positivity)
      linarith
    exact_mod_cast hq
  have hrNlev : (rN : ℚ) ≤ 2 ^ levA n L (S.m - 1) := by
    refine hrNq.trans ?_
    have hΛZ : 2 ^ (S.m ^ 2) * (S.m : ℚ) * ((S.r0 : ℚ) * 2 ^ S.kc) ≤ 2 ^ Z * 2 ^ Z * 2 ^ Z := by
      have h1 : (2 : ℚ) ^ (S.m ^ 2) ≤ 2 ^ Z := pow_two_le_of_le (by nlinarith)
      exact mul_le_mul (mul_le_mul h1 hmZ (by positivity) (by positivity)) hYZ (by positivity)
        (by positivity)
    have hm2 : (S.m : ℚ) ^ 2 ≤ 2 ^ Z * 2 ^ Z := by rw [sq]; exact mul_le_mul hmZ hmZ (by positivity) (by positivity)
    have hp : (2 : ℚ) ^ Z * 2 ^ Z * (2 ^ Z * 2 ^ Z * 2 ^ Z) + 2 ^ Z + 2 ≤ 2 ^ levA n L (S.m - 1) := by
      have e : (2 : ℚ) ^ Z * 2 ^ Z * (2 ^ Z * 2 ^ Z * 2 ^ Z) = 2 ^ (5 * Z) := by
        rw [show 5 * Z = Z + Z + (Z + Z + Z) by ring, pow_add, pow_add, pow_add, pow_add]
      rw [e]
      have h1 : (2 : ℚ) ^ Z ≤ 2 ^ (5 * Z) := pow_two_le_of_le (by omega)
      have h2 : (2 : ℚ) ≤ 2 ^ (5 * Z) := le_trans (by norm_num) (pow_two_le_of_le (by omega : 1 ≤ 5 * Z))
      have h3 : (2 : ℚ) ^ (5 * Z + 2) ≤ 2 ^ levA n L (S.m - 1) := pow_two_le_of_le hZ5
      rw [pow_add] at h3; linarith
    have := mul_le_mul hm2 hΛZ hΛ0 (by positivity)
    linarith
  refine ⟨?_, hm', child_kc _ _ _ _ _ _, hrRch⟩
  unfold Good
  rw [hm', child_r0, child_kc]
  have hr0' : (rN : ℚ) ≠ 0 := by have : (0 : ℚ) < rN := by exact_mod_cast hrN1
                                 exact this.ne'
  refine ⟨child_WF n S H Hi i0 α hWF hH hHi hi0, hrN1, by exact_mod_cast hrNlev,
    fun _ => rfl, Nat.zero_le _, ?_, ?_, ?_, ⟨1, one_pos, by simp [denB], ?_, ?_⟩,
    ⟨rN, by omega, by rw [show denB (S.m - 1) 0 = 1 by simp [denB], mul_one], ?_⟩, ?_⟩
  · rw [child_B, ← hrN, toMQ_idQ', Matrix.det_smul, Matrix.det_one, Fintype.card_fin]; simp
  · 
    intro x hx
    rw [child_X0] at hx
    have hy : ∀ x ∈ smulZ α (colZ H i0), |x| ≤ (2 : ℤ) ^ (8 * Z + 2) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      unfold colZ at hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      rw [abs_mul, show 8 * Z + 2 = (7 * Z + 2) + Z by ring, pow_add]
      exact mul_le_mul hαZ (abs_getD_leZ r i0 _ (by positivity) (hHl r hr)) (abs_nonneg _)
        (by positivity)
    have hw := combZ_abs_le n S.Mc (smulZ α (colZ H i0)) _ _ (by positivity) (by positivity) hMcl hy
    rw [hWF.2.2.1] at hw
    refine forall_mem_zipWith (· + ·) (fun z => |z| ≤ (2 : ℤ) ^ levA n L (S.m - 1)) _ _
      (fun u hu w hw' => ?_) x hx
    have h1 := hX0l u hu
    have h2 := hw w hw'
    have e1 : (S.m : ℤ) * (2 ^ Z * 2 ^ (8 * Z + 2)) ≤ 2 ^ (10 * Z + 2) := by
      calc (S.m : ℤ) * (2 ^ Z * 2 ^ (8 * Z + 2)) ≤ 2 ^ Z * (2 ^ Z * 2 ^ (8 * Z + 2)) :=
            mul_le_mul_of_nonneg_right hmZi (by positivity)
        _ = 2 ^ (10 * Z + 2) := by ring
    have e2 : (2 : ℤ) ^ Z ≤ 2 ^ (10 * Z + 2) := pow_two_le_of_leZ (by omega)
    have e3 : (2 : ℤ) ^ (10 * Z + 3) ≤ 2 ^ levA n L (S.m - 1) := pow_two_le_of_leZ hZ3
    rw [pow_succ] at e3
    calc |u + w| ≤ |u| + |w| := abs_add_le _ _
      _ ≤ _ := by linarith
  · 
    intro col hcol x hx
    rw [child_Mc] at hcol
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp (mem_eraseAt hcol)
    have hy : ∀ x ∈ colZ H j, |x| ≤ (2 : ℤ) ^ Z := by
      intro x hx
      unfold colZ at hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact abs_getD_leZ r j _ (by positivity) (hHl r hr)
    have hw := combZ_abs_le n S.Mc (colZ H j) _ _ (by positivity) (by positivity) hMcl hy x hx
    rw [hWF.2.2.1] at hw
    refine hw.trans ?_
    calc (S.m : ℤ) * (2 ^ Z * 2 ^ Z) ≤ 2 ^ Z * (2 ^ Z * 2 ^ Z) :=
          mul_le_mul_of_nonneg_right hmZi (by positivity)
      _ = 2 ^ (3 * Z) := by ring
      _ ≤ _ := pow_two_le_of_leZ (by omega)
  · 
    intro r hr x hx
    rw [child_B, ← hrN] at hr
    rcases mem_idQ hr hx with rfl | rfl
    · refine ⟨by simp, ?_⟩
      rw [abs_of_nonneg (Nat.cast_nonneg _), add_zero]; exact hrNlev
    · exact ⟨by simp, by simp⟩
  · 
    intro x hx
    rw [child_c] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hw' := mem_eraseAt hw
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hw'
    unfold castM at hrow
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hrow
    refine ⟨by simp, ?_⟩
    have hd := dotQ_castV_bound r S.c S.m Z (hHi.2 r hr) hmZ (hHil r hr) hcl
    refine (rnd_abs_le _).trans ?_
    have e1 : (1 : ℚ) ≤ 2 ^ (3 * Z) := one_le_pow₀ (by norm_num)
    have e3 : (2 : ℚ) ^ (3 * Z + 1) ≤ 2 ^ (levA n L (S.m - 1) + 0 + 1) := pow_two_le_of_le hZ4
    rw [pow_succ] at e3
    linarith
  · 
    intro r hr x hx
    rw [child_Bi, ← hrN] at hr
    rcases mem_idQ hr hx with rfl | rfl
    · refine ⟨(den_dvd_iff_IM _ _ (by omega)).mpr ⟨1, by rw [one_div, inv_mul_cancel₀ hr0']; simp⟩, ?_⟩
      have : (1 : ℚ) ≤ rN := by exact_mod_cast hrN1
      have hpos : (0 : ℚ) < rN := lt_of_lt_of_le zero_lt_one this
      rw [abs_of_nonneg (div_nonneg zero_le_one hpos.le), pow_zero, div_le_one hpos]; exact this
    · exact ⟨by simp, by simp⟩
  · 
    intro r hr x hx
    rw [child_B, ← hrN] at hr
    rcases mem_idQ hr hx with rfl | rfl
    · rw [abs_of_nonneg (Nat.cast_nonneg _), pow_zero, mul_one]
    · simp
end FourBlockIP350.CV.T
end
namespace FourBlockIP350.CV
theorem fat_k : type_of% @FourBlockIP350.CV.T.fat_k' := @FourBlockIP350.CV.T.fat_k'
theorem good_cut : type_of% @FourBlockIP350.CV.T.good_cut' := @FourBlockIP350.CV.T.good_cut'
theorem good_children : type_of% @FourBlockIP350.CV.T.good_children' := @FourBlockIP350.CV.T.good_children'
end FourBlockIP350.CV


