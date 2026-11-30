-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pruning_energy_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:29:11.193724+00:00
-- url     : https://prove2.me/submissions/6cf32825-4da2-4dcb-9966-571efb45e0ae

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.PESaux
open QuantumOnePCA369.PauliPCA
noncomputable def vv (k : ℕ) (a : ℝ) : Fin (k + 1) → ℂ := fun i => if i = Fin.last k then (a : ℂ) else 0
noncomputable def dd (k : ℕ) (x y : ℝ) : Fin (k + 1) → ℂ := fun i => if i = Fin.last k then (x : ℂ) else (y : ℂ)
lemma sigma_eq (k : ℕ) (lam t a : ℝ) :
    (lam : ℂ) • vecMulVec (vv k a) (star (vv k a)) + diagonal (dd k 0 (t / k)) =
      diagonal (dd k (lam * a ^ 2) (t / k)) := by
  ext i j
  by_cases hij : i = j
  · subst hij
    by_cases hi : i = Fin.last k
    · subst hi; simp [vv, dd, vecMulVec]; (try push_cast); (try ring_nf); (try simp)
    · simp [vv, dd, vecMulVec, hi]
  · by_cases hi : i = Fin.last k
    · subst hi; simp [vv, dd, vecMulVec, diagonal, hij, Ne.symm hij]
    · simp [vv, dd, vecMulVec, diagonal, hij, hi]
lemma diag_form (k : ℕ) (x y : ℝ) (w : Fin (k + 1) → ℂ) (hw : w (Fin.last k) = 0) :
    (braket w ((diagonal (dd k x y)).mulVec w)).re = y * normSq2 w := by
  simp only [braket, normSq2, mulVec_diagonal, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = Fin.last k
  · subst hi; simp [hw]
  · simp [dd, hi, Complex.normSq_apply, Complex.mul_re]; ring
lemma normSq2_smul_real {ι : Type} [Fintype ι] (c : ℝ) (w : ι → ℂ) :
    normSq2 ((c : ℂ) • w) = c ^ 2 * normSq2 w := by
  simp [normSq2, Finset.mul_sum, Complex.normSq_mul, Complex.normSq_ofReal, sq]
theorem pruning_energy_sharpness (k : ℕ) (lam t a : ℝ) (hk : 1 ≤ k) (hlam : 0 < lam) (ht : 0 < t)
    (ha : 0 < a) (hgap : lam * a ^ 2 < t / k) :
    ∃ (v : Fin (k + 1) → ℂ) (ν : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ),
      v ≠ 0 ∧ ν.PosSemidef ∧ (Matrix.trace ν).re = t ∧ normSq2 v = a ^ 2 ∧
      ∀ Pj : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ,
        IsTopKProj ((lam : ℂ) • vecMulVec v (star v) + ν) Pj k →
          normSq2 ((1 - Pj).mulVec v) = normSq2 v := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hv0 : vv k a ≠ 0 := by
    intro h; have := congrFun h (Fin.last k); simp [vv] at this; exact ha.ne' this
  have hνpsd : (diagonal (dd k 0 (t / k))).PosSemidef := by
    apply PosSemidef.diagonal
    intro i; by_cases hi : i = Fin.last k
    · simp [dd, hi]
    · simp only [dd, hi, if_false]; exact Complex.zero_le_real.mpr (by positivity)
  have htr : (Matrix.trace (diagonal (dd k 0 (t / k)))).re = t := by
    rw [trace_diagonal, Fin.sum_univ_castSucc]
    simp [dd, Fin.castSucc_ne_last, Complex.re_sum]
    field_simp
  have hvn : normSq2 (vv k a) = a ^ 2 := by
    unfold normSq2
    rw [Finset.sum_eq_single (Fin.last k) (fun i _ hi => by simp [vv, hi]) (by simp)]
    simp [vv, Complex.normSq_ofReal, sq]
  refine ⟨vv k a, diagonal (dd k 0 (t / k)), hv0, hνpsd, htr, hvn, ?_⟩
  intro Pj hP
  rw [sigma_eq] at hP
  obtain ⟨⟨hPP, hPH⟩, hrank, hcomm, hord⟩ := hP
  set σ := diagonal (dd k (lam * a ^ 2) (t / k)) with hσ
  have hne : lam * a ^ 2 ≠ t / k := ne_of_lt hgap
  have hσv : σ *ᵥ vv k a = ((lam * a ^ 2 : ℝ) : ℂ) • vv k a := by
    ext i; by_cases hi : i = Fin.last k
    · subst hi; simp [hσ, vv, dd, mulVec_diagonal]
    · simp [hσ, vv, dd, hi, mulVec_diagonal]
  set y := Pj *ᵥ vv k a with hy
  have hσy : σ *ᵥ y = ((lam * a ^ 2 : ℝ) : ℂ) • y := by
    rw [hy, mulVec_mulVec, ← hcomm, ← mulVec_mulVec, hσv, mulVec_smul]
  have hyi : ∀ i, i ≠ Fin.last k → y i = 0 := by
    intro i hi
    have h1 := congrFun hσy i
    rw [hσ, mulVec_diagonal] at h1
    simp only [dd, hi, if_false, Pi.smul_apply, smul_eq_mul] at h1
    have h2 : (((t / k : ℝ) : ℂ) - ((lam * a ^ 2 : ℝ) : ℂ)) * y i = 0 := by rw [sub_mul, h1, sub_self]
    rcases mul_eq_zero.1 h2 with h | h
    · exfalso; apply hne
      exact (Complex.ofReal_injective (sub_eq_zero.1 h)).symm
    · exact h
  set c : ℂ := y (Fin.last k) / a with hc
  have hyc : y = c • vv k a := by
    ext i; by_cases hi : i = Fin.last k
    · subst hi; simp [vv, hc]; field_simp
    · simp [vv, hi, hyi i hi]
  have hc2 : c * c = c := by
    have h1 : Pj *ᵥ y = y := by rw [hy, mulVec_mulVec, hPP]
    rw [hyc, mulVec_smul, ← hy, hyc, smul_smul] at h1
    have := congrFun h1 (Fin.last k)
    simp [vv] at this
    rcases this with h | h
    · exact h
    · exact absurd h (by exact_mod_cast ha.ne')
  have hc01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by rw [mul_sub, hc2]; ring
    rcases mul_eq_zero.1 this with h | h
    · left; exact h
    · right; exact sub_eq_zero.1 h
  rcases hc01 with h0 | h1
  · 
    have : (1 - Pj) *ᵥ vv k a = vv k a := by
      rw [sub_mulVec, one_mulVec, ← hy, hyc, h0, zero_smul, sub_zero]
    rw [this]
  · exfalso
    have hPv : Pj *ᵥ vv k a = vv k a := by rw [← hy, hyc, h1, one_smul]
    have hP1 : Pj ≠ 1 := by
      intro h; rw [h, rank_one, Fintype.card_fin] at hrank; omega
    obtain ⟨j, hj⟩ : ∃ j, (1 - Pj) *ᵥ Pi.single j 1 ≠ 0 := by
      by_contra hcon; push Not at hcon
      apply hP1
      have : 1 - Pj = 0 := by
        ext i j
        have := congrFun (hcon j) i
        simpa [mulVec, dotProduct, Pi.single_apply] using this
      exact (sub_eq_zero.1 this).symm
    set w := (1 - Pj) *ᵥ Pi.single j 1 with hw
    have hPw : Pj *ᵥ w = 0 := by
      rw [hw, mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
    have hwL : w (Fin.last k) = 0 := by
      have h1 : star (vv k a) ⬝ᵥ w = 0 := by
        rw [hw, dotProduct_mulVec]
        have : star (vv k a) ᵥ* (1 - Pj) = star ((1 - Pj)ᴴ *ᵥ vv k a) := by
          rw [star_mulVec, conjTranspose_conjTranspose]
        rw [this, conjTranspose_sub, conjTranspose_one, hPH, sub_mulVec, one_mulVec, hPv, sub_self]
        simp
      have h2 : star (vv k a) ⬝ᵥ w = (a : ℂ) * w (Fin.last k) := by
        simp only [dotProduct, Pi.star_apply]
        rw [Finset.sum_eq_single (Fin.last k) (fun i _ hi => by simp [vv, hi]) (by simp)]
        simp [vv]
      rw [h2] at h1
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd h (by exact_mod_cast ha.ne')
      · exact h
    have hN : 0 < normSq2 w := by
      have : w ≠ 0 := hj
      obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := by
        by_contra hc; push Not at hc; exact this (funext hc)
      unfold normSq2
      exact lt_of_lt_of_le (Complex.normSq_pos.2 hi)
        (Finset.single_le_sum (fun i _ => Complex.normSq_nonneg (w i)) (Finset.mem_univ i))
    set s := 1 / Real.sqrt (normSq2 w) with hs
    set w' := (s : ℂ) • w with hw'
    have hw'n : normSq2 w' = 1 := by
      rw [hw', normSq2_smul_real, hs, div_pow, Real.sq_sqrt hN.le]; field_simp
    have hPw' : Pj *ᵥ w' = 0 := by rw [hw', mulVec_smul, hPw, smul_zero]
    set u' := ((1 / a : ℝ) : ℂ) • vv k a with hu'
    have hu'n : normSq2 u' = 1 := by
      rw [hu', normSq2_smul_real, hvn]; field_simp
    have hPu' : Pj *ᵥ u' = u' := by rw [hu', mulVec_smul, hPv]
    have hord' := hord u' w' hPu' hPw' hu'n hw'n
    have hw'L : w' (Fin.last k) = 0 := by simp [hw', hwL]
    have hu'L : ∀ i, i ≠ Fin.last k → u' i = 0 := by intro i hi; simp [hu', vv, hi]
    rw [diag_form k _ _ w' hw'L, hw'n] at hord'
    have hu'form : (braket u' (σ.mulVec u')).re = lam * a ^ 2 := by
      rw [hσ]
      simp only [braket, mulVec_diagonal, Complex.re_sum]
      rw [Finset.sum_eq_single (Fin.last k)]
      · simp [hu', vv, dd, Complex.mul_re]; field_simp
        try (rw [← Complex.ofReal_pow, Complex.ofReal_re])
      · intro i _ hi; simp [hu'L i hi]
      · simp
    rw [hu'form] at hord'
    linarith
end QuantumOnePCA369.PauliPCA.PESaux
open QuantumOnePCA369.PauliPCA in
open scoped ComplexOrder in
theorem solution :
    ∀ (k : ℕ) (lam t a : ℝ), 1 ≤ k → 0 < lam → 0 < t → 0 < a → lam * a ^ 2 < t / k → ∃ (v : Fin (k + 1) → ℂ) (ν : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ), v ≠ 0 ∧ ν.PosSemidef ∧ (Matrix.trace ν).re = t ∧ normSq2 v = a ^ 2 ∧ ∀ Pj : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ, IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν) Pj k → normSq2 ((1 - Pj).mulVec v) = normSq2 v := by
  intro k lam t a h1 h2 h3 h4 h5
  exact QuantumOnePCA369.PauliPCA.PESaux.pruning_energy_sharpness k lam t a h1 h2 h3 h4 h5
