-- Prove2me | solution 1 for IncompatRoI.hm_dominance
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:17:53.971506+00:00
-- url     : https://prove2.me/submissions/ca7e577f-1168-485b-8849-620f08736686

import Mathlib
import Definitions.hex_3e.hex_1d.Def_IncompatRoI_Robustness

open scoped Matrix ComplexOrder

namespace IncompatRoI

section Helpers

open scoped Matrix.Norms.L2Operator MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

private lemma opNorm_eq_norm (M : Matrix A A ℂ) : opNorm M = ‖M‖ := rfl

private lemma algebraMap_eq (c : ℝ) :
    algebraMap ℝ (Matrix A A ℂ) c = ((c : ℂ)) • (1 : Matrix A A ℂ) := by
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  rfl

private lemma psd_norm_smul_sub {M : Matrix A A ℂ} (hM : M.IsHermitian) :
    (((opNorm M : ℝ) : ℂ) • (1 : Matrix A A ℂ) - M).PosSemidef := by
  have hsa : IsSelfAdjoint M := hM
  have h := IsSelfAdjoint.le_algebraMap_norm_self hsa
  rw [Matrix.le_iff, algebraMap_eq] at h
  exact h

private lemma opNorm_le_of_psd [Nonempty A] {M : Matrix A A ℂ} (hM : M.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) (h : (((c : ℝ) : ℂ) • (1 : Matrix A A ℂ) - M).PosSemidef) : opNorm M ≤ c := by
  have h1 : M ≤ algebraMap ℝ (Matrix A A ℂ) c := by
    rw [Matrix.le_iff, algebraMap_eq]; exact h
  have h2 := CStarAlgebra.norm_le_norm_of_nonneg_of_le hM.nonneg h1
  rw [opNorm_eq_norm]
  refine h2.trans ?_
  rw [norm_algebraMap', Real.norm_of_nonneg hc]

private lemma opNorm_one' [Nonempty A] : opNorm (1 : Matrix A A ℂ) = 1 := by
  rw [opNorm_eq_norm]; exact norm_one

private lemma opNorm_add_le (M N : Matrix A A ℂ) : opNorm (M + N) ≤ opNorm M + opNorm N := by
  simp only [opNorm_eq_norm]; exact norm_add_le M N

private lemma opNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → Matrix A A ℂ) :
    opNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, opNorm (f i) := by
  simp only [opNorm_eq_norm]; exact norm_sum_le s f

private lemma eq_of_psd_psd {M N : Matrix A A ℂ} (h1 : (M - N).PosSemidef) (h2 : (N - M).PosSemidef) :
    M = N := by
  have a1 : N ≤ M := Matrix.le_iff.mpr h1
  have a2 : M ≤ N := Matrix.le_iff.mpr h2
  exact le_antisymm a2 a1

end Helpers

private lemma key_ineq (I D δ : ℝ) (hI : 0 ≤ I) (hD1 : 1 ≤ D) (hD5 : D ≤ 5) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hδI : δ ≤ I) :
    (0 < I → δ ^ 2 / 16 < 2 * (Real.sqrt (I + 1) - 1) ^ 2 / D) ∧
      δ ^ 2 / 16 ≤ 2 * (Real.sqrt (I + 1) - 1) ^ 2 / D := by
  set t := Real.sqrt (I + 1) - 1 with ht
  have hsq : Real.sqrt (I + 1) ^ 2 = I + 1 := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt (I + 1) := Real.one_le_sqrt.mpr (by linarith)
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have htI : t ^ 2 + 2 * t = I := by rw [ht]; nlinarith
  have hD0 : 0 < D := by linarith
  have strict : 0 < I → δ ^ 2 / 16 < 2 * t ^ 2 / D := by
    intro hIpos
    have htpos : 0 < t := by
      rcases ht0.lt_or_eq with h | h
      · exact h
      · rw [← h] at htI; simp at htI; linarith
    rw [div_lt_div_iff₀ (by norm_num) hD0]
    have h5 : δ ^ 2 * D ≤ δ ^ 2 * 5 := mul_le_mul_of_nonneg_left hD5 (sq_nonneg δ)
    have key : δ ^ 2 * 5 < 2 * t ^ 2 * 16 := by
      rcases le_or_gt 1 I with hI1 | hI1
      · have hδsq : δ ^ 2 ≤ 1 := by nlinarith
        have : 1 ≤ t ^ 2 + 2 * t := by linarith
        nlinarith
      · have ht1 : t < 1 / 2 := by nlinarith
        have hδt : δ ≤ t * (t + 2) := by nlinarith
        have hδsq : δ ^ 2 ≤ (t * (t + 2)) ^ 2 := pow_le_pow_left₀ hδ0 hδt 2
        have : (t * (t + 2)) ^ 2 * 5 < 2 * t ^ 2 * 16 := by
          have h1 : (t + 2) ^ 2 * 5 < 32 := by nlinarith
          have h2 : 0 < t ^ 2 := by positivity
          nlinarith
        nlinarith
    linarith
  refine ⟨strict, ?_⟩
  rcases hI.lt_or_eq with hIpos | hI0
  · exact (strict hIpos).le
  · have : δ = 0 := le_antisymm (hI0 ▸ hδI) hδ0
    rw [this]
    have : 0 ≤ 2 * t ^ 2 / D := by positivity
    simpa using this

end IncompatRoI

open IncompatRoI

open scoped Matrix.Norms.L2Operator MatrixOrder in
theorem solution {A X : Type} [Fintype A] [DecidableEq A] [Fintype X]
    (hd2 : 2 ≤ Fintype.card A) (hd6 : Fintype.card A ≤ 6)
    (E : X → Matrix A A ℂ) (hE : IsPOVM E) :
    hmBound E ≤ 2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1) ∧
      (¬ IsTrivialPOVM E →
        hmBound E < 2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 / ((Fintype.card A : ℝ) - 1)) := by
  classical
  have hAne : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨hpsd, hsum⟩ := hE
  have hXne : Nonempty X := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : ∑ x, E x = 0 := Finset.sum_of_isEmpty _
    rw [hsum] at h0
    exact one_ne_zero h0
  have hcompl : ∀ x, (1 - E x) = ∑ y ∈ Finset.univ.erase x, E y := by
    intro x
    rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    abel
  have hcompl_psd : ∀ x, (1 - E x).PosSemidef := by
    intro x; rw [hcompl x]; exact Matrix.posSemidef_sum _ (fun y _ => hpsd y)
  set δ : X → ℝ := fun x => opNorm (E x) + opNorm (1 - E x) - 1 with hδ
  have hδ0 : ∀ x, 0 ≤ δ x := by
    intro x
    have := opNorm_add_le (E x) (1 - E x)
    rw [add_sub_cancel, opNorm_one'] at this
    simp only [hδ]; linarith
  have hδ1 : ∀ x, δ x ≤ 1 := by
    intro x
    have h1 : opNorm (E x) ≤ 1 :=
      opNorm_le_of_psd (hpsd x) zero_le_one (by simpa using hcompl_psd x)
    have h2 : opNorm (1 - E x) ≤ 1 :=
      opNorm_le_of_psd (hcompl_psd x) zero_le_one (by simpa using hpsd x)
    simp only [hδ]; linarith
  -- the feasible set of the robustness of measurement
  set S := {r : ℝ | 0 ≤ r ∧ ∃ (N : X → Matrix A A ℂ) (q : X → ℝ), IsPOVM N ∧ (∀ x, 0 ≤ q x) ∧
    ∑ x, q x = 1 ∧ ∀ x, ((1 + (r : ℂ))⁻¹) • (E x + (r : ℂ) • N x) =
      ((q x : ℝ) : ℂ) • (1 : Matrix A A ℂ)} with hS
  have hrob : robMeas E = sInf S := rfl
  have hSne : S.Nonempty := by
    set n : ℝ := (Fintype.card X : ℝ) with hn
    have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hn1 : (1 + (n : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + n := by linarith
      exact_mod_cast this.ne'
    refine ⟨n, hnpos.le, fun y => ((n : ℂ)⁻¹) • (1 - E y) + ((n : ℂ)⁻¹ ^ 2) • 1,
      fun _ => 1 / n, ⟨fun y => ?_, ?_⟩, fun _ => by positivity, ?_, fun y => ?_⟩
    · refine ((hcompl_psd y).smul ?_).add (Matrix.PosSemidef.one.smul ?_)
      · rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.2 hnpos).le
      · rw [← Complex.ofReal_inv, ← Complex.ofReal_pow]; exact_mod_cast (pow_pos (inv_pos.2 hnpos) 2).le
    · rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.sum_smul, Finset.sum_sub_distrib, hsum,
        Finset.sum_const, Finset.card_univ, Finset.sum_const, Finset.card_univ]
      have hc : ((Fintype.card X : ℕ) : ℂ) = (n : ℂ) := by rw [hn]; push_cast; rfl
      rw [← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ, hc, smul_sub, smul_smul, inv_mul_cancel₀ hn0,
        one_smul]
      rw [smul_eq_mul, show (n : ℂ) * (n : ℂ)⁻¹ ^ 2 = (n : ℂ)⁻¹ by field_simp]
      abel
    · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      field_simp
    · have h1 : E y + (n : ℂ) • (((n : ℂ)⁻¹) • (1 - E y) + ((n : ℂ)⁻¹ ^ 2) • 1) =
          (1 + (n : ℂ)⁻¹) • (1 : Matrix A A ℂ) := by
        rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hn0, one_smul,
          show (n : ℂ) * (n : ℂ)⁻¹ ^ 2 = (n : ℂ)⁻¹ by field_simp, add_smul, one_smul]
        abel
      rw [h1, smul_smul]
      congr 1
      push_cast
      field_simp
      ring
  have hSlb : ∀ x, ∀ r ∈ S, δ x ≤ r := by
    intro x r hr
    obtain ⟨hr0, N, q, hN, hq0, hqs, hEq⟩ := hr
    have hr1 : (1 + (r : ℂ)) ≠ 0 := by
      have : (0 : ℝ) < 1 + r := by linarith
      exact_mod_cast this.ne'
    have hbound : ∀ y, opNorm (E y) ≤ (1 + r) * q y := by
      intro y
      have h1 : E y + (r : ℂ) • N y = (((1 + r) * q y : ℝ) : ℂ) • (1 : Matrix A A ℂ) := by
        have := congrArg (fun M => (1 + (r : ℂ)) • M) (hEq y)
        simp only [smul_smul, mul_inv_cancel₀ hr1, one_smul] at this
        rw [this]
        push_cast
        rfl
      have h2 : ((((1 + r) * q y : ℝ) : ℂ) • (1 : Matrix A A ℂ) - E y) = (r : ℂ) • N y := by
        rw [← h1]; abel
      apply opNorm_le_of_psd (hpsd y) (mul_nonneg (by linarith) (hq0 y))
      rw [h2]
      exact (hN.1 y).smul (by exact_mod_cast hr0)
    have hsumle : ∑ y, opNorm (E y) ≤ 1 + r := by
      calc ∑ y, opNorm (E y) ≤ ∑ y, (1 + r) * q y := Finset.sum_le_sum (fun y _ => hbound y)
        _ = 1 + r := by rw [← Finset.mul_sum, hqs, mul_one]
    have hc : opNorm (1 - E x) ≤ ∑ y ∈ Finset.univ.erase x, opNorm (E y) := by
      rw [hcompl x]; exact opNorm_sum_le _ _
    have hsplit := Finset.add_sum_erase Finset.univ (fun y => opNorm (E y)) (Finset.mem_univ x)
    simp only [hδ]
    linarith
  have hδI : ∀ x, δ x ≤ robMeas E := fun x => by rw [hrob]; exact le_csInf hSne (hSlb x)
  have hI0 : 0 ≤ robMeas E := (hδ0 (Classical.arbitrary X)).trans (hδI _)
  -- nontriviality gives a positive δ
  have hnontriv : ¬ IsTrivialPOVM E → ∃ x, 0 < δ x := by
    intro hnt
    by_contra hall
    push_neg at hall
    apply hnt
    intro x
    have hab : opNorm (E x) + opNorm (1 - E x) ≤ 1 := by
      have := hall x; simp only [hδ] at this; linarith
    have h1 := psd_norm_smul_sub (hpsd x).1
    have h2 := psd_norm_smul_sub (hcompl_psd x).1
    refine ⟨((opNorm (E x) : ℝ) : ℂ), eq_of_psd_psd ?_ h1⟩
    have h3 : E x - ((opNorm (E x) : ℝ) : ℂ) • (1 : Matrix A A ℂ) =
        ((((opNorm (1 - E x) : ℝ) : ℂ) • (1 : Matrix A A ℂ) - (1 - E x)) +
          (((1 - opNorm (1 - E x) - opNorm (E x) : ℝ) : ℂ) • (1 : Matrix A A ℂ))) := by
      push_cast
      module
    rw [h3]
    exact h2.add (Matrix.PosSemidef.one.smul (by exact_mod_cast (by linarith : (0:ℝ) ≤ 1 - opNorm (1 - E x) - opNorm (E x))))
  -- the real inequality
  have hD1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hd2
    linarith
  have hD5 : (Fintype.card A : ℝ) - 1 ≤ 5 := by
    have : (Fintype.card A : ℝ) ≤ 6 := by exact_mod_cast hd6
    linarith
  have hkey := fun x => key_ineq (robMeas E) ((Fintype.card A : ℝ) - 1) (δ x) hI0 hD1 hD5
    (hδ0 x) (hδ1 x) (hδI x)
  have hhm : hmBound E = (1 / 16 : ℝ) * ⨆ x, δ x ^ 2 := rfl
  constructor
  · rw [hhm]
    have : (⨆ x, δ x ^ 2) ≤ 16 * (2 * (Real.sqrt (robMeas E + 1) - 1) ^ 2 /
        ((Fintype.card A : ℝ) - 1)) := by
      apply ciSup_le
      intro x
      have := (hkey x).2
      linarith
    linarith
  · intro hnt
    obtain ⟨x0, hx0⟩ := hnontriv hnt
    have hIpos : 0 < robMeas E := lt_of_lt_of_le hx0 (hδI x0)
    obtain ⟨xs, hxs⟩ := exists_eq_ciSup_of_finite (f := fun x => δ x ^ 2)
    rw [hhm, ← hxs]
    have := (hkey xs).1 hIpos
    linarith
