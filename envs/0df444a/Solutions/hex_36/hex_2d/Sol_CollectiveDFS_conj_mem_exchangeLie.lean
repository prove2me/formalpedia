-- Prove2me | solution 1 for CollectiveDFS.conj_mem_exchangeLie
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T00:00:47.283769+00:00
-- url     : https://prove2.me/submissions/ec07dd58-03e4-4adf-bfd1-4908c7de5cb2

import Mathlib
import Definitions.hex_b3.hex_f8.Def_CollectiveDFS_exchangeLie

open QAlgorithms CollectiveDFS

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma ad_iter_mem {n : ℕ} (A : Matrix (Qubits n) (Qubits n) ℂ)
    (hA : A ∈ exchangeLie n) :
    ∀ k : ℕ, ∀ B ∈ exchangeLie n,
      ((fun X => A * X - X * A)^[k]) B ∈ exchangeLie n := by
  intro k
  induction k with
  | zero => intro B hB; exact hB
  | succ k ih =>
    intro B hB
    rw [Function.iterate_succ_apply']
    exact (exchangeLie n).lie_mem hA (ih B hB)

private lemma ad_iter_eq_sum_choose {E : Type*} [Ring E] (a b : E) :
    ∀ k : ℕ, ((fun x => a * x - x * a)^[k]) b =
      ∑ i ∈ Finset.range (k + 1), (k.choose i) • (a ^ i * b * (-a) ^ (k - i)) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Finset.mul_sum, Finset.sum_mul]
    have h1 : (∑ i ∈ Finset.range (k + 1), a * (k.choose i • (a ^ i * b * (-a) ^ (k - i)))) =
        ∑ i ∈ Finset.range (k + 1), k.choose i • (a ^ (i + 1) * b * (-a) ^ (k - i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ']
    have h2 : -(∑ i ∈ Finset.range (k + 1), k.choose i • (a ^ i * b * (-a) ^ (k - i)) * a) =
        ∑ i ∈ Finset.range (k + 1), k.choose i • (a ^ i * b * (-a) ^ (k + 1 - i)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k + 1 - i = (k - i) + 1 := by omega
      rw [hsub, pow_succ]
      simp only [smul_mul_assoc, ← smul_neg, mul_neg, mul_assoc]
    rw [sub_eq_add_neg, h1, h2]
    rw [Finset.sum_range_succ' (f := fun i => (k + 1).choose i • (a ^ i * b * (-a) ^ (k + 1 - i)))]
    rw [Finset.sum_range_succ (f := fun i => k.choose i • (a ^ (i + 1) * b * (-a) ^ (k - i)))]
    rw [Finset.sum_range_succ' (f := fun i => k.choose i • (a ^ i * b * (-a) ^ (k + 1 - i)))]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.sub_zero, Nat.sub_self, pow_zero,
      one_mul, mul_one, one_smul]
    have hmid :
        (∑ i ∈ Finset.range k, k.choose i • (a ^ (i + 1) * b * (-a) ^ (k - i))) +
        (∑ i ∈ Finset.range k, k.choose (i + 1) • (a ^ (i + 1) * b * (-a) ^ (k + 1 - (i + 1)))) =
        ∑ i ∈ Finset.range k, (k + 1).choose (i + 1) • (a ^ (i + 1) * b * (-a) ^ (k + 1 - (i + 1))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : k + 1 - (i + 1) = k - i := Nat.succ_sub_succ k i
      rw [hs, Nat.choose_succ_succ, add_nsmul]
    rw [Finset.sum_range_succ (f := fun i => (k + 1).choose (i + 1) • (a ^ (i + 1) * b * (-a) ^ (k + 1 - (i + 1))))]
    simp only [Nat.choose_self, Nat.sub_self, pow_zero, mul_one, one_smul]
    rw [← hmid]
    abel

private lemma hadamard_hasSum {E : Type*} [NormedRing E] [NormedAlgebra ℝ E] [CompleteSpace E]
    (a b : E) :
    HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((fun x => a * x - x * a)^[k]) b)
      (NormedSpace.exp a * b * NormedSpace.exp (-a)) := by
  let f : ℕ → E := fun i => (i.factorial : ℝ)⁻¹ • (a ^ i * b)
  let g : ℕ → E := fun j => (j.factorial : ℝ)⁻¹ • (-a) ^ j
  have hf_sum : HasSum f (NormedSpace.exp a * b) := by
    have hs := (NormedSpace.expSeries_summable' (𝕂 := ℝ) a).hasSum
    let rMul : E →L[ℝ] E := (ContinuousLinearMap.mul ℝ E).flip b
    have h := hs.map rMul rMul.continuous
    have hval : rMul (∑' i : ℕ, (i.factorial : ℝ)⁻¹ • a ^ i) = NormedSpace.exp a * b := by
      change (∑' i : ℕ, (i.factorial : ℝ)⁻¹ • a ^ i) * b = NormedSpace.exp a * b
      rw [NormedSpace.exp_eq_tsum ℝ]
    have hs' : HasSum (fun i : ℕ => (i.factorial : ℝ)⁻¹ • a ^ i) (NormedSpace.exp a) := by
      simpa [NormedSpace.exp_eq_tsum ℝ, NormedSpace.expSeries_apply_eq] using hs
    have h' := hs'.map rMul rMul.continuous
    refine h'.congr_fun fun i => ?_
    change (i.factorial : ℝ)⁻¹ • (a ^ i * b) = ((i.factorial : ℝ)⁻¹ • a ^ i) * b
    rw [smul_mul_assoc]
  have hg_sum : HasSum g (NormedSpace.exp (-a)) := by
    have hs := (NormedSpace.expSeries_summable' (𝕂 := ℝ) (-a)).hasSum
    simpa [g, NormedSpace.exp_eq_tsum ℝ, NormedSpace.expSeries_apply_eq] using hs
  have hf_norm : Summable (fun i => ‖f i‖) := by
    have hbase : Summable (fun i : ℕ => ((i.factorial : ℝ)⁻¹ * ‖a‖ ^ i) * ‖b‖) :=
      (Real.summable_pow_div_factorial ‖a‖).mul_right ‖b‖ |>.congr fun i => by ring
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with i hi
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖(i.factorial : ℝ)⁻¹ • (a ^ i * b)‖
        = |(i.factorial : ℝ)⁻¹| * ‖a ^ i * b‖ := norm_smul _ _
      _ = (i.factorial : ℝ)⁻¹ * ‖a ^ i * b‖ := by
          rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ (i.factorial : ℝ)⁻¹ * (‖a ^ i‖ * ‖b‖) := by
          gcongr; exact norm_mul_le _ _
      _ ≤ (i.factorial : ℝ)⁻¹ * (‖a‖ ^ i * ‖b‖) := by
          gcongr; exact norm_pow_le' _ hi
      _ = ((i.factorial : ℝ)⁻¹ * ‖a‖ ^ i) * ‖b‖ := by ring
  have hg_norm : Summable (fun j => ‖g j‖) := by
    have hbase : Summable (fun j : ℕ => (j.factorial : ℝ)⁻¹ * ‖-a‖ ^ j) :=
      (Real.summable_pow_div_factorial ‖-a‖).congr fun j => by ring
    refine Summable.of_norm_bounded_eventually_nat hbase ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖(j.factorial : ℝ)⁻¹ • (-a) ^ j‖
        = |(j.factorial : ℝ)⁻¹| * ‖(-a) ^ j‖ := norm_smul _ _
      _ = (j.factorial : ℝ)⁻¹ * ‖(-a) ^ j‖ := by
          rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      _ ≤ (j.factorial : ℝ)⁻¹ * ‖-a‖ ^ j := by
          gcongr; exact norm_pow_le' _ hj
  have htsum := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
  rw [hf_sum.tsum_eq, hg_sum.tsum_eq] at htsum
  have hterm : ∀ k : ℕ,
      (∑ kl ∈ Finset.HasAntidiagonal.antidiagonal k, f kl.1 * g kl.2) =
        (k.factorial : ℝ)⁻¹ • ((fun x => a * x - x * a)^[k]) b := by
    intro k
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) k]
    rw [ad_iter_eq_sum_choose, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [f, g, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    have hch := Nat.choose_mul_factorial_mul_factorial hik
    have hchR : (k.choose i : ℝ) * (i.factorial : ℝ) * ((k - i).factorial : ℝ) = (k.factorial : ℝ) := by
      exact_mod_cast hch
    have hi_ne : (i.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
    have hki_ne : ((k - i).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - i))
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hi_ne, hki_ne, hk_ne]
    linarith
  have hnorm_iter : ∀ k : ℕ, ‖((fun x => a * x - x * a)^[k]) b‖ ≤ (2 * ‖a‖) ^ k * ‖b‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
      calc ‖a * ((fun x => a * x - x * a)^[k]) b - ((fun x => a * x - x * a)^[k]) b * a‖
          ≤ ‖a * ((fun x => a * x - x * a)^[k]) b‖ + ‖((fun x => a * x - x * a)^[k]) b * a‖ :=
            norm_sub_le _ _
        _ ≤ ‖a‖ * ‖((fun x => a * x - x * a)^[k]) b‖ + ‖((fun x => a * x - x * a)^[k]) b‖ * ‖a‖ :=
            add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
        _ = (2 * ‖a‖) * ‖((fun x => a * x - x * a)^[k]) b‖ := by ring
        _ ≤ (2 * ‖a‖) * ((2 * ‖a‖) ^ k * ‖b‖) := by gcongr
  have hsumm : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((fun x => a * x - x * a)^[k]) b) := by
    have hbase : Summable (fun k : ℕ => ((2 * ‖a‖) ^ k / (k.factorial : ℝ)) * ‖b‖) :=
      (Real.summable_pow_div_factorial (2 * ‖a‖)).mul_right ‖b‖
    refine Summable.of_norm_bounded hbase fun k => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
    calc (k.factorial : ℝ)⁻¹ * ‖((fun x => a * x - x * a)^[k]) b‖
        ≤ (k.factorial : ℝ)⁻¹ * ((2 * ‖a‖) ^ k * ‖b‖) := by gcongr; exact hnorm_iter k
      _ = ((2 * ‖a‖) ^ k / (k.factorial : ℝ)) * ‖b‖ := by ring
  simp_rw [hterm] at htsum
  rw [htsum]
  exact hsumm.hasSum

theorem solution (n : ℕ) (H K : Matrix (Qubits n) (Qubits n) ℂ)
    (hH : Complex.I • H ∈ exchangeLie n) (hK : Complex.I • K ∈ exchangeLie n) (t : ℝ) :
    Complex.I • (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * K *
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) ∈ exchangeLie n := by
  set A : Matrix (Qubits n) (Qubits n) ℂ := (-t : ℝ) • (Complex.I • H)
  set B : Matrix (Qubits n) (Qubits n) ℂ := Complex.I • K
  have hA : A ∈ exchangeLie n := (exchangeLie n).smul_mem (-t) hH
  have hB : B ∈ exchangeLie n := hK
  have hA_eq : (-(Complex.I * (t : ℂ))) • H = A := by
    change (-(Complex.I * (t : ℂ))) • H = (-t : ℝ) • (Complex.I • H)
    rw [← algebraMap_smul ℂ (-t), smul_smul]
    congr 1
    simp [Complex.coe_algebraMap]
    ring
  have hnegA_eq : (Complex.I * (t : ℂ)) • H = -A := by
    rw [← hA_eq, neg_smul, neg_neg]
  have hgoal_eq :
      Complex.I • (NormedSpace.exp ((-(Complex.I * (t : ℂ))) • H) * K *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) =
      NormedSpace.exp A * B * NormedSpace.exp (-A) := by
    rw [hA_eq, hnegA_eq]
    simp only [B, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [hgoal_eq]
  let E := EuclideanSpace ℂ (Qubits n) →L[ℂ] EuclideanSpace ℂ (Qubits n)
  let eAlg : Matrix (Qubits n) (Qubits n) ℂ ≃ₐ[ℂ] E := Matrix.toEuclideanCLM.toAlgEquiv
  let eR : Matrix (Qubits n) (Qubits n) ℂ ≃L[ℝ] E :=
    (eAlg.toLinearEquiv.restrictScalars ℝ).toContinuousLinearEquiv
  have heR_mul : ∀ M N, eR (M * N) = eR M * eR N := fun M N => map_mul eAlg M N
  have heR_pow : ∀ (M : Matrix (Qubits n) (Qubits n) ℂ) (k : ℕ), eR (M ^ k) = (eR M) ^ k :=
    fun M k => map_pow eAlg M k
  have heR_exp : ∀ M : Matrix (Qubits n) (Qubits n) ℂ,
      eR (NormedSpace.exp M) = NormedSpace.exp (eR M) := by
    intro M
    have hsE : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • (eR M) ^ k) (NormedSpace.exp (eR M)) := by
      simpa [NormedSpace.exp_eq_tsum ℝ, NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable' (𝕂 := ℝ) (eR M)).hasSum
    have hsM : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • M ^ k) (eR.symm (NormedSpace.exp (eR M))) := by
      have h := hsE.map eR.symm.toLinearMap eR.symm.continuous
      refine h.congr_fun fun k => ?_
      change (k.factorial : ℝ)⁻¹ • M ^ k = eR.symm ((k.factorial : ℝ)⁻¹ • (eR M) ^ k)
      rw [← heR_pow, map_smul, ContinuousLinearEquiv.symm_apply_apply]
    have hexpM : NormedSpace.exp M = eR.symm (NormedSpace.exp (eR M)) := by
      rw [NormedSpace.exp_eq_tsum ℝ]
      exact hsM.tsum_eq
    rw [hexpM, ContinuousLinearEquiv.apply_symm_apply]
  have had_iter : ∀ k : ℕ,
      ((fun x => eR A * x - x * eR A)^[k]) (eR B) =
        eR (((fun X => A * X - X * A)^[k]) B) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_sub, heR_mul, heR_mul]
  have hs_E := hadamard_hasSum (eR A) (eR B)
  have hs_mat : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ • ((fun X => A * X - X * A)^[k]) B)
      (NormedSpace.exp A * B * NormedSpace.exp (-A)) := by
    have h := hs_E.map eR.symm.toLinearMap eR.symm.continuous
    change HasSum _ (eR.symm (NormedSpace.exp (eR A) * eR B * NormedSpace.exp (-(eR A)))) at h
    have htarget : eR.symm (NormedSpace.exp (eR A) * eR B * NormedSpace.exp (-(eR A))) =
        NormedSpace.exp A * B * NormedSpace.exp (-A) := by
      apply eR.injective
      rw [ContinuousLinearEquiv.apply_symm_apply, heR_mul, heR_mul, heR_exp, heR_exp, map_neg]
    rw [htarget] at h
    refine h.congr_fun fun k => ?_
    change (k.factorial : ℝ)⁻¹ • ((fun X => A * X - X * A)^[k]) B =
      eR.symm ((k.factorial : ℝ)⁻¹ • ((fun x => eR A * x - x * eR A)^[k]) (eR B))
    rw [had_iter, map_smul, ContinuousLinearEquiv.symm_apply_apply]
  let S : Submodule ℝ (Matrix (Qubits n) (Qubits n) ℂ) := (exchangeLie n).toSubmodule
  have hclosed : IsClosed (S : Set (Matrix (Qubits n) (Qubits n) ℂ)) :=
    S.closed_of_finiteDimensional
  have hmem_partial : ∀ s : Finset ℕ,
      (∑ k ∈ s, (k.factorial : ℝ)⁻¹ • ((fun X => A * X - X * A)^[k]) B) ∈ S := by
    intro s
    refine S.sum_mem fun k _ => S.smul_mem _ ?_
    exact ad_iter_mem A hA k B hB
  exact hclosed.mem_of_tendsto hs_mat (Filter.Eventually.of_forall hmem_partial)
