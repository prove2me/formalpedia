-- Prove2me | solution 1 for EthierKurtz.SMI.canon_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:53:54.204014+00:00
-- url     : https://prove2.me/submissions/0eb78e96-bd74-4f54-9616-f67fc4befe3a

import Mathlib
import Definitions.hex_8e.hex_92.Def_EthierKurtz_SMI_Canon
import Theorems.hex_4b.hex_14.Thm_EthierKurtz_SMI_mixing_cov_bound
import Theorems.hex_2f.hex_61.Thm_EthierKurtz_SMI_maximal_sq_le
import Theorems.hex_7b.hex_c7.Thm_EthierKurtz_SMI_canon_condExp_shift

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.SMI.TailAux

set_option quotPrecheck false in
local notation "𝓕[" j "]" =>
  (⨆ i : {i : ℤ // i ≤ j}, MeasurableSpace.comap (fun x : ℤ → ℝ => x i.val) inferInstance :
    MeasurableSpace (ℤ → ℝ))

lemma Fp_le (j : ℤ) : 𝓕[j] ≤ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)) :=
  iSup_le fun i => (measurable_pi_apply i.val).comap_le

lemma Fp_mono {j j' : ℤ} (h : j ≤ j') : 𝓕[j] ≤ 𝓕[j'] :=
  iSup_le fun i => le_iSup_of_le (⟨i.val, i.2.trans h⟩ : {i : ℤ // i ≤ j'}) le_rfl

lemma meas_coord_Fp {i j : ℤ} (h : i ≤ j) : Measurable[𝓕[j]] (fun x : ℤ → ℝ => x i) := by
  rw [measurable_iff_comap_le]
  exact le_iSup_of_le (⟨i, h⟩ : {i : ℤ // i ≤ j}) le_rfl

lemma measurable_sh (k : ℕ) : Measurable (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma map_shiftN (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ) :
    Measure.map (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) μ = μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (fun (x : ℤ → ℝ) (i : ℤ) => x (i + ((k + 1 : ℕ) : ℤ))) =
        (fun (x : ℤ → ℝ) (i : ℤ) => x (i + k)) ∘ (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) := by
      ext x i; simp only [Function.comp_apply]; congr 1; push_cast; ring
    have hB : Measurable (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    rw [h1, ← Measure.map_map (measurable_sh k) hB, hshift, ih]

lemma integral_sh (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (k : ℕ)
    (g : (ℤ → ℝ) → ℝ) (hg : AEStronglyMeasurable g μ) :
    ∫ x, g (fun i => x (i + k)) ∂μ = ∫ x, g x ∂μ := by
  have h := integral_map (μ := μ) (measurable_sh k).aemeasurable
    (f := g) (by rw [map_shiftN μ hshift k]; exact hg)
  rw [map_shiftN μ hshift k] at h
  exact h.symm

lemma eLpNorm_coord (μ : Measure (ℤ → ℝ))
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ) (l : ℕ) (p : ℝ≥0∞) :
    eLpNorm (fun x : ℤ → ℝ => x l) p μ = eLpNorm (fun x : ℤ → ℝ => x 0) p μ := by
  have h := eLpNorm_map_measure (μ := μ) (f := fun (x : ℤ → ℝ) (i : ℤ) => x (i + l))
    (g := fun x : ℤ → ℝ => x 0) (p := p)
    (by rw [map_shiftN μ hshift l]; exact (measurable_pi_apply 0).aestronglyMeasurable)
    (measurable_sh l).aemeasurable
  rw [map_shiftN μ hshift l] at h
  rw [h]
  congr 1
  ext x; simp

lemma cov_abs (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ) (h : CanonHyp μ δ) (l : ℕ) :
    ∫ x, |x 0 * (μ[fun x : ℤ → ℝ => x l | 𝓕[0]]) x| ∂μ ≤
      4 * (1 + 1 / δ) * (eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ).toReal ^ 2 *
        ((stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k) ((2 + δ) / (1 + δ)) l).toReal) ^
          (δ / (1 + δ)) := by
  obtain ⟨hshift, hcent, hδ, hmom, hmix⟩ := h
  set g := μ[fun x : ℤ → ℝ => x l | 𝓕[0]] with hg_def
  have hgm : StronglyMeasurable[𝓕[0]] g := stronglyMeasurable_condExp
  set Z : (ℤ → ℝ) → ℝ := fun x => if 0 ≤ x 0 * g x then x 0 else - x 0 with hZ_def
  have hZm : Measurable[𝓕[0]] Z := by
    refine Measurable.ite ?_ (meas_coord_Fp le_rfl) (meas_coord_Fp le_rfl).neg
    exact measurableSet_le measurable_const ((meas_coord_Fp le_rfl).mul hgm.measurable)
  have hZabs : ∀ x, |Z x| = |x 0| := by
    intro x; simp only [hZ_def]; split_ifs <;> simp
  have hZg : ∀ x, Z x * g x = |x 0 * g x| := by
    intro x; simp only [hZ_def]; split_ifs with hh
    · exact (abs_of_nonneg hh).symm
    · rw [abs_of_neg (not_le.mp hh)]; ring
  have hr2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hZmeas : Measurable Z := hZm.mono (Fp_le 0) le_rfl
  have hZLr : MemLp Z (ENNReal.ofReal (2 + δ)) μ :=
    MemLp.of_le (hmom 0) hZmeas.aestronglyMeasurable (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, hZabs, le_refl])
  have hZnorm : eLpNorm Z (ENNReal.ofReal (2 + δ)) μ =
      eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ :=
    eLpNorm_congr_norm_ae (Eventually.of_forall fun x => by simp [Real.norm_eq_abs, hZabs])
  have hint : Integrable (Z * fun x : ℤ → ℝ => x l) μ :=
    (hZLr.mono_exponent hr2).integrable_mul ((hmom l).mono_exponent hr2)
  have hlint : Integrable (fun x : ℤ → ℝ => x l) μ :=
    memLp_one_iff_integrable.1 ((hmom l).mono_exponent (le_trans one_le_two hr2))
  have hpull := condExp_mul_of_stronglyMeasurable_left (m := 𝓕[0]) hZm.stronglyMeasurable hint hlint
  have heq : ∫ x, |x 0 * g x| ∂μ = ∫ x, Z x * x l ∂μ := by
    calc ∫ x, |x 0 * g x| ∂μ = ∫ x, (Z * g) x ∂μ := by simp [hZg]
      _ = ∫ x, (μ[Z * fun x : ℤ → ℝ => x l | 𝓕[0]]) x ∂μ := integral_congr_ae hpull.symm
      _ = ∫ x, (Z * fun x : ℤ → ℝ => x l) x ∂μ := integral_condExp (Fp_le 0)
      _ = _ := rfl
  have hcov := EthierKurtz.SMI.mixing_cov_bound μ (fun k (x : ℤ → ℝ) => x k)
    (fun k => measurable_pi_apply k) δ hδ l (hmom l) Z hZm hZLr
  simp only [] at hcov
  rw [hcent l, mul_zero, sub_zero, hZnorm, eLpNorm_coord μ hshift l] at hcov
  rw [heq]
  calc _ ≤ |∫ x, Z x * x l ∂μ| := le_abs_self _
    _ ≤ _ := hcov
    _ = _ := by ring

lemma shift_abs (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ]
    (hshift : Measure.map (fun (x : ℤ → ℝ) (k : ℤ) => x (k + 1)) μ = μ)
    (hint : ∀ k : ℤ, Integrable (fun x : ℤ → ℝ => x k) μ) (s l : ℕ) :
    ∫ x, |x s * (μ[fun x : ℤ → ℝ => x ((l : ℤ) + s) | 𝓕[(s : ℤ)]]) x| ∂μ =
      ∫ x, |x 0 * (μ[fun x : ℤ → ℝ => x l | 𝓕[0]]) x| ∂μ := by
  have h := EthierKurtz.SMI.canon_condExp_shift μ hshift s 0 (fun x => x l) (hint l)
  rw [zero_add] at h
  have hg : StronglyMeasurable[𝓕[0]] (μ[fun x : ℤ → ℝ => x l | 𝓕[0]]) :=
    stronglyMeasurable_condExp
  rw [← integral_sh μ hshift s (fun x => |x 0 * (μ[fun x : ℤ → ℝ => x l | 𝓕[0]]) x|)
    (((measurable_pi_apply 0).mul (hg.measurable.mono (Fp_le 0) le_rfl)).abs.aestronglyMeasurable)]
  refine integral_congr_ae ?_
  filter_upwards [h] with x hx
  simp only [zero_add]

  rw [hx]

lemma max_bound (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ) (h : CanonHyp μ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      ∫ x, (Finset.range (M + 1)).sup' Finset.nonempty_range_add_one
        (fun j => (∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) ^ 2) ∂μ ≤ C * M := by
  have hcov := cov_abs μ δ h
  obtain ⟨hshift, hcent, hδ, hmom, hmix⟩ := h
  set K := 4 * (1 + 1 / δ) *
    (eLpNorm (fun x : ℤ → ℝ => x 0) (ENNReal.ofReal (2 + δ)) μ).toReal ^ 2 with hK_def
  set φ : ℕ → ℝ := fun l => ((stationaryLpMixing μ (fun k (x : ℤ → ℝ) => x k)
    ((2 + δ) / (1 + δ)) l).toReal) ^ (δ / (1 + δ)) with hφ_def
  have hφsum : Summable φ := by
    refine (ENNReal.summable_toReal hmix.ne).congr fun l => ?_
    simp only [φ]; rw [ENNReal.toReal_rpow]
  have hφnn : ∀ l, 0 ≤ φ l := fun l => Real.rpow_nonneg ENNReal.toReal_nonneg _
  have hK : 0 ≤ K := by positivity
  have hφsum' : Summable (fun i => φ (i + 1)) := (summable_nat_add_iff 1).mpr hφsum
  set S' := ∑' i, φ (i + 1) with hS'_def
  have hS' : 0 ≤ S' := tsum_nonneg fun i => hφnn _
  have hx2 : 0 ≤ ∫ x, x 0 ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  refine ⟨8 * ∫ x, x 0 ^ 2 ∂μ + 24 * (K * S'), by positivity, fun M => ?_⟩
  set X : ℕ → (ℤ → ℝ) → ℝ := fun k x => x ((k : ℤ) + 1) with hX
  let ℱ : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℤ → ℝ)) :=
    { seq := fun k => 𝓕[(k : ℤ) + 1]
      mono' := fun a b hab => Fp_mono (by have : (a : ℤ) ≤ b := by exact_mod_cast hab
                                          linarith)
      le' := fun k => Fp_le _ }
  have hadapt : ∀ k, Measurable[ℱ k] (X k) := fun k => meas_coord_Fp le_rfl
  have hr2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hint : ∀ k : ℤ, Integrable (fun x : ℤ → ℝ => x k) μ := fun k =>
    memLp_one_iff_integrable.1 ((hmom k).mono_exponent (le_trans one_le_two hr2))
  have hL2 : ∀ k, MemLp (X k) 2 μ := fun k => (hmom _).mono_exponent hr2
  have hmax := EthierKurtz.SMI.maximal_sq_le μ ℱ X hadapt hL2 M
  refine hmax.trans ?_
  have h1 : ∀ k, ∫ x, X k x ^ 2 ∂μ = ∫ x, x 0 ^ 2 ∂μ := by
    intro k
    have := integral_sh μ hshift (k + 1) (fun x => x 0 ^ 2)
      ((measurable_pi_apply 0).pow_const 2).aestronglyMeasurable
    rw [← this]
    congr 1; ext x; simp [X]
  have h2 : ∀ k, ∫ x, |X k x * (μ[fun ω' => ∑ j ∈ Finset.Ico (k + 1) M, X j ω' | ℱ k]) x| ∂μ
      ≤ K * S' := by
    intro k
    have hfun : (fun ω' => ∑ j ∈ Finset.Ico (k + 1) M, X j ω') = ∑ j ∈ Finset.Ico (k + 1) M, X j := by
      ext ω'; simp [Finset.sum_apply]
    have hsum := condExp_finsetSum (μ := μ) (s := Finset.Ico (k + 1) M) (f := fun j => X j)
      (fun j _ => (hL2 j).integrable one_le_two) (ℱ k)
    have hprod : ∀ j, Integrable (fun x => |X k x * (μ[X j | ℱ k]) x|) μ := fun j =>
      ((hL2 k).integrable_mul (MemLp.condExp one_le_two (hL2 j))).abs
    rw [hfun]
    calc ∫ x, |X k x * (μ[∑ j ∈ Finset.Ico (k + 1) M, X j | ℱ k]) x| ∂μ
        ≤ ∫ x, ∑ j ∈ Finset.Ico (k + 1) M, |X k x * (μ[X j | ℱ k]) x| ∂μ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _)
            (integrable_finsetSum _ fun j _ => hprod j) ?_
          filter_upwards [hsum] with x hx
          rw [hx, Finset.sum_apply, Finset.mul_sum]
          exact Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.Ico (k + 1) M, ∫ x, |X k x * (μ[X j | ℱ k]) x| ∂μ :=
          integral_finsetSum _ fun j _ => hprod j
      _ = ∑ i ∈ Finset.range (M - (k + 1)), ∫ x, |X k x * (μ[X (k + 1 + i) | ℱ k]) x| ∂μ :=
          Finset.sum_Ico_eq_sum_range _ _ _
      _ = ∑ i ∈ Finset.range (M - (k + 1)),
            ∫ x, |x 0 * (μ[fun x : ℤ → ℝ => x ((i + 1 : ℕ) : ℤ) | 𝓕[0]]) x| ∂μ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          have := shift_abs μ hshift hint (k + 1) (i + 1)
          have e1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
          have e2 : ((i + 1 : ℕ) : ℤ) + ((k + 1 : ℕ) : ℤ) = ((k + 1 + i : ℕ) : ℤ) + 1 := by
            push_cast; ring
          rw [e2, e1] at this
          exact this
      _ ≤ ∑ i ∈ Finset.range (M - (k + 1)), K * φ (i + 1) :=
          Finset.sum_le_sum fun i _ => hcov (i + 1)
      _ ≤ K * S' := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hφsum'.sum_le_tsum _ (fun i _ => hφnn _)) hK
  have hA : ∑ k ∈ Finset.range M, ∫ x, X k x ^ 2 ∂μ = ∑ k ∈ Finset.range M, ∫ x, x 0 ^ 2 ∂μ :=
    Finset.sum_congr rfl fun k _ => h1 k
  have hB : ∑ k ∈ Finset.range M,
      ∫ x, |X k x * (μ[fun ω' => ∑ j ∈ Finset.Ico (k + 1) M, X j ω' | ℱ k]) x| ∂μ ≤
      ∑ k ∈ Finset.range M, K * S' := Finset.sum_le_sum fun k _ => h2 k
  rw [hA]
  have hC : ∑ k ∈ Finset.range M, ∫ x, x 0 ^ 2 ∂μ + 0 = (M : ℝ) * ∫ x, x 0 ^ 2 ∂μ := by
    simp [Finset.sum_const]
  have hD : ∑ k ∈ Finset.range M, K * S' = (M : ℝ) * (K * S') := by simp [Finset.sum_const]
  rw [hD] at hB
  nlinarith

end EthierKurtz.SMI.TailAux

open EthierKurtz EthierKurtz.SMI EthierKurtz.SMI.TailAux in
theorem solution (μ : Measure (ℤ → ℝ)) [IsProbabilityMeasure μ] (δ : ℝ)
    (h : CanonHyp μ δ) (ε : ℝ) (hε : 0 < ε) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ≥0, ∃ N : ℕ, ∀ n, N ≤ n →
      μ {x | ∃ t, T ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |canonX n t x|} ≤ ENNReal.ofReal η := by
  obtain ⟨C, hC, hmax⟩ := max_bound μ δ h
  obtain ⟨hshift, hcent, hδ, hmom, hmix⟩ := h
  set Mx : ℕ → (ℤ → ℝ) → ℝ := fun M x => (Finset.range (M + 1)).sup'
    Finset.nonempty_range_add_one (fun j => (∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) ^ 2) with hMx
  have hr2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal (by linarith)
  have hSL2 : ∀ j : ℕ, MemLp (fun x : ℤ → ℝ => ∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) 2 μ :=
    fun j => memLp_finsetSum _ fun k _ => (hmom _).mono_exponent hr2
  have hSmeas : ∀ j : ℕ, Measurable (fun x : ℤ → ℝ => ∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) :=
    fun j => Finset.measurable_sum _ fun k _ => measurable_pi_apply _
  have hle_Mx : ∀ M j (x : ℤ → ℝ), j ≤ M → (∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) ^ 2 ≤ Mx M x :=
    fun M j x hj => Finset.le_sup'_of_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hj)) le_rfl
  have hMxnn : ∀ M x, 0 ≤ Mx M x := fun M x => (sq_nonneg _).trans (hle_Mx M 0 x (Nat.zero_le _))
  have hMxint : ∀ M, Integrable (Mx M) μ := by
    intro M
    refine Integrable.mono' (integrable_finsetSum (Finset.range (M + 1))
      fun j _ => (hSL2 j).integrable_sq) ?_ ?_
    · exact (Finset.measurable_range_sup'' fun j _ => (hSmeas j).pow_const 2).aestronglyMeasurable
    · refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hMxnn M x)]
      refine Finset.sup'_le _ _ fun j hj => ?_
      exact Finset.single_le_sum (f := fun j => (∑ k ∈ Finset.range j, x ((k : ℤ) + 1)) ^ 2)
        (fun i _ => sq_nonneg _) hj
  have hcheb : ∀ M (y : ℝ), 0 < y → μ {x | y ≤ Mx M x} ≤ ENNReal.ofReal (C * M / y) := by
    intro M y hy
    have h1 := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall (hMxnn M)) (hMxint M) y
    have h2 : μ.real {x | y ≤ Mx M x} ≤ C * M / y := by
      rw [le_div_iff₀ hy]; nlinarith [hmax M]
    rw [← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal h2
  -- the summable majorant
  set g : ℕ → ℝ := fun i => C / ε ^ 2 / (1 + (i : ℝ)) ^ 2 with hg_def
  have hgnn : ∀ i, 0 ≤ g i := fun i => by positivity
  have hgsum : Summable g := by
    have h1 : Summable (fun i : ℕ => 1 / ((i + 1 : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
    refine (h1.mul_left (C / ε ^ 2)).congr fun i => ?_
    simp only [g]; push_cast; ring
  have hGne : ∑' i, ENNReal.ofReal (g i) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hgnn hgsum]; exact ENNReal.ofReal_ne_top
  obtain ⟨I, hI⟩ := ((ENNReal.tendsto_sum_nat_add _ hGne).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
  refine ⟨(I : ℝ≥0), 0, fun n _ => ?_⟩
  set m : ℝ := ((n + 1 : ℕ) : ℝ) with hm
  have hm1 : (1 : ℝ) ≤ m := by simp [m]
  have hm0 : (0 : ℝ) < m := by linarith
  set A : ℕ → Set (ℤ → ℝ) := fun i =>
    {x | ε ^ 2 * (1 + (i : ℝ)) ^ 4 * m ≤ Mx ⌊m * ((i : ℝ) + 1)⌋₊ x} with hA
  have hAμ : ∀ i, μ (A i) ≤ ENNReal.ofReal (g i) := by
    intro i
    have ha : (1 : ℝ) ≤ 1 + (i : ℝ) := by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
    have hy : 0 < ε ^ 2 * (1 + (i : ℝ)) ^ 4 * m := by positivity
    refine (hcheb _ _ hy).trans (ENNReal.ofReal_le_ofReal ?_)
    have hfl : (⌊m * ((i : ℝ) + 1)⌋₊ : ℝ) ≤ m * ((i : ℝ) + 1) :=
      Nat.floor_le (by positivity)
    simp only [g]
    rw [div_le_div_iff₀ hy (by positivity)]
    have e : C / ε ^ 2 * (ε ^ 2 * (1 + (i : ℝ)) ^ 4 * m) = C * m * (1 + (i : ℝ)) ^ 4 := by
      field_simp
    rw [e]
    have h3 : (1 + (i : ℝ)) ^ 3 ≤ (1 + (i : ℝ)) ^ 4 :=
      pow_le_pow_right₀ ha (by norm_num)
    calc C * ↑⌊m * (↑i + 1)⌋₊ * (1 + ↑i) ^ 2 ≤ C * (m * ((i : ℝ) + 1)) * (1 + ↑i) ^ 2 := by
          gcongr
      _ = C * m * (1 + (i : ℝ)) ^ 3 := by ring
      _ ≤ C * m * (1 + (i : ℝ)) ^ 4 := by gcongr
  have hsub : {x | ∃ t, (I : ℝ≥0) ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |canonX n t x|} ⊆
      ⋃ k, A (k + I) := by
    rintro x ⟨t, hIt, hx⟩
    have ht0 : (0 : ℝ) ≤ t := t.2
    have hIt' : (I : ℝ) ≤ t := by exact_mod_cast hIt
    set i := ⌊(t : ℝ)⌋₊ with hi
    have hIi : I ≤ i := Nat.le_floor hIt'
    have hit : (i : ℝ) ≤ t := Nat.floor_le ht0
    have hti : (t : ℝ) < i + 1 := Nat.lt_floor_add_one _
    refine Set.mem_iUnion.2 ⟨i - I, ?_⟩
    rw [Nat.sub_add_cancel hIi]
    simp only [hA, Set.mem_ofPred_eq]
    set L := ⌊m * (t : ℝ)⌋₊ with hL
    have hLM : L ≤ ⌊m * ((i : ℝ) + 1)⌋₊ := Nat.floor_le_floor (by nlinarith)
    refine le_trans ?_ (hle_Mx _ L x hLM)
    set S := ∑ k ∈ Finset.range L, x ((k : ℤ) + 1) with hS
    have hcX : canonX n t x = (Real.sqrt m)⁻¹ * S := rfl
    have hsq : 0 < Real.sqrt m := Real.sqrt_pos.2 hm0
    rw [hcX, abs_mul, abs_inv, abs_of_pos hsq] at hx
    have hx' : Real.sqrt m * (ε * (1 + (t : ℝ)) ^ 2) ≤ |S| := by
      rw [inv_mul_eq_div, le_div_iff₀ hsq] at hx; linarith
    have hx'' : (Real.sqrt m * (ε * (1 + (t : ℝ)) ^ 2)) ^ 2 ≤ S ^ 2 := by
      rw [← sq_abs S]; exact pow_le_pow_left₀ (by positivity) hx' 2
    have e : (Real.sqrt m * (ε * (1 + (t : ℝ)) ^ 2)) ^ 2 = ε ^ 2 * (1 + (t : ℝ)) ^ 4 * m := by
      rw [mul_pow, Real.sq_sqrt hm0.le]; ring
    rw [e] at hx''
    refine le_trans ?_ hx''
    have h4 : (1 + (i : ℝ)) ^ 4 ≤ (1 + (t : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) (by linarith) 4
    gcongr
  calc μ {x | ∃ t, (I : ℝ≥0) ≤ t ∧ ε * (1 + (t : ℝ)) ^ 2 ≤ |canonX n t x|}
      ≤ μ (⋃ k, A (k + I)) := measure_mono hsub
    _ ≤ ∑' k, μ (A (k + I)) := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal (g (k + I)) := ENNReal.tsum_le_tsum fun k => hAμ _
    _ ≤ ENNReal.ofReal η := (hI : _ < _).le
