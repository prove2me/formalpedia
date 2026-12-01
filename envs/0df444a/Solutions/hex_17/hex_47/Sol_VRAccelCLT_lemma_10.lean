-- Prove2me | solution 1 for VRAccelCLT.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-12-01T04:39:54.534556+00:00
-- url     : https://prove2.me/submissions/55db023c-919a-4669-be5f-c45a6ad12823

import Definitions.hex_66.hex_6e.Def_VRAccelCLT_specRad

open Filter VRAccelCLT
open scoped Topology Matrix.Norms.L2Operator

private def reVector {n : Type*} (x : EuclideanSpace ℂ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => (x i).re)

private def imVector {n : Type*} (x : EuclideanSpace ℂ n) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 (fun i => (x i).im)

private theorem complex_norm_sq {n : Type*} [Fintype n] (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = ‖reVector x‖ ^ 2 + ‖imVector x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq x, EuclideanSpace.real_norm_sq_eq (reVector x),
    EuclideanSpace.real_norm_sq_eq (imVector x), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  change ‖x i‖ ^ 2 = (x i).re ^ 2 + (x i).im ^ 2
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

private theorem complexified_norm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    ‖A.map (algebraMap ℝ ℂ)‖ = ‖A‖ := by
  let C := A.map (algebraMap ℝ ℂ)
  let Tr := Matrix.toEuclideanCLM (n := n) (𝕜 := ℝ) A
  let Tc := Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) C
  have hr (z : EuclideanSpace ℂ n) :
      reVector (Tc z) = Tr (reVector z) := by
    ext i
    change ((Tc z).ofLp i).re = (Tr (reVector z)).ofLp i
    dsimp only [Tc, Tr]
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    change (∑ j, (↑(A i j) : ℂ) * z j).re = ∑ j, A i j * (z j).re
    simp [Complex.re_sum, Complex.mul_re]
  have hi (z : EuclideanSpace ℂ n) :
      imVector (Tc z) = Tr (imVector z) := by
    ext i
    change ((Tc z).ofLp i).im = (Tr (imVector z)).ofLp i
    dsimp only [Tc, Tr]
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
    change (∑ j, (↑(A i j) : ℂ) * z j).im = ∑ j, A i j * (z j).im
    simp [Complex.im_sum, Complex.mul_im]
  change ‖C‖ = ‖A‖
  apply le_antisymm
  · change ‖Tc‖ ≤ ‖A‖
    refine Tc.opNorm_le_bound (norm_nonneg _) fun z => ?_
    have h₁ := Tr.le_opNorm (reVector z)
    have h₂ := Tr.le_opNorm (imVector z)
    dsimp only [Tr] at h₁ h₂
    rw [Matrix.l2_opNorm_toEuclideanCLM] at h₁ h₂
    have h₁s := (sq_le_sq₀ (by positivity) (by positivity)).2 h₁
    have h₂s := (sq_le_sq₀ (by positivity) (by positivity)).2 h₂
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    rw [complex_norm_sq (Tc z), hr, hi, mul_pow, complex_norm_sq z, mul_add]
    simpa only [mul_pow] using add_le_add h₁s h₂s
  · change ‖Tr‖ ≤ ‖C‖
    refine Tr.opNorm_le_bound (norm_nonneg _) fun x => ?_
    let z : EuclideanSpace ℂ n := WithLp.toLp 2 (fun i => (x i : ℂ))
    have hzr : reVector z = x := by ext i; simp [reVector, z]
    have hzi : imVector z = 0 := by ext i; simp [imVector, z]
    have hz : ‖z‖ = ‖x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      simp [complex_norm_sq z, hzr, hzi]
    have hz' : ‖Tc z‖ = ‖Tr x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      simp [complex_norm_sq (Tc z), hr, hi, hzr, hzi]
    have hh := Tc.le_opNorm z
    change ‖Tc z‖ ≤ ‖C‖ * ‖z‖ at hh
    rwa [hz, hz'] at hh

theorem solution {n : Type*} [Fintype n] [DecidableEq n] (P : Matrix n n ℝ) :
    Tendsto (fun k : ℕ => ENNReal.ofReal (‖P ^ k‖ ^ (1 / (k : ℝ)))) atTop (𝓝 (specRad P)) ∧
    ∀ ι : ℝ, 0 < ι → ∃ c : ℝ, ∀ k : ℕ, 1 ≤ k →
      ‖P ^ k‖ ≤ c * ((specRad P).toReal + ι) ^ k := by
  let C := P.map (algebraMap ℝ ℂ)
  have hc (k : ℕ) : C ^ k = (P ^ k).map (algebraMap ℝ ℂ) :=
    (map_pow (algebraMap ℝ ℂ).mapMatrix P k).symm
  have hlim : Tendsto (fun k : ℕ => ENNReal.ofReal (‖P ^ k‖ ^ (1 / (k : ℝ)))) atTop
      (𝓝 (specRad P)) := by
    refine (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius C).congr fun k => ?_
    rw [hc, complexified_norm]
  have hfin : specRad P ≠ ⊤ := by
    by_cases hn : Nonempty n
    · exact ne_top_of_le_ne_top ENNReal.coe_ne_top (spectrum.spectralRadius_le_nnnorm (𝕜 := ℂ) C)
    · have : IsEmpty n := not_nonempty_iff.mp hn
      simp [specRad]
  have hreal : Tendsto (fun k : ℕ => ‖P ^ k‖ ^ (1 / (k : ℝ))) atTop (𝓝 (specRad P).toReal) := by
    refine ((ENNReal.continuousAt_toReal hfin).tendsto.comp hlim).congr fun k => ?_
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)
  refine ⟨hlim, ?_⟩
  intro ι hι
  let b := (specRad P).toReal + ι
  have hb : 0 < b := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hι
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hreal.eventually_lt_const (show (specRad P).toReal < b by
    dsimp [b]; linarith))
  let c := 1 + ∑ j ∈ Finset.range N, ‖P ^ j‖ / b ^ j
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨c, fun k hk => ?_⟩
  change ‖P ^ k‖ ≤ c * b ^ k
  by_cases hNk : N ≤ k
  · have hkN : 0 < k := by omega
    have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkN
    have hpowb : (b ^ k) ^ (1 / (k : ℝ)) = b := by
      rw [← Real.rpow_natCast_mul hb.le, mul_comm (k : ℝ), one_div_mul_cancel hkR.ne', Real.rpow_one]
    have hroot := hN k hNk
    have hkB : ‖P ^ k‖ ≤ b ^ k := by
      apply (Real.rpow_le_rpow_iff (norm_nonneg _) (by positivity) (one_div_pos.mpr hkR)).mp
      rw [hpowb]
      exact hroot.le
    exact hkB.trans (le_mul_of_one_le_left (by positivity) hc1)
  · have hmem : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hNk)
    have hle : ‖P ^ k‖ / b ^ k ≤ ∑ j ∈ Finset.range N, ‖P ^ j‖ / b ^ j :=
      Finset.single_le_sum (f := fun j => ‖P ^ j‖ / b ^ j) (fun _ _ => by positivity) hmem
    have hle' : ‖P ^ k‖ / b ^ k ≤ c := hle.trans (le_add_of_nonneg_left zero_le_one)
    exact (div_le_iff₀ (pow_pos hb _)).mp hle'
