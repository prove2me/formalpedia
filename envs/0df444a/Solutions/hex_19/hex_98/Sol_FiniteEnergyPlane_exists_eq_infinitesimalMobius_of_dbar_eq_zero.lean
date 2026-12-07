-- Prove2me | solution 1 for FiniteEnergyPlane.exists_eq_infinitesimalMobius_of_dbar_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-07T18:02:51.946723+00:00
-- url     : https://prove2.me/submissions/1bd59c39-58da-4285-abec-b1a0d2ee5fdf

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting
import Mathlib
import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Theorems.hex_79.hex_ec.Thm_FiniteEnergyPlane_disk_riemannHilbert_solvable
import Theorems.hex_72.hex_58.Thm_FiniteEnergyPlane_hasLoopWind_mul
import Theorems.hex_89.hex_a9.Thm_FiniteEnergyPlane_hasLoopWind_ccwLoop_pow



namespace FiniteEnergyPlane

open Metric Filter Topology
open scoped ContDiff Real

theorem kcs_hasLoopWind_const (c : ℂ) (hc : c ≠ 0) : HasLoopWind (fun _ => c) ((0 : ℕ) : ℤ) := by
  refine ⟨continuous_const, fun _ => rfl, fun _ => hc, fun _ => Complex.arg c, continuous_const,
    fun _ => ?_, by simp⟩
  exact (Complex.norm_mul_exp_arg_mul_I c).symm

theorem kcs_norm_ccwLoop (t : ℝ) : ‖ccwLoop 1 t‖ = 1 := by
  unfold ccwLoop
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I]; simp

theorem kcs_dbar_of_differentiable (f : ℂ → ℂ) (hf : Differentiable ℂ f) (z : ℂ) :
    ds f z + Complex.I * dt f z = 0 := by
  have h := ((hf z).hasFDerivAt).restrictScalars ℝ
  unfold ds dt
  rw [h.fderiv]
  simp only [ContinuousLinearMap.coe_restrictScalars']
  have hI : fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1 := by
    rw [show Complex.I = Complex.I • (1 : ℂ) by simp, map_smul, smul_eq_mul]; simp
  rw [hI, ← mul_assoc, Complex.I_mul_I]; ring

theorem kcs_re_im_sq (t : ℝ) :
    (ccwLoop 1 t).re * (ccwLoop 1 t).re + (ccwLoop 1 t).im * (ccwLoop 1 t).im = 1 := by
  have h := kcs_norm_ccwLoop t
  have h2 : Complex.normSq (ccwLoop 1 t) = 1 := by
    rw [Complex.normSq_eq_norm_sq, h]; norm_num
  rwa [Complex.normSq_apply] at h2

/-- Real-linear combinations of `1 - z²`, `i (1 + z²)` and `i z`: the kernel statement. -/
theorem exists_eq_infinitesimalMobius_of_dbar_eq_zero_aux (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hdbar : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z = 0)
    (hb : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) :
    ∃ a : Fin 3 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = a 0 • (1 - z ^ 2) +
      a 1 • (Complex.I * (1 + z ^ 2)) + a 2 • (Complex.I * z) := by
  classical
  have hφ : ContDiff ℝ ∞ (fun t : ℝ => Complex.I * ccwLoop 1 t) := by
    have hre : ContDiff ℝ ∞ (fun t : ℝ => ((2 * π * t : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)
    unfold ccwLoop
    exact contDiff_const.mul (contDiff_const.mul (Complex.contDiff_exp.comp
      (hre.mul contDiff_const)))
  have hwind : HasLoopWind (fun t : ℝ => Complex.I * ccwLoop 1 t) ((1 : ℕ) : ℤ) := by
    have h := hasLoopWind_mul (kcs_hasLoopWind_const Complex.I Complex.I_ne_zero)
      (hasLoopWind_ccwLoop_pow 1)
    simpa using h
  have hRH := disk_riemannHilbert_solvable (fun _ => (0 : ℂ →L[ℝ] ℂ)) contDiffOn_const
    (fun t : ℝ => Complex.I * ccwLoop 1 t) hφ 1 hwind
  dsimp only at hRH
  obtain ⟨bs, -, huniq⟩ := hRH.2.1
  -- the three model solutions
  set X : Fin 3 → ℂ → ℂ := ![fun z => 1 - z ^ 2, fun z => Complex.I * (1 + z ^ 2),
    fun z => Complex.I * z] with hXdef
  have hXd : ∀ j, Differentiable ℂ (X j) := by
    intro j; fin_cases j <;> simp [hXdef] <;> fun_prop
  have hXb : ∀ j t, ∃ r : ℝ, X j (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t) := by
    intro j t
    have h1 := kcs_re_im_sq t
    fin_cases j
    · refine ⟨-2 * (ccwLoop 1 t).im, ?_⟩
      simp only [hXdef]
      apply Complex.ext <;> simp [pow_two] <;>
        first | linear_combination -h1 | linear_combination h1 | linear_combination (0 : ℝ) * h1
    · refine ⟨2 * (ccwLoop 1 t).re, ?_⟩
      simp only [hXdef]
      apply Complex.ext <;> simp [pow_two] <;>
        first | linear_combination -h1 | linear_combination h1 | linear_combination (0 : ℝ) * h1
    · exact ⟨1, by simp [hXdef]⟩
  have hM : ∀ j, ∃ m : Fin (2 * 1 + 1) → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1,
      X j z = ∑ i, m i • bs i z := by
    intro j
    obtain ⟨m, hm, -⟩ := huniq (X j) ⟨((hXd j).contDiff.restrict_scalars ℝ).contDiffOn, fun z _ => by
      simpa using kcs_dbar_of_differentiable (X j) (hXd j) z, hXb j⟩
    exact ⟨m, hm⟩
  choose M hMeq using hM
  -- the coefficient map
  let E : (Fin 3 → ℝ) →ₗ[ℝ] (Fin (2 * 1 + 1) → ℝ) :=
    { toFun := fun d => ∑ j, d j • M j
      map_add' := fun d d' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c d => by simp [Finset.smul_sum, smul_smul] }
  have hEapp : ∀ d, E d = ∑ j, d j • M j := fun d => rfl
  have hcomb : ∀ d : Fin 3 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ∑ j, d j • X j z = ∑ i, E d i • bs i z := by
    intro d z hz
    simp only [hEapp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hMeq j z hz, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  have hEinj : Function.Injective E := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro d hd
    have h0 := hcomb d 0 (by simp)
    have hh := hcomb d (1 / 2) (by rw [mem_closedBall, dist_zero_right]; norm_num)
    rw [hd] at h0 hh
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, Fin.sum_univ_three, hXdef,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at h0 hh
    have h0r := congrArg Complex.re h0
    have h0i := congrArg Complex.im h0
    simp at h0r h0i
    have hhi := congrArg Complex.im hh
    simp [h0r, h0i] at hhi
    ext j; fin_cases j
    · exact h0r
    · exact h0i
    · simpa using hhi
  have hEsurj : Function.Surjective E :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp) (f := E)).mp hEinj
  obtain ⟨c, hc, -⟩ := huniq w ⟨hw, fun z hz => by simpa using hdbar z hz, hb⟩
  obtain ⟨d, hd⟩ := hEsurj c
  refine ⟨d, fun z hz => ?_⟩
  rw [hc z hz, ← hd, ← hcomb d z hz, Fin.sum_univ_three]
  simp [hXdef]

end FiniteEnergyPlane

open FiniteEnergyPlane

open Metric
open scoped ContDiff

theorem solution (w : ℂ → ℂ)
    (hw : ContDiffOn ℝ ∞ w (closedBall 0 1))
    (hdbar : ∀ z ∈ ball (0 : ℂ) 1, ds w z + Complex.I * dt w z = 0)
    (hb : ∀ t : ℝ, ∃ r : ℝ, w (ccwLoop 1 t) = r • (Complex.I * ccwLoop 1 t)) :
    ∃ a : Fin 3 → ℝ, ∀ z ∈ closedBall (0 : ℂ) 1, w z = a 0 • (1 - z ^ 2) +
      a 1 • (Complex.I * (1 + z ^ 2)) + a 2 • (Complex.I * z) :=
  exists_eq_infinitesimalMobius_of_dbar_eq_zero_aux w hw hdbar hb
