-- Prove2me | solution 1 for CumulantFermion.lemma_4_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:01:49.899808+00:00
-- url     : https://prove2.me/submissions/137fff99-c930-45a4-b358-8e6caeac6ac9

import Mathlib
import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green
import Definitions.hex_bc.hex_e2.Def_CumulantFermion_DetBound
import Theorems.hex_4e.hex_03.Thm_CumulantFermion_lemma_4_10

set_option autoImplicit false

open CumulantFermion MeasureTheory

namespace L47Aux

/-- The Ornstein–Uhlenbeck profile `s ↦ √(2b) e^{b(s−τ)} 1_{s ≤ τ}`. -/
noncomputable def ouF (b τ : ℝ) : ℝ → ℂ := fun s =>
  if s ≤ τ then ((Real.sqrt (2 * b) * Real.exp (b * (s - τ)) : ℝ) : ℂ) else 0

lemma ouF_meas (b τ : ℝ) : AEStronglyMeasurable (ouF b τ) volume := by
  unfold ouF
  refine (Measurable.ite measurableSet_Iic ?_ measurable_const).aestronglyMeasurable
  fun_prop

lemma ouF_sq (b τ : ℝ) (hb : 0 < b) : (fun s => ‖ouF b τ s‖ ^ 2) =
    Set.indicator (Set.Iic τ) (fun s => 2 * b * Real.exp (-(2 * b * τ)) * Real.exp ((2 * b) * s)) := by
  funext s
  unfold ouF
  by_cases hs : s ≤ τ
  · rw [if_pos hs, Set.indicator_of_mem (Set.mem_Iic.mpr hs), Complex.norm_real, Real.norm_eq_abs,
      sq_abs, mul_pow, Real.sq_sqrt (by linarith), sq, ← Real.exp_add, mul_assoc (2 * b),
      ← Real.exp_add]
    have : b * (s - τ) + b * (s - τ) = -(2 * b * τ) + 2 * b * s := by ring
    rw [this]
  · rw [if_neg hs, Set.indicator_of_notMem (by simpa using hs)]
    simp

lemma ouF_memLp (b τ : ℝ) (hb : 0 < b) : MemLp (ouF b τ) 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm (ouF_meas b τ), ouF_sq b τ hb,
    integrable_indicator_iff measurableSet_Iic]
  exact (integrableOn_exp_mul_Iic (by linarith) τ).const_mul _

/-- The Ornstein–Uhlenbeck vector in `L²(ℝ)`. -/
noncomputable def ou (b : ℝ) (hb : 0 < b) (τ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (ouF_memLp b τ hb).toLp (ouF b τ)

lemma inner_ou (b : ℝ) (hb : 0 < b) (τ τ' : ℝ) (hττ : τ ≤ τ') :
    inner ℂ (ou b hb τ) (ou b hb τ') = ((Real.exp (-(b * (τ' - τ))) : ℝ) : ℂ) := by
  unfold ou
  rw [L2.inner_def]
  have h1 := (ouF_memLp b τ hb).coeFn_toLp
  have h2 := (ouF_memLp b τ' hb).coeFn_toLp
  rw [integral_congr_ae (h1.mp (h2.mono fun s hs2 hs1 => by rw [hs1, hs2]))]
  have hpt : ∀ s, inner ℂ (ouF b τ s) (ouF b τ' s) =
      ((Set.indicator (Set.Iic τ)
        (fun s => 2 * b * Real.exp (-(b * (τ + τ'))) * Real.exp ((2 * b) * s)) s : ℝ) : ℂ) := by
    intro s
    unfold ouF
    by_cases hs : s ≤ τ
    · rw [if_pos hs, if_pos (le_trans hs hττ), Set.indicator_of_mem (Set.mem_Iic.mpr hs)]
      rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul]
      congr 1
      have h2b : Real.sqrt (2 * b) * Real.sqrt (2 * b) = 2 * b := Real.mul_self_sqrt (by linarith)
      calc Real.sqrt (2 * b) * Real.exp (b * (s - τ')) * (Real.sqrt (2 * b) * Real.exp (b * (s - τ)))
          = (Real.sqrt (2 * b) * Real.sqrt (2 * b)) * (Real.exp (b * (s - τ)) * Real.exp (b * (s - τ'))) := by ring
        _ = 2 * b * Real.exp (-(b * (τ + τ'))) * Real.exp (2 * b * s) := by
            have e : Real.exp (-(b * (τ + τ'))) * Real.exp (2 * b * s) =
                Real.exp (b * (s - τ)) * Real.exp (b * (s - τ')) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [h2b, mul_assoc (2 * b) (Real.exp _) _, e]
    · rw [if_neg hs, Set.indicator_of_notMem (by simpa using hs)]
      simp
  simp only [hpt]
  rw [integral_complex_ofReal, integral_indicator measurableSet_Iic, integral_const_mul,
    integral_exp_mul_Iic (by linarith)]
  congr 1
  have hb2 : (2 : ℝ) * b ≠ 0 := by positivity
  rw [show 2 * b * Real.exp (-(b * (τ + τ'))) * (Real.exp (2 * b * τ) / (2 * b)) =
      Real.exp (-(b * (τ + τ'))) * Real.exp (2 * b * τ) by field_simp, ← Real.exp_add]
  congr 1
  ring

end L47Aux

namespace L47Aux

lemma norm_ou (b : ℝ) (hb : 0 < b) (τ : ℝ) : ‖ou b hb τ‖ = 1 := by
  have h := inner_ou b hb τ τ le_rfl
  rw [sub_self, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one,
    inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖ou b hb τ‖ ^ 2 = 1 := by
    have h' : ((‖ou b hb τ‖ ^ 2 : ℝ) : ℂ) = 1 := by push_cast; exact h
    exact_mod_cast h'
  have h0 := norm_nonneg (ou b hb τ)
  nlinarith

lemma inner_ou' (b : ℝ) (hb : 0 < b) (τ τ' : ℝ) (hττ : τ' ≤ τ) :
    inner ℂ (ou b hb τ) (ou b hb τ') = ((Real.exp (-(b * (τ - τ'))) : ℝ) : ℂ) := by
  rw [← inner_conj_symm, inner_ou b hb τ' τ hττ, Complex.conj_ofReal]

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Spectral form of `e^{c h} (1 + e^{d h})^{-1}`. -/
lemma green_spec (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian) (c d : ℝ) (x y : Ω) :
    (NormedSpace.exp ((c : ℂ) • h) * (1 + NormedSpace.exp ((d : ℂ) • h))⁻¹) x y =
      ∑ j, (hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j *
        starRingEnd ℂ ((hh.eigenvectorUnitary : Matrix Ω Ω ℂ) y j) *
          ((Real.exp (c * hh.eigenvalues j) / (1 + Real.exp (d * hh.eigenvalues j)) : ℝ) : ℂ) := by
  set U : Matrix Ω Ω ℂ := (hh.eigenvectorUnitary : Matrix Ω Ω ℂ) with hU
  set a := hh.eigenvalues with ha
  have hspec : h = U * Matrix.diagonal (fun j => (a j : ℂ)) * star U := by
    have := hh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have hUU' : U * star U = 1 := Unitary.coe_mul_star_self hh.eigenvectorUnitary
  have hinv : U⁻¹ = star U := Matrix.inv_eq_left_inv hUU
  have hUunit : IsUnit U := ⟨⟨U, star U, hUU', hUU⟩, rfl⟩
  have hexp : ∀ t : ℝ, NormedSpace.exp ((t : ℂ) • h) =
      U * Matrix.diagonal (fun j => ((Real.exp (t * a j) : ℝ) : ℂ)) * star U := by
    intro t
    have e1 : (t : ℂ) • h = U * Matrix.diagonal (fun j => (t : ℂ) * (a j : ℂ)) * U⁻¹ := by
      rw [hinv, hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.diagonal_smul]
      rfl
    rw [e1, Matrix.exp_conj U _ hUunit, Matrix.exp_diagonal, hinv, Pi.exp_def]
    have e2 : (fun i => NormedSpace.exp ((t : ℂ) * (a i : ℂ))) =
        (fun j => ((Real.exp (t * a j) : ℝ) : ℂ)) := by
      funext j
      rw [← Complex.exp_eq_exp_ℂ, ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    simp only [e2]
  have hinvd : (1 + NormedSpace.exp ((d : ℂ) • h))⁻¹ =
      U * Matrix.diagonal (fun j => (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ)) * star U := by
    apply Matrix.inv_eq_right_inv
    rw [hexp d]
    have e2 : (1 : Matrix Ω Ω ℂ) + U * Matrix.diagonal (fun j => ((Real.exp (d * a j) : ℝ) : ℂ)) * star U =
        U * Matrix.diagonal (fun j => ((1 + Real.exp (d * a j) : ℝ) : ℂ)) * star U := by
      calc (1 : Matrix Ω Ω ℂ) + U * Matrix.diagonal (fun j => ((Real.exp (d * a j) : ℝ) : ℂ)) * star U
          = U * star U + U * Matrix.diagonal (fun j => ((Real.exp (d * a j) : ℝ) : ℂ)) * star U := by
            rw [hUU']
        _ = U * (1 + Matrix.diagonal (fun j => ((Real.exp (d * a j) : ℝ) : ℂ))) * star U := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun j => ((1 + Real.exp (d * a j) : ℝ) : ℂ)) * star U := by
            congr 2
            rw [← Matrix.diagonal_one, Matrix.diagonal_add]
            congr 1
            funext j
            push_cast
            ring
    rw [e2]
    calc U * Matrix.diagonal (fun j => ((1 + Real.exp (d * a j) : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun j => (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun j => ((1 + Real.exp (d * a j) : ℝ) : ℂ)) * (star U * U) *
            Matrix.diagonal (fun j => (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * Matrix.diagonal (fun j => ((1 + Real.exp (d * a j) : ℝ) : ℂ) *
            (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ)) * star U := by
          rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      _ = 1 := by
          have : (fun j => ((1 + Real.exp (d * a j) : ℝ) : ℂ) *
              (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ)) = fun _ => 1 := by
            funext j
            rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one]
          rw [this, Matrix.diagonal_one, Matrix.mul_one, hUU']
  rw [hexp c, hinvd]
  have e3 : U * Matrix.diagonal (fun j => ((Real.exp (c * a j) : ℝ) : ℂ)) * star U *
      (U * Matrix.diagonal (fun j => (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ)) * star U) =
      U * Matrix.diagonal (fun j => ((Real.exp (c * a j) / (1 + Real.exp (d * a j)) : ℝ) : ℂ)) *
        star U := by
    calc U * Matrix.diagonal (fun j => ((Real.exp (c * a j) : ℝ) : ℂ)) * star U *
          (U * Matrix.diagonal (fun j => (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ)) * star U)
        = U * (Matrix.diagonal (fun j => ((Real.exp (c * a j) : ℝ) : ℂ)) * (star U * U) *
            Matrix.diagonal (fun j => (((1 + Real.exp (d * a j))⁻¹ : ℝ) : ℂ))) * star U := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
          congr 3
          funext j
          rw [← Complex.ofReal_mul, div_eq_mul_inv]
  rw [e3, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [Matrix.diagonal_apply_eq, Matrix.star_apply]
    ring
  · intro k _ hk
    simp [Matrix.diagonal_apply_ne _ hk]
  · intro h; exact absurd (Finset.mem_univ j) h

end L47Aux

namespace L47Aux

/-- A fixed unit vector. -/
noncomputable def e0 : Lp ℂ 2 (volume : Measure ℝ) := ou 1 one_pos 0

lemma inner_e0 : inner ℂ e0 e0 = 1 := by
  unfold e0
  rw [inner_ou 1 one_pos 0 0 le_rfl]
  simp

lemma norm_e0 : ‖e0‖ = 1 := norm_ou 1 one_pos 0

noncomputable def An (β a τ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if ha : 0 ≤ a then ((-Real.exp (-(τ * a)) / (1 + Real.exp (-(β * a))) : ℝ) : ℂ) • e0
  else ((-1 / (1 + Real.exp (β * a)) : ℝ) : ℂ) • ou (-a) (by linarith [not_le.mp ha]) τ

noncomputable def An' (β a τ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if ha : 0 ≤ a then ((Real.exp ((τ - β) * a) : ℝ) : ℂ) • e0
  else ou (-a) (by linarith [not_le.mp ha]) τ

noncomputable def Ap (β a τ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if ha : a ≤ 0 then ((Real.exp ((τ - β) * (-a)) : ℝ) : ℂ) • e0
  else ou a (by linarith [not_le.mp ha]) τ

noncomputable def Ap' (β a τ : ℝ) : Lp ℂ 2 (volume : Measure ℝ) :=
  if ha : a ≤ 0 then ((Real.exp (τ * a) / (1 + Real.exp (β * a)) : ℝ) : ℂ) • e0
  else ((1 / (1 + Real.exp (-(β * a))) : ℝ) : ℂ) • ou a (by linarith [not_le.mp ha]) τ

lemma inner_An (β a τ τ' : ℝ) (hττ : τ ≤ τ') :
    inner ℂ (An β a τ) (An' β a τ') =
      ((-Real.exp ((τ' - τ) * a) / (1 + Real.exp (β * a)) : ℝ) : ℂ) := by
  unfold An An'
  by_cases ha : 0 ≤ a
  · rw [dif_pos ha, dif_pos ha, inner_smul_left, inner_smul_right, inner_e0, mul_one,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have h1 : Real.exp (-(β * a)) * Real.exp (β * a) = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < 1 + Real.exp (-(β * a)) := by positivity
    have hpos' : 0 < 1 + Real.exp (β * a) := by positivity
    rw [div_mul_eq_mul_div, div_eq_div_iff hpos.ne' hpos'.ne']
    have e1 : Real.exp (-(τ * a)) * Real.exp ((τ' - β) * a) = Real.exp ((τ' - τ) * a) * Real.exp (-(β * a)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc -Real.exp (-(τ * a)) * Real.exp ((τ' - β) * a) * (1 + Real.exp (β * a))
        = -(Real.exp (-(τ * a)) * Real.exp ((τ' - β) * a)) * (1 + Real.exp (β * a)) := by ring
      _ = -(Real.exp ((τ' - τ) * a) * Real.exp (-(β * a))) * (1 + Real.exp (β * a)) := by rw [e1]
      _ = -Real.exp ((τ' - τ) * a) * (Real.exp (-(β * a)) + Real.exp (-(β * a)) * Real.exp (β * a)) := by ring
      _ = -Real.exp ((τ' - τ) * a) * (1 + Real.exp (-(β * a))) := by rw [h1]; ring
  · rw [dif_neg ha, dif_neg ha, inner_smul_left, Complex.conj_ofReal,
      inner_ou (-a) (by linarith [not_le.mp ha]) τ τ' hττ, ← Complex.ofReal_mul]
    congr 1
    rw [show -(-a * (τ' - τ)) = (τ' - τ) * a by ring]
    ring

lemma inner_Ap (β a τ τ' : ℝ) (hττ : τ' ≤ τ) :
    inner ℂ (Ap β a τ) (Ap' β a τ') =
      ((Real.exp (-(τ - τ') * a) / (1 + Real.exp (-(β * a))) : ℝ) : ℂ) := by
  unfold Ap Ap'
  by_cases ha : a ≤ 0
  · rw [dif_pos ha, dif_pos ha, inner_smul_left, inner_smul_right, inner_e0, mul_one,
      Complex.conj_ofReal, ← Complex.ofReal_mul]
    congr 1
    have h1 : Real.exp (-(β * a)) * Real.exp (β * a) = 1 := by rw [← Real.exp_add]; simp
    have hpos : 0 < 1 + Real.exp (-(β * a)) := by positivity
    have hpos' : 0 < 1 + Real.exp (β * a) := by positivity
    rw [mul_div_assoc', div_eq_div_iff hpos'.ne' hpos.ne']
    have e1 : Real.exp ((τ - β) * -a) * Real.exp (τ' * a) = Real.exp (-(τ - τ') * a) * Real.exp (β * a) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc Real.exp ((τ - β) * -a) * Real.exp (τ' * a) * (1 + Real.exp (-(β * a)))
        = Real.exp (-(τ - τ') * a) * Real.exp (β * a) * (1 + Real.exp (-(β * a))) := by rw [e1]
      _ = Real.exp (-(τ - τ') * a) * (Real.exp (β * a) + Real.exp (-(β * a)) * Real.exp (β * a)) := by ring
      _ = Real.exp (-(τ - τ') * a) * (1 + Real.exp (β * a)) := by rw [h1]; ring
  · rw [dif_neg ha, dif_neg ha, inner_smul_right,
      inner_ou' a (by linarith [not_le.mp ha]) τ τ' hττ, ← Complex.ofReal_mul]
    congr 1
    rw [show -(a * (τ - τ')) = -(τ - τ') * a by ring]
    ring

lemma norm_An (β a τ : ℝ) (hτ : 0 ≤ τ) : ‖An β a τ‖ ≤ 1 := by
  unfold An
  by_cases ha : 0 ≤ a
  · rw [dif_pos ha, norm_smul, norm_e0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_neg, abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0:ℝ) < 1 + Real.exp (-(β * a)))]
    rw [div_le_one (by positivity)]
    have : Real.exp (-(τ * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [Real.exp_pos (-(β * a))]
  · rw [dif_neg ha, norm_smul, norm_ou, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_neg, abs_one, abs_of_pos (by positivity : (0:ℝ) < 1 + Real.exp (β * a))]
    rw [div_le_one (by positivity)]
    linarith [Real.exp_pos (β * a)]

lemma norm_An' (β a τ : ℝ) (hτ : τ ≤ β) : ‖An' β a τ‖ ≤ 1 := by
  unfold An'
  by_cases ha : 0 ≤ a
  · rw [dif_pos ha, norm_smul, norm_e0, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · rw [dif_neg ha, norm_ou]

lemma norm_Ap (β a τ : ℝ) (hτ : τ ≤ β) : ‖Ap β a τ‖ ≤ 1 := by
  unfold Ap
  by_cases ha : a ≤ 0
  · rw [dif_pos ha, norm_smul, norm_e0, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  · rw [dif_neg ha, norm_ou]

lemma norm_Ap' (β a τ : ℝ) (hτ : 0 ≤ τ) : ‖Ap' β a τ‖ ≤ 1 := by
  unfold Ap'
  by_cases ha : a ≤ 0
  · rw [dif_pos ha, norm_smul, norm_e0, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0:ℝ) < 1 + Real.exp (β * a))]
    rw [div_le_one (by positivity)]
    have : Real.exp (τ * a) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    linarith [Real.exp_pos (β * a)]
  · rw [dif_neg ha, norm_smul, norm_ou, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_one, abs_of_pos (by positivity : (0:ℝ) < 1 + Real.exp (-(β * a)))]
    rw [div_le_one (by positivity)]
    linarith [Real.exp_pos (-(β * a))]

end L47Aux

namespace L47Aux

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The Hilbert space `⊕_j L²(ℝ)`. -/
abbrev HS (Ω : Type) [Fintype Ω] : Type := PiLp 2 (fun _ : Ω => Lp ℂ 2 (volume : Measure ℝ))

/-- `Σ_j \bar U_{xj} e_j ⊗ A_j`. -/
noncomputable def vecOf {h : Matrix Ω Ω ℂ} (hh : h.IsHermitian) (A : Ω → Lp ℂ 2 (volume : Measure ℝ))
    (x : Ω) : HS Ω :=
  (WithLp.equiv 2 (Ω → Lp ℂ 2 (volume : Measure ℝ))).symm
    (fun j => starRingEnd ℂ ((hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j) • A j)

lemma inner_vecOf {h : Matrix Ω Ω ℂ} (hh : h.IsHermitian) (A B : Ω → Lp ℂ 2 (volume : Measure ℝ))
    (x y : Ω) :
    inner ℂ (vecOf hh A x) (vecOf hh B y) =
      ∑ j, (hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j *
        starRingEnd ℂ ((hh.eigenvectorUnitary : Matrix Ω Ω ℂ) y j) * inner ℂ (A j) (B j) := by
  unfold vecOf
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply]
  rw [inner_smul_left, inner_smul_right, Complex.conj_conj]
  ring

lemma norm_vecOf {h : Matrix Ω Ω ℂ} (hh : h.IsHermitian) (A : Ω → Lp ℂ 2 (volume : Measure ℝ))
    (hA : ∀ j, ‖A j‖ ≤ 1) (x : Ω) : ‖vecOf hh A x‖ ≤ 1 := by
  have hrow : ∑ j, ‖(hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j‖ ^ 2 = 1 := by
    have hUU' : (hh.eigenvectorUnitary : Matrix Ω Ω ℂ) * star (hh.eigenvectorUnitary : Matrix Ω Ω ℂ) = 1 :=
      Unitary.coe_mul_star_self hh.eigenvectorUnitary
    have := congrFun (congrFun hUU' x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at this
    have h2 : ((∑ j, ‖(hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← this]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      ring
    exact_mod_cast h2
  have hsq : ‖vecOf hh A x‖ ^ 2 ≤ 1 := by
    unfold vecOf
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j, ‖((WithLp.equiv 2 (Ω → Lp ℂ 2 (volume : Measure ℝ))).symm
          (fun j => starRingEnd ℂ ((hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j) • A j)) j‖ ^ 2
        = ∑ j, ‖(hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j‖ ^ 2 * ‖A j‖ ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply]
          rw [norm_smul, RCLike.norm_conj, mul_pow]
      _ ≤ ∑ j, ‖(hh.eigenvectorUnitary : Matrix Ω Ω ℂ) x j‖ ^ 2 * 1 := by
          refine Finset.sum_le_sum fun j _ => ?_
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
          have := hA j
          have h0 := norm_nonneg (A j)
          nlinarith
      _ = 1 := by simp only [mul_one]; exact hrow
  have h0 := norm_nonneg (vecOf hh A x)
  nlinarith

lemma inner_tensVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {s : ℕ} (φ φ' : H)
    (u u' : EuclideanSpace ℝ (Fin s)) :
    inner ℂ (tensVec φ u) (tensVec φ' u') = ((inner ℝ u u' : ℝ) : ℂ) * inner ℂ φ φ' := by
  unfold tensVec
  rw [PiLp.inner_apply, PiLp.inner_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [WithLp.equiv_symm_apply, PiLp.toLp_apply]
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  simp only [RCLike.inner_apply, conj_trivial]
  push_cast
  ring

end L47Aux

noncomputable section

open Matrix

open CumulantFermion
theorem solution {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (φn φn' φp φp' : Ω × Set.Icc (0 : ℝ) β → H),
      (∀ z, ‖φn z‖ ≤ 1) ∧ (∀ z, ‖φn' z‖ ≤ 1) ∧ (∀ z, ‖φp z‖ ≤ 1) ∧ (∀ z, ‖φp' z‖ ≤ 1) ∧
      (∀ z z' : Ω × Set.Icc (0 : ℝ) β,
        green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z.2 : ℝ) < z'.2 then 1 else 0) =
          inner ℂ (φn z) (φn' z') * (if (z.2 : ℝ) < z'.2 then 1 else 0)) ∧
      (∀ z z' : Ω × Set.Icc (0 : ℝ) β,
        green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) =
          inner ℂ (φp z) (φp' z') * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0)) ∧
      ∀ (s : ℕ) (z z' : Ω × Set.Icc (0 : ℝ) β) (u u' : EuclideanSpace ℝ (Fin s)),
        ‖u‖ = 1 → ‖u'‖ = 1 →
        green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z.2 : ℝ) < z'.2 then 1 else 0) *
              ((inner ℝ u u' : ℝ) : ℂ) =
            inner ℂ (tensVec (φn z) u) (tensVec (φn' z') u') *
              (if (z.2 : ℝ) < z'.2 then 1 else 0) ∧
          green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) *
              ((inner ℝ u u' : ℝ) : ℂ) =
            inner ℂ (tensVec (φp z) u) (tensVec (φp' z') u') *
              (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) := by
  set U : Matrix Ω Ω ℂ := (hh.eigenvectorUnitary : Matrix Ω Ω ℂ) with hU
  set a := hh.eigenvalues with ha
  have h410 := (lemma_4_10 h hh β hβ).1
  let φn : Ω × Set.Icc (0 : ℝ) β → L47Aux.HS Ω := fun z => L47Aux.vecOf hh (fun j => L47Aux.An β (a j) z.2) z.1
  let φn' : Ω × Set.Icc (0 : ℝ) β → L47Aux.HS Ω := fun z => L47Aux.vecOf hh (fun j => L47Aux.An' β (a j) z.2) z.1
  let φp : Ω × Set.Icc (0 : ℝ) β → L47Aux.HS Ω := fun z => L47Aux.vecOf hh (fun j => L47Aux.Ap β (a j) z.2) z.1
  let φp' : Ω × Set.Icc (0 : ℝ) β → L47Aux.HS Ω := fun z => L47Aux.vecOf hh (fun j => L47Aux.Ap' β (a j) z.2) z.1
  have hA : ∀ z z' : Ω × Set.Icc (0 : ℝ) β,
      green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z.2 : ℝ) < z'.2 then 1 else 0) =
        inner ℂ (φn z) (φn' z') * (if (z.2 : ℝ) < z'.2 then 1 else 0) := by
    intro z z'
    by_cases hlt : (z.2 : ℝ) < z'.2
    · rw [if_pos hlt, mul_one, mul_one, h410]
      unfold greenMat
      rw [if_pos (by linarith)]
      simp only [φn, φn']
      rw [L47Aux.inner_vecOf, Matrix.neg_apply,
        show -((((z.2 : ℝ) - z'.2 : ℝ) : ℂ)) = (((-((z.2 : ℝ) - z'.2)) : ℝ) : ℂ) by push_cast; ring,
        L47Aux.green_spec h hh, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [L47Aux.inner_An β (a j) z.2 z'.2 hlt.le]
      have e : Real.exp (-((z.2 : ℝ) - z'.2) * a j) = Real.exp (((z'.2 : ℝ) - z.2) * a j) := by
        congr 1; ring
      rw [e]
      push_cast
      ring
    · rw [if_neg hlt, mul_zero, mul_zero]
  have hB : ∀ z z' : Ω × Set.Icc (0 : ℝ) β,
      green β h ((z.2 : ℝ) - z'.2) z.1 z'.1 * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) =
        inner ℂ (φp z) (φp' z') * (if (z'.2 : ℝ) ≤ z.2 then 1 else 0) := by
    intro z z'
    by_cases hle : (z'.2 : ℝ) ≤ z.2
    · rw [if_pos hle, mul_one, mul_one, h410]
      unfold greenMat
      rw [if_neg (by linarith)]
      simp only [φp, φp']
      rw [L47Aux.inner_vecOf,
        show -((((z.2 : ℝ) - z'.2 : ℝ) : ℂ)) = (((-((z.2 : ℝ) - z'.2)) : ℝ) : ℂ) by push_cast; ring,
        show -((β : ℂ)) = (((-β) : ℝ) : ℂ) by push_cast; ring,
        L47Aux.green_spec h hh]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [L47Aux.inner_Ap β (a j) z.2 z'.2 hle]
      have e : (-β) * a j = -(β * a j) := by ring
      rw [e]
    · rw [if_neg hle, mul_zero, mul_zero]
  refine ⟨L47Aux.HS Ω, inferInstance, inferInstance, inferInstance, φn, φn', φp, φp', ?_, ?_, ?_, ?_,
    hA, hB, ?_⟩
  · intro z
    exact L47Aux.norm_vecOf hh _ (fun j => L47Aux.norm_An β (a j) z.2 z.2.2.1) z.1
  · intro z
    exact L47Aux.norm_vecOf hh _ (fun j => L47Aux.norm_An' β (a j) z.2 z.2.2.2) z.1
  · intro z
    exact L47Aux.norm_vecOf hh _ (fun j => L47Aux.norm_Ap β (a j) z.2 z.2.2.2) z.1
  · intro z
    exact L47Aux.norm_vecOf hh _ (fun j => L47Aux.norm_Ap' β (a j) z.2 z.2.2.1) z.1
  · intro s z z' u u' _ _
    constructor
    · rw [L47Aux.inner_tensVec, hA z z']
      ring
    · rw [L47Aux.inner_tensVec, hB z z']
      ring
