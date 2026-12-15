-- Prove2me | solution 1 for UncoupledDyn.Continuum.lemma_2_near
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:41:09.09277+00:00
-- url     : https://prove2.me/submissions/5353885f-284d-456f-8007-e28df7857405

import Mathlib
import Definitions.hex_d6.hex_71.Def_UncoupledDyn_Continuum_Setting

open UncoupledDyn.Continuum

namespace L2Aux

lemma fin_ne (i : Fin 2) : i + 1 ≠ i := by revert i; decide
lemma fin_pp (i : Fin 2) : i + 1 + 1 = i := by revert i; decide
lemma fin_eq (k i : Fin 2) (h : k ≠ i) : k = i + 1 := by revert k i; decide

noncomputable def Gxi (ξ : Fin 2 → ℂ → ℂ) : Game := fun k x => -‖x k - ξ k (x (k + 1))‖ ^ 2

lemma mem_X {x : Fin 2 → ℂ} : x ∈ X ↔ ∀ k, x k ∈ D := by
  simp [X]

lemma update_mem_X {x : Fin 2 → ℂ} (hx : x ∈ X) (k : Fin 2) {z : ℂ} (hz : z ∈ D) :
    Function.update x k z ∈ X := by
  rw [mem_X] at *
  intro m
  by_cases h : m = k
  · subst h; simpa using hz
  · simpa [Function.update_of_ne h] using hx m

lemma Gxi_mem (ξ : Fin 2 → ℂ → ℂ) (h1 : ∀ i, ContinuousOn (ξ i) D ∧ Set.MapsTo (ξ i) D D)
    (h2 : ∀ i, ∃! z, z ∈ D ∧ ξ i (ξ (i + 1) z) = z) : Gxi ξ ∈ U0 :=
  ⟨ξ, h1, h2, fun _ _ _ => rfl⟩

lemma Gxi_nash (ξ : Fin 2 → ℂ → ℂ) {x : Fin 2 → ℂ} (hx : x ∈ X)
    (h : ∀ k, x k = ξ k (x (k + 1))) : IsNash (Gxi ξ) x := by
  refine ⟨hx, fun k z hz => ?_⟩
  have : Gxi ξ k x = 0 := by
    simp [Gxi, ← h k]
  rw [this]
  simp only [Gxi]
  have : (Function.update x k z) (k + 1) = x (k + 1) := Function.update_of_ne (fin_ne k) _ _
  simp [this]

lemma isNash_congr {G G' : Game} (h : ∀ k, ∀ s ∈ X, G k s = G' k s) {x : Fin 2 → ℂ}
    (hn : IsNash G x) : IsNash G' x := by
  refine ⟨hn.1, fun k z hz => ?_⟩
  have := hn.2 k z hz
  rwa [h k _ (update_mem_X hn.1 k hz), h k _ hn.1] at this

lemma uniq_X : ∀ x : Fin 2 → ℂ, x ∈ X → UniqueDiffWithinAt ℝ X x := by
  intro x hx
  have hconv : Convex ℝ X := convex_pi (fun _ _ => convex_closedBall 0 1)
  have hint : (interior X).Nonempty := by
    refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball, by simp⟩⟩
    intro y hy
    rw [mem_X]
    intro k
    have := norm_le_pi_norm y k
    simp only [D, Metric.mem_closedBall, dist_zero_right]
    have h2 : ‖y‖ < 1 := by simpa using hy
    linarith
  exact uniqueDiffWithinAt_convex hconv hint (subset_closure hx)

lemma spec_of_eigvec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) (z : ℂ)
    (w : n → ℂ) (hw : w ≠ 0) (h : M.mulVec w = z • w) : z ∈ spectrum ℂ M := by
  rw [spectrum.mem_iff]
  intro hu
  have hdet : (algebraMap ℂ (Matrix n n ℂ) z - M).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero
  apply hw
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  rw [Matrix.sub_mulVec, h]
  simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]

lemma eigvec_of_spec (M : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (h : z ∈ spectrum ℂ M) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M.mulVec v = z • v := by
  rw [spectrum.mem_iff] at h
  have hdet : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - M).det = 0 := by
    by_contra hne
    exact h ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  obtain ⟨v, hv, hv2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine ⟨v, hv, ?_⟩
  have e : (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z).mulVec v = z • v := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [Matrix.sub_mulVec, e] at hv2
  exact (sub_eq_zero.mp hv2).symm


end L2Aux

namespace PsiAux

noncomputable def om : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)

lemma om_re : om.re = Real.sqrt 2 / 2 := by
  unfold om; rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
lemma om_im : om.im = Real.sqrt 2 / 2 := by
  unfold om; rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
lemma om_norm : ‖om‖ = 1 := by
  simpa [om] using Complex.norm_exp_ofReal_mul_I (Real.pi / 4)

lemma sqrt2_bounds : 1 / 2 ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≤ 1 := by
  have h1 : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h2 : Real.sqrt 2 ≤ 2 := by
    rw [show (2:ℝ) = Real.sqrt 4 by rw [show (4:ℝ) = 2^2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  constructor <;> linarith

noncomputable def cc (s : ℝ) : ℂ :=
  (((1 - max s (1/3)) / max s (1/3) : ℝ) : ℂ) + (((3 * max s (1/3) - 1) / (2 * max s (1/3)) : ℝ) : ℂ) * om

lemma phi_eq (z : ℂ) : phi z = cc ‖z‖ * z := by
  unfold phi cc
  split_ifs with h
  · rw [max_eq_right h]
    have : ((1 - 1 / 3) / (1 / 3) : ℝ) = 2 := by norm_num
    have h2 : ((3 * (1 / 3) - 1) / (2 * (1 / 3)) : ℝ) = 0 := by norm_num
    rw [this, h2]; simp
  · rw [max_eq_left (by linarith [not_le.mp h])]
    simp only [om]; push_cast; ring

lemma cc_props {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 ≤ (cc s).im ∧ (cc s).im ≤ (cc s).re ∧ 1 / 2 ≤ (cc s).re ∧ ‖cc s‖ ≤ 2 ∧ s * ‖cc s‖ ≤ 1 := by
  set m := max s (1/3) with hm
  have hm1 : 1/3 ≤ m := le_max_right _ _
  have hm2 : m ≤ 1 := max_le h1 (by norm_num)
  have hsm : s ≤ m := le_max_left _ _
  have hmpos : 0 < m := by linarith
  set α : ℝ := (1 - m) / m with hα
  set β : ℝ := (3 * m - 1) / (2 * m) with hβ
  have hα0 : 0 ≤ α := div_nonneg (by linarith) hmpos.le
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hαβ : α + β = (1 + m) / (2 * m) := by
    rw [hα, hβ]; field_simp; ring
  have hαβ1 : 1 ≤ α + β := by
    rw [hαβ, le_div_iff₀ (by linarith)]; linarith
  have hαβ2 : α + β ≤ 2 := by
    rw [hαβ, div_le_iff₀ (by linarith)]; linarith
  obtain ⟨hc1, hc2⟩ := sqrt2_bounds
  have hre : (cc s).re = α + β * (Real.sqrt 2 / 2) := by
    simp only [cc, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im]
    rw [hα, hβ, hm]; ring
  have him : (cc s).im = β * (Real.sqrt 2 / 2) := by
    simp only [cc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im]
    rw [hβ, hm]; ring
  have hnorm_le : ‖cc s‖ ≤ α + β := by
    calc ‖cc s‖ ≤ ‖((α:ℝ):ℂ)‖ + ‖((β:ℝ):ℂ) * om‖ := norm_add_le _ _
      _ = α + β := by simp [om_norm, abs_of_nonneg hα0, abs_of_nonneg hβ0]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [him]; positivity
  · rw [him, hre]; nlinarith
  · rw [hre]; nlinarith
  · linarith
  · calc s * ‖cc s‖ ≤ m * (α + β) := by
          apply mul_le_mul hsm hnorm_le (norm_nonneg _) hmpos.le
      _ = (1 + m) / 2 := by rw [hαβ]; field_simp
      _ ≤ 1 := by linarith

lemma rot_norm (θ : ℝ) (w : ℂ) : ‖rot θ w‖ = ‖w‖ := by
  simp [rot, Complex.norm_exp_ofReal_mul_I]

lemma phi_small {w : ℂ} (h : ‖w‖ ≤ 1 / 3) : phi w = 2 * w := by
  unfold phi; rw [if_pos h]

lemma phi_norm_le {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖phi z‖ ≤ 1 := by
  rw [phi_eq, norm_mul]
  have := (cc_props (norm_nonneg z) hz).2.2.2.2
  linarith

lemma phi_ge {z : ℂ} {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 24) (h1 : 4 * ε ≤ ‖z‖) (h2 : ‖z‖ ≤ 1) :
    4 * ε ≤ ‖phi z‖ := by
  rw [phi_eq, norm_mul]
  by_cases h : ‖z‖ ≤ 1 / 3
  · have : cc ‖z‖ = 2 := by
      simp only [cc]; rw [max_eq_right h]
      have e1 : ((1 - 1 / 3) / (1 / 3) : ℝ) = 2 := by norm_num
      have e2 : ((3 * (1 / 3) - 1) / (2 * (1 / 3)) : ℝ) = 0 := by norm_num
      rw [e1, e2]; simp
    rw [this]; simp; linarith
  · have h3 := (cc_props (norm_nonneg z) h2).2.2.1
    have h4 : (cc ‖z‖).re ≤ ‖cc ‖z‖‖ := Complex.re_le_norm _
    have : 1 / 3 < ‖z‖ := not_le.mp h
    nlinarith [norm_nonneg (cc ‖z‖)]

lemma key_im {s1 s2 θ : ℝ} (h1 : 0 ≤ s1) (h1' : s1 ≤ 1) (h2 : 0 ≤ s2) (h2' : s2 ≤ 1)
    (hθ : 0 < θ) (hθ' : θ ≤ 1) :
    cc s1 * cc s2 * Complex.exp ((θ : ℂ) * Complex.I) ≠ 1 := by
  intro h
  obtain ⟨a1, a2, -, -, -⟩ := cc_props h1 h1'
  obtain ⟨b1, b2, -, -, -⟩ := cc_props h2 h2'
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_gt_three])
  have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.mul_re, Complex.mul_im] at hre him
  set A := cc s1
  set B := cc s2
  have hP1 : 0 ≤ A.re * B.im + A.im * B.re := by
    have := mul_nonneg (by linarith : 0 ≤ A.re) b1
    have := mul_nonneg a1 (by linarith : 0 ≤ B.re)
    linarith
  have hP2 : 0 ≤ A.re * B.re - A.im * B.im := by nlinarith
  have e1 : (A.re * B.im + A.im * B.re) * Real.cos θ = 0 := by nlinarith [mul_nonneg hP1 hc.le, mul_nonneg hP2 hs.le]
  have e2 : (A.re * B.re - A.im * B.im) * Real.sin θ = 0 := by nlinarith [mul_nonneg hP1 hc.le, mul_nonneg hP2 hs.le]
  have e3 : A.re * B.im + A.im * B.re = 0 := by
    rcases mul_eq_zero.mp e1 with h | h
    · exact h
    · exact absurd h hc.ne'
  have e4 : A.re * B.re - A.im * B.im = 0 := by
    rcases mul_eq_zero.mp e2 with h | h
    · exact h
    · exact absurd h hs.ne'
  nlinarith

lemma no_real {l μ θ : ℝ} {z : ℂ} (hl : 0 < l) (hθ : 0 < θ) (hθ' : θ < Real.pi) (hz : z ≠ 0) :
    (l : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) * z) ≠ (μ : ℂ) * z := by
  intro h
  have : (l : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = μ := by
    apply mul_right_cancel₀ hz; rw [← h]; ring
  have := congrArg Complex.im this
  simp [Complex.exp_ofReal_mul_I_im] at this
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ hθ'
  rcases this with h | h
  · exact hl.ne' h
  · exact hs.ne' h

section psi
variable {ε : ℝ} {a z : ℂ}

lemma psi_1 (h : ‖z‖ ≤ 2 * ε) : psi ε a z = a := by
  unfold psi; rw [if_pos h]

lemma psi_2 (h1 : 2 * ε < ‖z‖) (h2 : ‖z‖ ≤ 3 * ε) :
    psi ε a z = (((3 * ε - ‖z‖) / ε : ℝ) : ℂ) * a := by
  unfold psi; rw [if_neg (not_le.mpr h1), if_pos h2]

lemma psi_4 (h : 4 * ε ≤ ‖z‖) (hε : 0 < ε) : psi ε a z = rot ε (phi z) := by
  unfold psi
  rw [if_neg (by linarith), if_neg (by linarith), if_neg (not_lt.mpr h)]

lemma psi_3 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h1 : 3 * ε < ‖z‖) (h2 : ‖z‖ < 4 * ε) :
    psi ε a z = (((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖) : ℝ) : ℂ) *
      (Complex.exp ((ε : ℂ) * Complex.I) * z) := by
  have hr : 0 < ‖z‖ := by linarith
  unfold psi
  rw [if_neg (by linarith), if_neg (by linarith), if_pos h2]
  have hn : ‖(((4 * ε) / ‖z‖ : ℝ) : ℂ) * z‖ = 4 * ε := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * ε / ‖z‖)]
    field_simp
  rw [phi_small (by rw [hn]; linarith)]
  simp only [rot]
  push_cast; ring

lemma norm_psi_3 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h1 : 3 * ε < ‖z‖) (h2 : ‖z‖ < 4 * ε) :
    ‖psi ε a z‖ = 8 * (‖z‖ - 3 * ε) := by
  have hr : 0 < ‖z‖ := by linarith
  rw [psi_3 hε hε1 h1 h2, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs]
  have : 0 ≤ (‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖) := by
    have : 0 < ‖z‖ - 3 * ε := by linarith
    positivity
  rw [abs_of_nonneg this]
  field_simp
  ring

end psi

lemma cc_cont : Continuous cc := by
  unfold cc
  have hne : ∀ s : ℝ, max s (1 / 3) ≠ 0 := fun s => (lt_max_of_lt_right (by norm_num)).ne'
  have h1 : Continuous fun s : ℝ => (1 - max s (1 / 3)) / max s (1 / 3) :=
    Continuous.div (by fun_prop) (by fun_prop) hne
  have h2 : Continuous fun s : ℝ => (3 * max s (1 / 3) - 1) / (2 * max s (1 / 3)) :=
    Continuous.div (by fun_prop) (by fun_prop) (fun s => mul_ne_zero two_ne_zero (hne s))
  exact (Complex.continuous_ofReal.comp h1).add ((Complex.continuous_ofReal.comp h2).mul continuous_const)

lemma phi_cont : Continuous phi := by
  have : phi = fun z => cc ‖z‖ * z := funext phi_eq
  rw [this]
  exact (cc_cont.comp continuous_norm).mul continuous_id

lemma clamp1 {x : ℝ} (h : 1 ≤ x) : max 0 (min 1 x) = 1 := by
  rw [min_eq_left h]; exact max_eq_right (by norm_num)
lemma clamp0 {x : ℝ} (h : x ≤ 0) : max 0 (min 1 x) = 0 := by
  rw [min_eq_right (by linarith)]; exact max_eq_left h
lemma clampm {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : max 0 (min 1 x) = x := by
  rw [min_eq_right h1]; exact max_eq_right h0

noncomputable def psiAlt (ε : ℝ) (a z : ℂ) : ℂ :=
  ((max 0 (min 1 ((3 * ε - ‖z‖) / ε)) : ℝ) : ℂ) * a +
  ((max 0 (min 1 ((‖z‖ - 3 * ε) / ε)) : ℝ) : ℂ) *
    rot ε (phi (((max 1 (4 * ε / max ‖z‖ ε) : ℝ) : ℂ) * z))

lemma psiAlt_cont {ε : ℝ} (hε : 0 < ε) (a : ℂ) : Continuous (psiAlt ε a) := by
  unfold psiAlt rot
  have hne : ∀ z : ℂ, max ‖z‖ ε ≠ 0 := fun z => (lt_max_of_lt_right hε).ne'
  have h3 : Continuous fun z : ℂ => 4 * ε / max ‖z‖ ε := Continuous.div (by fun_prop) (by fun_prop) hne
  have h4 : Continuous fun z : ℂ => (max 1 (4 * ε / max ‖z‖ ε) : ℝ) := continuous_const.max h3
  have h5 := phi_cont.comp ((Complex.continuous_ofReal.comp h4).mul continuous_id)
  have h6 : Continuous fun z : ℂ => (max 0 (min 1 ((3 * ε - ‖z‖) / ε)) : ℝ) := by fun_prop
  have h7 : Continuous fun z : ℂ => (max 0 (min 1 ((‖z‖ - 3 * ε) / ε)) : ℝ) := by fun_prop
  exact ((Complex.continuous_ofReal.comp h6).mul continuous_const).add
    ((Complex.continuous_ofReal.comp h7).mul (continuous_const.mul h5))

lemma psi_eq_alt {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (a z : ℂ) : psi ε a z = psiAlt ε a z := by
  unfold psiAlt
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1, clamp1 (x := (3 * ε - ‖z‖) / ε) (by rw [le_div_iff₀ hε]; linarith), clamp0 (x := (‖z‖ - 3 * ε) / ε) (by
      apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith)]
    simp
  by_cases h2 : ‖z‖ ≤ 3 * ε
  · rw [psi_2 (not_le.mp h1) h2, clamp0 (x := (‖z‖ - 3 * ε) / ε) (by apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith),
      clampm (x := (3 * ε - ‖z‖) / ε) (by apply div_nonneg _ hε.le; linarith) (by rw [div_le_iff₀ hε]; linarith)]
    simp
  by_cases h3 : ‖z‖ < 4 * ε
  · have hr : 0 < ‖z‖ := by linarith [not_le.mp h2]
    rw [psi_3 hε hε1 (not_le.mp h2) h3, clamp0 (x := (3 * ε - ‖z‖) / ε) (by apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith),
      clampm (x := (‖z‖ - 3 * ε) / ε) (by apply div_nonneg _ hε.le; linarith) (by rw [div_le_iff₀ hε]; linarith),
      max_eq_left (by linarith [not_le.mp h2] : ε ≤ ‖z‖),
      max_eq_right (by rw [le_div_iff₀ hr]; linarith)]
    simp only [rot]
    have hn : ‖(((4 * ε) / ‖z‖ : ℝ) : ℂ) * z‖ = 4 * ε := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 4 * ε / ‖z‖)]
      field_simp
    rw [phi_small (by rw [hn]; linarith)]
    push_cast; ring
  · have h4 : 4 * ε ≤ ‖z‖ := not_lt.mp h3
    have hr : 0 < ‖z‖ := by linarith
    rw [psi_4 h4 hε, clamp0 (x := (3 * ε - ‖z‖) / ε) (by apply div_nonpos_of_nonpos_of_nonneg _ hε.le; linarith),
      clamp1 (x := (‖z‖ - 3 * ε) / ε) (by rw [le_div_iff₀ hε]; linarith),
      max_eq_left (by linarith : ε ≤ ‖z‖),
      max_eq_left (by rw [div_le_iff₀ hr]; linarith)]
    simp

lemma psi_cont {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (a : ℂ) : Continuous (psi ε a) := by
  have : psi ε a = psiAlt ε a := funext (psi_eq_alt hε hε1 a)
  rw [this]; exact psiAlt_cont hε a

lemma rot_sub (θ : ℝ) (w : ℂ) : ‖rot θ w - w‖ ≤ |θ| * ‖w‖ := by
  have : rot θ w - w = (Complex.exp (Complex.I * θ) - 1) * w := by
    simp only [rot]; ring_nf
  rw [this, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have := Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)
  simpa using this

section main
variable {ε : ℝ} {a z : ℂ}

lemma psi_mem (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) (hz : ‖z‖ ≤ 1) :
    ‖psi ε a z‖ ≤ 1 := by
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1]; linarith
  by_cases h2 : ‖z‖ ≤ 3 * ε
  · rw [psi_2 (not_le.mp h1) h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h3 : |(3 * ε - ‖z‖) / ε| ≤ 1 := by
      rw [abs_le]; constructor
      · have : 0 ≤ (3 * ε - ‖z‖) / ε := div_nonneg (by linarith) hε.le
        linarith
      · rw [div_le_iff₀ hε]; linarith [not_le.mp h1]
    calc _ ≤ 1 * ‖a‖ := mul_le_mul h3 le_rfl (norm_nonneg _) (by norm_num)
      _ ≤ 1 := by linarith
  by_cases h3 : ‖z‖ < 4 * ε
  · rw [norm_psi_3 hε hε1 (not_le.mp h2) h3]; linarith
  · rw [psi_4 (not_lt.mp h3) hε, rot_norm]; exact phi_norm_le hz

lemma psi_2_norm (hε : 0 < ε) (ha : ‖a‖ < ε) (h1 : 2 * ε < ‖z‖) (h2 : ‖z‖ ≤ 3 * ε) :
    ‖psi ε a z‖ ≤ ‖a‖ := by
  rw [psi_2 h1 h2, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h3 : |(3 * ε - ‖z‖) / ε| ≤ 1 := by
    rw [abs_le]; constructor
    · have : 0 ≤ (3 * ε - ‖z‖) / ε := div_nonneg (by linarith) hε.le
      linarith
    · rw [div_le_iff₀ hε]; linarith
  calc _ ≤ 1 * ‖a‖ := mul_le_mul h3 le_rfl (norm_nonneg _) (by norm_num)
    _ = ‖a‖ := one_mul _

lemma psi_bound (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) (hz : ‖z‖ ≤ 1) :
    ‖psi ε a z - phi z‖ ≤ 16 * ε := by
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1, phi_small (by linarith)]
    calc ‖a - 2 * z‖ ≤ ‖a‖ + ‖2 * z‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_mul]; simp; linarith
  by_cases h2 : ‖z‖ ≤ 3 * ε
  · rw [phi_small (by linarith)]
    calc ‖psi ε a z - 2 * z‖ ≤ ‖psi ε a z‖ + ‖2 * z‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := psi_2_norm hε ha (not_le.mp h1) h2
        rw [norm_mul]; simp; linarith
  by_cases h3 : ‖z‖ < 4 * ε
  · rw [phi_small (by linarith)]
    calc ‖psi ε a z - 2 * z‖ ≤ ‖psi ε a z‖ + ‖2 * z‖ := norm_sub_le _ _
      _ ≤ _ := by
        have := norm_psi_3 (a := a) hε hε1 (not_le.mp h2) h3
        rw [norm_mul, this]; simp; linarith
  · rw [psi_4 (not_lt.mp h3) hε]
    calc ‖rot ε (phi z) - phi z‖ ≤ |ε| * ‖phi z‖ := rot_sub _ _
      _ ≤ ε * 1 := by
        rw [abs_of_pos hε]
        exact mul_le_mul_of_nonneg_left (phi_norm_le hz) hε.le
      _ ≤ 16 * ε := by linarith

lemma psi_pos (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h1 : 3 * ε < ‖z‖) (h2 : ‖z‖ ≤ 8 * ε) :
    ∃ l : ℝ, 0 < l ∧ psi ε a z = (l : ℂ) * (Complex.exp ((ε : ℂ) * Complex.I) * z) := by
  by_cases h3 : ‖z‖ < 4 * ε
  · refine ⟨_, ?_, psi_3 hε hε1 h1 h3⟩
    have hr : 0 < ‖z‖ := by linarith
    have : 0 < ‖z‖ - 3 * ε := by linarith
    positivity
  · refine ⟨2, by norm_num, ?_⟩
    rw [psi_4 (not_lt.mp h3) hε, phi_small (by linarith)]
    simp only [rot]; push_cast; ring

lemma psi_small_norm (hε : 0 < ε) (hb : ‖a‖ < ε) (h : ‖z‖ ≤ 3 * ε) : ‖psi ε a z‖ < ε := by
  by_cases h1 : ‖z‖ ≤ 2 * ε
  · rw [psi_1 h1]; exact hb
  · exact lt_of_le_of_lt (psi_2_norm hε hb (not_le.mp h1) h) hb

lemma exp_two (ε : ℝ) : Complex.exp ((ε : ℂ) * Complex.I) * Complex.exp ((ε : ℂ) * Complex.I)
    = Complex.exp (((2 * ε : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma part3 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) (hz : ‖z‖ ≤ 1) :
    phi (psi ε a z) = z ↔ z = 2 * a := by
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    by_cases h1 : ‖z‖ ≤ 2 * ε
    · rw [psi_1 h1, phi_small (by linarith)] at h; exact h.symm
    by_cases h2 : ‖z‖ ≤ 3 * ε
    · exfalso
      have hn := psi_2_norm hε ha (not_le.mp h1) h2
      rw [phi_small (by linarith)] at h
      have : ‖z‖ = 2 * ‖psi ε a z‖ := by
        have h' := congrArg (fun x => ‖x‖) h
        simp only [norm_mul] at h'
        simpa using h'.symm
      linarith [not_le.mp h1]
    by_cases h3 : ‖z‖ < 4 * ε
    · exfalso
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h2; simp at h2; linarith
      have hn := norm_psi_3 (a := a) hε hε1 (not_le.mp h2) h3
      rw [phi_small (by rw [hn]; linarith), psi_3 hε hε1 (not_le.mp h2) h3] at h
      apply no_real (l := 2 * ((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖))) (μ := 1) (θ := ε) _ hε
        (by linarith) hz0
      · calc ((2 * ((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖)) : ℝ) : ℂ) * (Complex.exp ((ε:ℂ) * Complex.I) * z)
            = 2 * ((((‖z‖ - 3 * ε) / ε * 2 * (4 * ε / ‖z‖) : ℝ) : ℂ) * (Complex.exp ((ε:ℂ) * Complex.I) * z)) := by
              push_cast; ring
          _ = z := h
          _ = ((1:ℝ):ℂ) * z := by simp
      · have hr : 0 < ‖z‖ := by linarith
        have : 0 < ‖z‖ - 3 * ε := by linarith
        positivity
    · exfalso
      have h4 := not_lt.mp h3
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h4; simp at h4; linarith
      rw [psi_4 h4 hε] at h
      have hρ := rot_norm ε (phi z)
      rw [phi_eq, phi_eq] at h
      have hρ1 : ‖rot ε (cc ‖z‖ * z)‖ ≤ 1 := by
        rw [← phi_eq]; rw [rot_norm]; exact phi_norm_le hz
      generalize hρdef : ‖rot ε (cc ‖z‖ * z)‖ = ρ at h hρ1
      have hρ0 : 0 ≤ ρ := by rw [← hρdef]; exact norm_nonneg _
      have hmul : cc ρ * cc ‖z‖ * Complex.exp ((ε : ℂ) * Complex.I) = 1 := by
        apply mul_right_cancel₀ hz0
        calc _ = cc ρ * rot ε (cc ‖z‖ * z) := by simp only [rot]; ring
          _ = z := h
          _ = 1 * z := (one_mul _).symm
      exact key_im hρ0 hρ1 (norm_nonneg _) hz (θ := ε) hε (by linarith) hmul
  · intro h
    have : ‖z‖ ≤ 2 * ε := by rw [h, norm_mul]; simp; linarith
    rw [psi_1 this, phi_small (by linarith), h]

lemma part4 (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (ha : ‖a‖ < ε) {b : ℂ} (hb : ‖b‖ < ε)
    (hz : ‖z‖ ≤ 1) : psi ε b (psi ε a z) = z ↔ z = b := by
  have hpi := Real.pi_gt_three
  constructor
  · intro h
    by_cases h1 : ‖z‖ ≤ 2 * ε
    · rw [psi_1 h1, psi_1 (by linarith)] at h; exact h.symm
    by_cases h2 : ‖z‖ ≤ 3 * ε
    · exfalso
      have hn := psi_2_norm hε ha (not_le.mp h1) h2
      have := psi_small_norm hε hb (show ‖psi ε a z‖ ≤ 3 * ε by linarith)
      rw [h] at this; linarith [not_le.mp h1]
    by_cases h3 : ‖z‖ < 4 * ε
    · exfalso
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h2; simp at h2; linarith
      have hn := norm_psi_3 (a := a) hε hε1 (not_le.mp h2) h3
      by_cases h4 : ‖psi ε a z‖ ≤ 3 * ε
      · have := psi_small_norm hε hb h4
        rw [h] at this; linarith [not_le.mp h2]
      · obtain ⟨l1, hl1, e1⟩ := psi_pos (a := a) hε hε1 (not_le.mp h2) (by linarith)
        obtain ⟨l2, hl2, e2⟩ := psi_pos (a := b) hε hε1 (not_le.mp h4) (by rw [hn]; linarith)
        rw [e2, e1] at h
        apply no_real (l := l2 * l1) (μ := 1) (θ := 2 * ε) (z := z) (by positivity) (by linarith)
          (by linarith) hz0
        rw [← exp_two]
        push_cast at h ⊢
        calc _ = ((l2:ℂ) * (Complex.exp (↑ε * Complex.I) * ((l1:ℂ) * (Complex.exp (↑ε * Complex.I) * z)))) := by ring
          _ = _ := by rw [h]; simp
    · exfalso
      have h4 := not_lt.mp h3
      have hz0 : z ≠ 0 := by intro h0; rw [h0] at h4; simp at h4; linarith
      rw [psi_4 h4 hε] at h
      have hρ := rot_norm ε (phi z)
      have hρ1 : 4 * ε ≤ ‖rot ε (phi z)‖ := by rw [rot_norm]; exact phi_ge hε.le (by linarith) h4 hz
      have hρ2 : ‖rot ε (phi z)‖ ≤ 1 := by rw [rot_norm]; exact phi_norm_le hz
      rw [psi_4 hρ1 hε, phi_eq (rot ε (phi z)), phi_eq z] at h
      rw [phi_eq z] at hρ2
      generalize hρdef : ‖rot ε (cc ‖z‖ * z)‖ = ρ at h hρ2
      have hρ0 : 0 ≤ ρ := by rw [← hρdef]; exact norm_nonneg _
      have hmul : cc ρ * cc ‖z‖ * Complex.exp (((2 * ε : ℝ) : ℂ) * Complex.I) = 1 := by
        apply mul_right_cancel₀ hz0
        calc _ = rot ε (cc ρ * rot ε (cc ‖z‖ * z)) := by rw [← exp_two]; simp only [rot]; ring
          _ = z := h
          _ = 1 * z := (one_mul _).symm
      exact key_im hρ0 hρ2 (norm_nonneg _) hz (θ := 2 * ε) (by linarith) (by linarith) hmul
  · intro h
    rw [h, psi_1 (a := a) (z := b) (by linarith), psi_1 (a := b) (z := a) (by linarith)]

end main

lemma memD {z : ℂ} : z ∈ D ↔ ‖z‖ ≤ 1 := by simp [D]

end PsiAux


namespace NearAux
open L2Aux PsiAux

lemma cc_small {s : ℝ} (h : s ≤ 1 / 3) : cc s = 2 := by
  simp only [cc]; rw [max_eq_right h]
  have e1 : ((1 - 1 / 3) / (1 / 3) : ℝ) = 2 := by norm_num
  have e2 : ((3 * (1 / 3) - 1) / (2 * (1 / 3)) : ℝ) = 0 := by norm_num
  rw [e1, e2]; simp

lemma cc_im_pos {s : ℝ} (h : 1 / 3 < s) : 0 < (cc s).im := by
  have hm : max s (1 / 3) = s := max_eq_left h.le
  have hs : 0 < s := by linarith
  simp only [cc, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, om_re, om_im, hm]
  have : 0 < Real.sqrt 2 / 2 := by positivity
  have h3 : 0 < (3 * s - 1) / (2 * s) := div_pos (by linarith) (by linarith)
  nlinarith

lemma phi_phi {z : ℂ} (hz : ‖z‖ ≤ 1) (h : phi (phi z) = z) : z = 0 := by
  by_contra hz0
  have hρ1 : ‖phi z‖ ≤ 1 := phi_norm_le hz
  have h' : cc ‖phi z‖ * (cc ‖z‖ * z) = z := by
    calc cc ‖phi z‖ * (cc ‖z‖ * z) = cc ‖phi z‖ * phi z := by rw [← phi_eq z]
      _ = phi (phi z) := (phi_eq _).symm
      _ = z := h
  obtain ⟨a1, a2, a3, -, -⟩ := cc_props (norm_nonneg (phi z)) hρ1
  obtain ⟨b1, b2, b3, -, -⟩ := cc_props (norm_nonneg z) hz
  generalize hAdef : cc ‖phi z‖ = A at h' a1 a2 a3
  generalize hBdef : cc ‖z‖ = B at h' b1 b2 b3
  have hAB : A * B = 1 := by
    apply mul_right_cancel₀ hz0
    calc A * B * z = A * (B * z) := by ring
      _ = z := h'
      _ = 1 * z := (one_mul _).symm
  have him := congrArg Complex.im hAB
  have hre := congrArg Complex.re hAB
  simp only [Complex.mul_im, Complex.mul_re, Complex.one_im, Complex.one_re] at him hre
  have e1 : A.im = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A.re) b1, mul_nonneg a1 (by linarith : (0:ℝ) ≤ B.re)]
  have e2 : B.im = 0 := by nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ A.re) b1, mul_nonneg a1 (by linarith : (0:ℝ) ≤ B.re)]
  have hs1 : ‖phi z‖ ≤ 1 / 3 := by
    by_contra h'; have := cc_im_pos (not_le.mp h'); rw [hAdef, e1] at this; exact lt_irrefl _ this
  have hs2 : ‖z‖ ≤ 1 / 3 := by
    by_contra h'; have := cc_im_pos (not_le.mp h'); rw [hBdef, e2] at this; exact lt_irrefl _ this
  rw [← hAdef, ← hBdef, cc_small hs1, cc_small hs2] at hAB
  norm_num at hAB

lemma deriv_zero_loc (f : (Fin 2 → ℂ) → (Fin 2 → ℂ)) (i j : Fin 2)
    (hd : DifferentiableWithinAt ℝ f X 0) (hji : j ≠ i) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hz : ∀ x ∈ X, ‖x i‖ < δ → x j = 0 → f x j = 0) (e : ℂ) (he : ‖e‖ ≤ 1) :
    (fderivWithin ℝ f X 0 (Pi.single i e)) j = 0 := by
  set L := fderivWithin ℝ f X 0 with hLdef
  have hL : HasFDerivWithinAt f L X 0 := hd.hasFDerivWithinAt
  set v : Fin 2 → ℂ := Pi.single i e with hv
  set γ : ℝ → (Fin 2 → ℂ) := fun t => t • v with hγdef
  have hγ : ∀ t, HasDerivAt γ v t := by
    intro t
    simpa using (hasDerivAt_id t).smul_const v
  have hmem : ∀ t ∈ Set.Icc (0:ℝ) (δ / 2), γ t ∈ X ∧ ‖γ t i‖ < δ ∧ γ t j = 0 := by
    intro t ht
    have ht0 := ht.1
    have ht1 := ht.2
    have hti : ‖γ t i‖ < δ := by
      simp only [hγdef, hv, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
      nlinarith [norm_nonneg e]
    refine ⟨?_, hti, by simp [hγdef, hv, Pi.single_apply, hji]⟩
    rw [mem_X]
    intro k
    by_cases hk : k = i
    · subst hk; simp only [D, Metric.mem_closedBall, dist_zero_right]; linarith
    · simp [D, hγdef, hv, Pi.single_apply, hk]
  have hγ0 : γ 0 = 0 := by simp [hγdef]
  have hcomp := hL.comp_hasDerivWithinAt_of_eq (x := (0:ℝ)) (hγ 0).hasDerivWithinAt
    (fun t ht => (hmem t ht).1) hγ0.symm
  have hcj := (hasDerivWithinAt_pi.mp hcomp) j
  have hzero : HasDerivWithinAt (fun t : ℝ => (f (γ t)) j) 0 (Set.Icc (0:ℝ) (δ / 2)) 0 := by
    refine (hasDerivWithinAt_const (0:ℝ) _ (0:ℂ)).congr (fun t ht => ?_) ?_
    · exact hz _ (hmem t ht).1 (hmem t ht).2.1 (hmem t ht).2.2
    · have := hmem 0 ⟨le_rfl, by linarith⟩
      exact hz _ this.1 this.2.1 this.2.2
  exact (uniqueDiffOn_Icc (by linarith : (0:ℝ) < δ / 2) 0 ⟨le_rfl, by linarith⟩).eq_deriv _ hcj hzero

def two (f g : ℂ → ℂ) (i : Fin 2) : Fin 2 → ℂ → ℂ := fun k => if k = i then f else g

lemma two_i (f g : ℂ → ℂ) (i : Fin 2) (w : ℂ) : two f g i i w = f w := by simp [two]
lemma two_j (f g : ℂ → ℂ) (i : Fin 2) (w : ℂ) : two f g i (i + 1) w = g w := by
  simp [two, fin_ne i]

lemma two_mem (i : Fin 2) (f g : ℂ → ℂ) (hf : ContinuousOn f D ∧ Set.MapsTo f D D)
    (hg : ContinuousOn g D ∧ Set.MapsTo g D D) (hu1 : ∃! z, z ∈ D ∧ f (g z) = z)
    (hu2 : ∃! z, z ∈ D ∧ g (f z) = z) : Gxi (two f g i) ∈ U0 := by
  apply Gxi_mem
  · intro k
    by_cases hk : k = i
    · subst hk; simpa [two] using hf
    · have : k = i + 1 := fin_eq k i hk
      subst this; simpa [two, fin_ne i] using hg
  · intro k
    by_cases hk : k = i
    · subst hk; simpa only [two_i, two_j] using hu1
    · have : k = i + 1 := fin_eq k i hk
      subst this; simpa only [fin_pp, two_i, two_j] using hu2

lemma two_nash (i : Fin 2) (f g : ℂ → ℂ) {x : Fin 2 → ℂ} (hx : x ∈ X)
    (h1 : x i = f (x (i + 1))) (h2 : x (i + 1) = g (x i)) : IsNash (Gxi (two f g i)) x := by
  apply Gxi_nash _ hx
  intro k
  by_cases hk : k = i
  · subst hk; rw [two_i]; exact h1
  · have : k = i + 1 := fin_eq k i hk
    subst this
    rw [fin_pp, two_j]; exact h2

lemma near_one {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (h : ℂ → ℂ)
    (hh : h = phi ∨ ∃ a, ‖a‖ < ε ∧ h = psi ε a) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖h w - phi w‖ ≤ 16 * ε ∧ ‖h w‖ ≤ 1 := by
  rcases hh with rfl | ⟨a, ha, rfl⟩
  · simp [phi_norm_le hw]; linarith
  · exact ⟨psi_bound hε hε1 ha hw, psi_mem hε hε1 ha hw⟩

lemma near_two {ε η : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) (hη : 128 * ε ≤ η) (i : Fin 2)
    (f g : ℂ → ℂ) (hf : f = phi ∨ ∃ a, ‖a‖ < ε ∧ f = psi ε a)
    (hg : g = phi ∨ ∃ a, ‖a‖ < ε ∧ g = psi ε a) : IsNear (Gxi (two f g i)) Gamma0 η := by
  intro k x hx
  have hxD := mem_X.mp hx
  have hu : ‖x k‖ ≤ 1 := by simpa [D] using hxD k
  have hw : ‖x (k + 1)‖ ≤ 1 := by simpa [D] using hxD (k + 1)
  have hh : two f g i k = f ∨ two f g i k = g := by
    by_cases hk : k = i
    · left; simp [two, hk]
    · right; simp [two, hk]
  have hc : two f g i k = phi ∨ (∃ a, ‖a‖ < ε ∧ two f g i k = psi ε a) := by
    rcases hh with h | h <;> rw [h]
    · exact hf
    · exact hg
  obtain ⟨b1, b2⟩ := near_one hε hε1 _ hc hw
  have hphi := phi_norm_le hw
  set p := ‖x k - two f g i k (x (k + 1))‖ with hp
  set q := ‖x k - phi (x (k + 1))‖ with hq
  have hpq : |q - p| ≤ 16 * ε := by
    have := abs_norm_sub_norm_le (x k - phi (x (k + 1))) (x k - two f g i k (x (k + 1)))
    have e : (x k - phi (x (k + 1))) - (x k - two f g i k (x (k + 1))) =
        two f g i k (x (k + 1)) - phi (x (k + 1)) := by ring
    rw [e] at this; exact this.trans b1
  have hp2 : p ≤ 2 := by
    calc p ≤ ‖x k‖ + ‖two f g i k (x (k + 1))‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hq2 : q ≤ 2 := by
    calc q ≤ ‖x k‖ + ‖phi (x (k + 1))‖ := norm_sub_le _ _
      _ ≤ 2 := by linarith
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := norm_nonneg _
  show |(-p ^ 2) - (-q ^ 2)| < η
  have : |(-p ^ 2) - (-q ^ 2)| = |q - p| * (q + p) := by
    rw [show (-p ^ 2) - (-q ^ 2) = (q - p) * (q + p) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q + p)]
  rw [this]
  have h4 : q + p ≤ 4 := by linarith
  calc |q - p| * (q + p) ≤ (16 * ε) * 4 :=
        mul_le_mul hpq h4 (by linarith) (by positivity)
    _ < η := by linarith

lemma hurwitz_block (J4 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (i : Fin 2)
    (hlow : ∀ k l, J4 (i + 1, k) (i, l) = 0)
    (hHur : FatkhullinPolyak.Discrete.IsHurwitz
      (Matrix.reindex finProdFinEquiv finProdFinEquiv J4)) :
    FatkhullinPolyak.Discrete.IsHurwitz (fun k l => J4 (i, k) (i, l) : Matrix (Fin 2) (Fin 2) ℝ) := by
  intro z hz
  obtain ⟨v, hv, hMv⟩ := eigvec_of_spec _ z hz
  set w : Fin 2 × Fin 2 → ℂ := fun p => if p.1 = i then v p.2 else 0 with hw
  have hw0 : w ≠ 0 := by
    intro h; apply hv; ext l
    have := congrFun h (i, l); simpa [hw] using this
  have hsum : ∀ a k, ((J4.map (algebraMap ℝ ℂ)).mulVec w) (a, k)
      = ∑ l, ((J4 (a, k) (i, l) : ℝ) : ℂ) * v l := by
    intro a k
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [hw, hb]) (by simp)]
    simp [hw]
  have hMw : (J4.map (algebraMap ℝ ℂ)).mulVec w = z • w := by
    ext ⟨a, k⟩
    rw [hsum]
    by_cases ha : a = i
    · subst ha
      have := congrFun hMv k
      simp [Matrix.mulVec, dotProduct, Matrix.map, Fin.sum_univ_two] at this
      simp [hw, Fin.sum_univ_two, this]
    · have : a = i + 1 := fin_eq a i ha
      subst this
      simp [hlow, hw, ha]
  have hspec : z ∈ spectrum ℂ (((Matrix.reindex finProdFinEquiv finProdFinEquiv) J4).map
      (algebraMap ℝ ℂ)) := by
    have h1 : z ∈ spectrum ℂ (J4.map (algebraMap ℝ ℂ)) :=
      spec_of_eigvec _ z w hw0 hMw
    have h2 := (AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv)
      (J4.map (algebraMap ℝ ℂ))).symm ▸ h1
    convert h2 using 2
    ext p q
    simp [Matrix.reindexAlgEquiv_apply, Matrix.reindex_apply]
  exact hHur z hspec

end NearAux

open NearAux L2Aux PsiAux in
theorem solution (U : Set Game) (hU : ∀ G ∈ U, ∃! x, IsNash G x)
    (F : (Fin 2 → ℂ) → Game → (Fin 2 → ℂ))
    (hnbhd : ∃ η > (0 : ℝ), ∀ G ∈ U0, IsNear G Gamma0 η → G ∈ U)
    (hF : Uncoupled U F) (hNC : NashConvergent U F) :
    (∀ i : Fin 2, ∀ᶠ w in nhds (0 : ℂ),
        F (fun m => if m = i then 2 * w else w) Gamma0 i = 0) ∧
      ∀ i : Fin 2, FatkhullinPolyak.Discrete.IsHurwitz (ownJac F Gamma0 i 0) := by
  obtain ⟨η, hη, hnb⟩ := hnbhd
  set ε : ℝ := min (1 / 200) (η / 128) with hεdef
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 100 := (min_le_left _ _).trans (by norm_num)
  have h128 : 128 * ε ≤ η := by
    have := min_le_right (1 / 200 : ℝ) (η / 128); linarith
  have hε3 : ε ≤ 1 / 100 := hε1
  have hphi0 : phi 0 = 0 := by rw [phi_small (by simp)]; simp
  -- Gamma0
  have hphiD : ContinuousOn phi D ∧ Set.MapsTo phi D D :=
    ⟨phi_cont.continuousOn, fun z hz => memD.mpr (phi_norm_le (memD.mp hz))⟩
  have hΓU0 : Gamma0 ∈ U0 := by
    have : Gxi (fun _ => phi) ∈ U0 := by
      apply Gxi_mem
      · intro k; exact hphiD
      · intro k
        refine ⟨0, ⟨memD.mpr (by simp), ?_⟩, ?_⟩
        · simp [hphi0]
        · rintro z ⟨hz, h⟩; exact phi_phi (memD.mp hz) h
    exact this
  have hΓU : Gamma0 ∈ U := hnb Gamma0 hΓU0 (fun k x hx => by simpa using hη)
  have hX0 : (0 : Fin 2 → ℂ) ∈ X := mem_X.mpr (fun k => memD.mpr (by simp))
  have hΓnash : IsNash Gamma0 0 := by
    have : IsNash (Gxi (fun _ => phi)) 0 := by
      apply Gxi_nash _ hX0
      intro k; simp [hphi0]
    exact this
  -- helper: games in U
  have hmemU : ∀ (i : Fin 2) (f g : ℂ → ℂ), (ContinuousOn f D ∧ Set.MapsTo f D D) →
      (ContinuousOn g D ∧ Set.MapsTo g D D) → (∃! z, z ∈ D ∧ f (g z) = z) →
      (∃! z, z ∈ D ∧ g (f z) = z) → (f = phi ∨ ∃ a, ‖a‖ < ε ∧ f = psi ε a) →
      (g = phi ∨ ∃ a, ‖a‖ < ε ∧ g = psi ε a) → Gxi (two f g i) ∈ U := by
    intro i f g hf hg hu1 hu2 hfc hgc
    exact hnb _ (two_mem i f g hf hg hu1 hu2) (near_two hε hε1 h128 i f g hfc hgc)
  have hpsiD : ∀ a : ℂ, ‖a‖ < ε → ContinuousOn (psi ε a) D ∧ Set.MapsTo (psi ε a) D D :=
    fun a ha => ⟨(psi_cont hε hε1 a).continuousOn,
      fun z hz => memD.mpr (psi_mem hε hε1 ha (memD.mp hz))⟩
  have h2aD : ∀ a : ℂ, ‖a‖ < ε → ‖2 * a‖ ≤ 2 * ε := by
    intro a ha
    have : ‖(2:ℂ)‖ = 2 := by simp
    rw [norm_mul, this]; linarith
  have hpsi2a : ∀ a : ℂ, ‖a‖ < ε → psi ε a (2 * a) = a := fun a ha => psi_1 (h2aD a ha)
  have hphia : ∀ a : ℂ, ‖a‖ < ε → phi a = 2 * a := fun a ha => phi_small (by linarith)
  -- H_a
  have hHU : ∀ (i : Fin 2) (a : ℂ), ‖a‖ < ε → Gxi (two phi (psi ε a) i) ∈ U := by
    intro i a ha
    have h2a : 2 * a ∈ D := memD.mpr (by linarith [h2aD a ha])
    apply hmemU i phi (psi ε a) hphiD (hpsiD a ha) _ _ (Or.inl rfl) (Or.inr ⟨a, ha, rfl⟩)
    · refine ⟨2 * a, ⟨h2a, ?_⟩, ?_⟩
      · exact (part3 hε hε1 ha (memD.mp h2a)).mpr rfl
      · rintro z ⟨hz, h⟩
        exact (part3 hε hε1 ha (memD.mp hz)).mp h
    · refine ⟨a, ⟨memD.mpr (by linarith), ?_⟩, ?_⟩
      · rw [hphia a ha, hpsi2a a ha]
      · rintro z ⟨hz, h⟩
        have hz' : phi z ∈ D := hphiD.2 hz
        have h3 := (part3 hε hε1 ha (memD.mp hz')).mp (by rw [h])
        rw [← h, h3, hpsi2a a ha]
  have hxX : ∀ (i : Fin 2) (a : ℂ), ‖a‖ < ε →
      (fun m => if m = i then 2 * a else a : Fin 2 → ℂ) ∈ X := by
    intro i a ha
    rw [mem_X]; intro k
    by_cases hk : k = i
    · simp only [hk, if_true]; exact memD.mpr (by linarith [h2aD a ha])
    · simp only [hk, if_false]; exact memD.mpr (by linarith)
  have hHnash : ∀ (i : Fin 2) (a : ℂ), ‖a‖ < ε →
      IsNash (Gxi (two phi (psi ε a) i)) (fun m => if m = i then 2 * a else a) := by
    intro i a ha
    have hxX := hxX i a ha
    apply two_nash i phi (psi ε a) hxX
    · simp [fin_ne i, hphia a ha]
    · simp [fin_ne i, hpsi2a a ha]
  have hHi : ∀ (i : Fin 2) (a : ℂ), ∀ s ∈ X, Gxi (two phi (psi ε a) i) i s = Gamma0 i s := by
    intro i a s hs
    show -‖s i - two phi (psi ε a) i i (s (i + 1))‖ ^ 2 = -‖s i - phi (s (i + 1))‖ ^ 2
    rw [two_i]
  refine ⟨fun i => ?_, fun i => ?_⟩
  · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with w hw
    have hw' : ‖w‖ < ε := by simpa using hw
    obtain ⟨h0, -⟩ := hNC _ (hHU i w hw') _ (hHnash i w hw')
    have := hF _ (hHU i w hw') Gamma0 hΓU i (hHi i w) _ (hxX i w hw')
    rw [← this]; exact congrFun h0 i
  · have hε0 : ‖(0:ℂ)‖ < ε := by simpa using hε
    have hH0U := hHU i 0 hε0
    set H0 : Game := Gxi (two phi (psi ε 0) i) with hH0
    have hpsi00 : psi ε 0 0 = 0 := psi_1 (by simp; linarith)
    have hn0 : IsNash H0 0 := by
      apply two_nash i phi (psi ε 0) hX0
      · simp [hphi0]
      · simp [hpsi00]
    obtain ⟨h0, hCD, hHur, -⟩ := hNC H0 hH0U 0 hn0
    have hvan : ∀ x ∈ X, ‖x i‖ < ε → x (i + 1) = 0 → F x H0 (i + 1) = 0 := by
      intro x hx hxi hxj
      have hxD : x i ∈ D := mem_X.mp hx i
      have hb2 : ‖x i‖ ≤ 2 * ε := by linarith
      have hψ0 : psi ε 0 (x i) = 0 := psi_1 hb2
      have hψb0 : psi ε (x i) 0 = x i := psi_1 (by simp; linarith)
      have hMU : Gxi (two (psi ε (x i)) (psi ε 0) i) ∈ U := by
        apply hmemU i _ _ (hpsiD _ hxi) (hpsiD 0 hε0) _ _ (Or.inr ⟨_, hxi, rfl⟩)
          (Or.inr ⟨0, hε0, rfl⟩)
        · refine ⟨x i, ⟨hxD, ?_⟩, ?_⟩
          · rw [hψ0, hψb0]
          · rintro z ⟨hz, h⟩
            exact (part4 hε hε1 hε0 hxi (memD.mp hz)).mp h
        · refine ⟨0, ⟨memD.mpr (by simp), ?_⟩, ?_⟩
          · rw [hψb0, hψ0]
          · rintro z ⟨hz, h⟩
            exact (part4 hε hε1 hxi hε0 (memD.mp hz)).mp h
      have hnash : IsNash (Gxi (two (psi ε (x i)) (psi ε 0) i)) x := by
        apply two_nash i _ _ hx
        · rw [hxj, hψb0]
        · rw [hxj, hψ0]
      obtain ⟨hz, -⟩ := hNC _ hMU x hnash
      have := hF _ hH0U _ hMU (i + 1) (fun s hs => by
        show -‖s (i + 1) - two phi (psi ε 0) i (i + 1) (s (i + 1 + 1))‖ ^ 2 =
          -‖s (i + 1) - two (psi ε (x i)) (psi ε 0) i (i + 1) (s (i + 1 + 1))‖ ^ 2
        rw [two_j, two_j]) x hx
      rw [this]; exact congrFun hz (i + 1)
    have hdH : DifferentiableWithinAt ℝ (fun x => F x H0) X 0 := hCD.differentiableOn one_ne_zero 0 hX0
    have hCDG := (hNC Gamma0 hΓU 0 hΓnash).2.1
    have hdG : DifferentiableWithinAt ℝ (fun x => F x Gamma0) X 0 :=
      hCDG.differentiableOn one_ne_zero 0 hX0
    have hFi : ∀ x ∈ X, F x Gamma0 i = F x H0 i := fun x hx =>
      hF Gamma0 hΓU H0 hH0U i (fun s hs => (hHi i 0 s hs).symm) x hx
    have hcomp : ∀ v, (fderivWithin ℝ (fun x => F x Gamma0) X 0 v) i
        = (fderivWithin ℝ (fun x => F x H0) X 0 v) i := by
      intro v
      have a := (hasFDerivWithinAt_pi'.mp hdG.hasFDerivWithinAt) i
      have b := (hasFDerivWithinAt_pi'.mp hdH.hasFDerivWithinAt) i
      have b' : HasFDerivWithinAt (fun x => F x Gamma0 i)
          ((ContinuousLinearMap.proj i).comp (fderivWithin ℝ (fun x => F x H0) X 0)) X 0 :=
        b.congr (fun x hx => hFi x hx) (hFi 0 hX0)
      have := (uniq_X 0 hX0).eq a b'
      exact congrArg (fun m => m v) this
    have hown : ownJac F Gamma0 i 0 = fun k l => jac F H0 0 (i, k) (i, l) := by
      ext k l
      simp only [ownJac, ownJacOf, jac, jacOf]
      rw [hcomp]
    have hlow : ∀ k l, jac F H0 0 (i + 1, k) (i, l) = 0 := by
      intro k l
      simp only [jac, jacOf]
      have hb : ‖basisVec l‖ ≤ 1 := by fin_cases l <;> simp [basisVec]
      have := deriv_zero_loc (fun x => F x H0) i (i + 1) hdH (fin_ne i) ε hε (by linarith)
        (fun x hx hxi hxj => hvan x hx hxi hxj) (basisVec l) hb
      rw [this]; fin_cases k <;> simp [coord]
    rw [hown]
    exact hurwitz_block _ i hlow hHur
