-- Prove2me | solution 1 for CoherenceUncertainty.Qubit.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:33:05.593737+00:00
-- url     : https://prove2.me/submissions/4b52dc66-1d05-44ba-8b2d-f459c573f252

import Mathlib
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_a3.hex_ab.Def_WildeQIT_binaryEntropy
import Definitions.hex_f0.hex_1a.Def_CoherenceUncertainty_Qubit_Model

open CoherenceUncertainty.Qubit

lemma mg_binary_eq (y : ℝ) : WildeQIT.binaryEntropy y = Real.binEntropy y / Real.log 2 := by
  unfold WildeQIT.binaryEntropy Real.binEntropy Real.logb
  rw [Real.log_inv, Real.log_inv]; ring

lemma mg_fp_eq (p x : ℝ) : fp p x = Real.binEntropy (x * p + (1 - x) * (1 - p)) / Real.log 2 := by
  unfold fp; rw [mg_binary_eq]

lemma mg_fp_symm (p x : ℝ) : fp p (1 - x) = fp p x := by
  rw [mg_fp_eq, mg_fp_eq, ← Real.binEntropy_one_sub]
  congr 2; ring

lemma mg_fp_concave (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ConcaveOn ℝ (Set.Icc (0:ℝ) 1) (fp p) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 := hx.1; have hx1 := hx.2; have hy0 := hy.1; have hy1 := hy.2
  have hyx : ∀ z ∈ Set.Icc (0:ℝ) 1, z * p + (1 - z) * (1 - p) ∈ Set.Icc (0:ℝ) 1 := by
    intro z hz
    constructor <;> nlinarith [hz.1, hz.2]
  have key := Real.strictConcave_binEntropy.concaveOn.2 (hyx x hx) (hyx y hy) ha hb hab
  simp only [smul_eq_mul] at key ⊢
  rw [mg_fp_eq, mg_fp_eq, mg_fp_eq]
  have e : (a * x + b * y) * p + (1 - (a * x + b * y)) * (1 - p)
      = a * (x * p + (1 - x) * (1 - p)) + b * (y * p + (1 - y) * (1 - p)) := by
    have : b = 1 - a := by linarith
    subst this; ring
  rw [e, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right key hl.le

lemma mg_fp_anti (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    AntitoneOn (fp p) (Set.Icc (1/2:ℝ) 1) := by
  have hc := mg_fp_concave p hp0 hp1
  intro x hx y hy hxy
  -- x ≤ y in [1/2,1]; x between 1-y and y
  have h1 : (0:ℝ) ≤ 1 - y := by linarith [hy.2]
  have hxm : x ∈ Set.Icc (1 - y) y := ⟨by linarith [hx.1, hy.1], hxy⟩
  have hyI : y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.1], hy.2⟩
  have hyI' : 1 - y ∈ Set.Icc (0:ℝ) 1 := ⟨h1, by linarith [hy.1]⟩
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.1], hx.2⟩
  have hlt : 1 - y ≤ y := by linarith [hy.1]
  by_cases hyy : 1 - y = y
  · have : x = y := by linarith [hxm.1, hxm.2]
    rw [this]
  have hlt' : 1 - y < y := lt_of_le_of_ne hlt hyy
  -- x = λ (1-y) + (1-λ) y
  set l := (y - x) / (y - (1 - y)) with hl
  have hd : 0 < y - (1 - y) := by linarith
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hd]; linarith [hxm.1]
  have hxe : x = l * (1 - y) + (1 - l) * y := by
    rw [hl]; field_simp; ring
  have := hc.2 hyI' hyI hl0 (by linarith : (0:ℝ) ≤ 1 - l) (by ring)
  simp only [smul_eq_mul] at this
  rw [← hxe, mg_fp_symm] at this
  nlinarith [this]

lemma mg_spread (F : ℝ → ℝ) (S : Set ℝ) (hF : ConcaveOn ℝ S F) {a b c d : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≤ b) (hbd : b ≤ d) (hac : a ≤ c) (hcd : c ≤ d) (hs : b + c = a + d) :
    F a + F d ≤ F b + F c := by
  by_cases h : a = d
  · have hb' : b = a := by linarith
    have hc' : c = a := by linarith
    rw [hb', hc', ← h]
  have hlt : a < d := lt_of_le_of_ne (le_trans hab hbd) h
  have hdd : 0 < d - a := by linarith
  set l := (d - b) / (d - a) with hl
  have hl0 : 0 ≤ l := div_nonneg (by linarith) hdd.le
  have hl1 : l ≤ 1 := by rw [hl, div_le_one hdd]; linarith
  have hbe : b = l * a + (1 - l) * d := by rw [hl]; field_simp; ring
  have hce : c = (1 - l) * a + l * d := by
    have : c = a + d - b := by linarith
    rw [this, hbe]; ring
  have h1 := hF.2 ha hd hl0 (by linarith : (0:ℝ) ≤ 1 - l) (by ring)
  have h2 := hF.2 ha hd (by linarith : (0:ℝ) ≤ 1 - l) hl0 (by ring)
  simp only [smul_eq_mul] at h1 h2
  rw [← hbe] at h1; rw [← hce] at h2
  nlinarith

lemma mg_main (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s u v : ℝ)
    (hs0 : 1/2 ≤ s) (hs1 : s ≤ 1) (hu0 : 1/2 ≤ u) (hu1 : u ≤ 1) (hv0 : 1/2 ≤ v) (hv1 : v ≤ 1)
    (huv : u + v ≤ 1 + s) : fp p 1 + fp p s ≤ fp p u + fp p v := by
  have hc := (mg_fp_concave p hp0 hp1).subset (Set.Icc_subset_Icc (by norm_num : (0:ℝ) ≤ 1/2) (le_refl (1:ℝ))) (convex_Icc (1/2:ℝ) 1)
  have han := mg_fp_anti p hp0 hp1
  have mem : ∀ z : ℝ, 1/2 ≤ z → z ≤ 1 → z ∈ Set.Icc (1/2:ℝ) 1 := fun z h1 h2 => ⟨h1, h2⟩
  have m1 : (1:ℝ) ∈ Set.Icc (1/2:ℝ) 1 := mem 1 (by norm_num) le_rfl
  have mh : (1/2:ℝ) ∈ Set.Icc (1/2:ℝ) 1 := mem (1/2) le_rfl (by norm_num)
  wlog hvu : v ≤ u generalizing u v
  · have := this v u hv0 hv1 hu0 hu1 (by linarith) (by linarith)
    linarith
  by_cases h32 : 3/2 ≤ u + v
  · -- spread to (u+v-1, 1)
    have := mg_spread (fp p) _ hc (mem (u+v-1) (by linarith) (by linarith)) (mem v hv0 hv1)
      (mem u hu0 hu1) m1 (by linarith) (by linarith) (by linarith)
      (by linarith) (by ring)
    have h2 := han (mem (u+v-1) (by linarith) (by linarith)) (mem s hs0 hs1) (by linarith)
    linarith
  · push_neg at h32
    have := mg_spread (fp p) _ hc mh (mem v hv0 hv1)
      (mem u hu0 hu1) (mem (u+v-1/2) (by linarith) (by linarith)) (by linarith) (by linarith)
      (by linarith) (by linarith) (by ring)
    have h2 := han (mem (u+v-1/2) (by linarith) (by linarith)) m1 (by linarith)
    have h3 := han mh (mem s hs0 hs1) hs0
    linarith

theorem min_g_lem (p c a b : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hc0 : 1 / 2 ≤ c) (hc1 : c ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hlo : 1 - Real.sqrt c ≤ a + b) (hhi : a + b ≤ 1 + Real.sqrt c)
    (hdiff : |a - b| ≤ Real.sqrt (1 - c)) :
    fp p 0 + fp p (Real.sqrt c) ≤ fp p a + fp p b := by
  have hs : Real.sqrt (1 - c) ≤ Real.sqrt c := Real.sqrt_le_sqrt (by linarith)
  have hs0 : 1/2 ≤ Real.sqrt c := by
    rw [show (1/2:ℝ) = Real.sqrt (1/4) by
      rw [show (1/4:ℝ) = (1/2)^2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hs1 : Real.sqrt c ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hc1
  set s := Real.sqrt c
  have hab := abs_le.mp (hdiff.trans hs)
  have h0 : fp p 0 = fp p 1 := by rw [← mg_fp_symm p 1]; norm_num
  rw [h0]
  have ea : fp p a = fp p (max a (1 - a)) := by
    rcases le_total a (1 - a) with h | h
    · rw [max_eq_right h, mg_fp_symm]
    · rw [max_eq_left h]
  have eb : fp p b = fp p (max b (1 - b)) := by
    rcases le_total b (1 - b) with h | h
    · rw [max_eq_right h, mg_fp_symm]
    · rw [max_eq_left h]
  rw [ea, eb]
  apply mg_main p hp0 hp1 s _ _ hs0 hs1
  · rcases le_total a (1 - a) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · exact max_le (by linarith) (by linarith)
  · rcases le_total b (1 - b) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  · exact max_le (by linarith) (by linarith)
  · rcases le_total a (1 - a) with h | h <;> rcases le_total b (1 - b) with h' | h' <;>
      simp only [max_eq_right, max_eq_left, h, h'] <;> linarith [hab.1, hab.2]

open scoped ComplexOrder

lemma ent2 (M : Mat2) (hM : M.IsHermitian) (m0 m1 : ℝ) (hs : m0 + m1 = M.trace.re)
    (hp : m0 * m1 = M.det.re) :
    ShadowTomography.QuantumLB.vnEntropy M
      = -(m0 * Real.logb 2 m0) - (m1 * Real.logb 2 m1) := by
  unfold ShadowTomography.QuantumLB.vnEntropy
  rw [dif_pos hM]
  have ht := hM.trace_eq_sum_eigenvalues
  have hd := hM.det_eq_prod_eigenvalues
  simp only [Fin.sum_univ_two, Fin.prod_univ_two] at ht hd ⊢
  set e0 := hM.eigenvalues 0
  set e1 := hM.eigenvalues 1
  have hs' : e0 + e1 = m0 + m1 := by
    have := congrArg Complex.re ht
    simp at this; linarith
  have hp' : e0 * e1 = m0 * m1 := by
    have := congrArg Complex.re hd
    simp at this; linarith
  have h0 : (m0 - e0) * (m0 - e1) = 0 := by
    have : (m0 - e0) * (m0 - e1) = m0^2 - m0*(e0+e1) + e0*e1 := by ring
    rw [this, hs', hp']; ring
  rcases mul_eq_zero.mp h0 with h | h
  · have : m0 = e0 := by linarith
    have : m1 = e1 := by linarith
    subst_vars; ring
  · have : m0 = e1 := by linarith
    have : m1 = e0 := by linarith
    subst_vars; ring

lemma dens_entries (σ : Mat2) (hσ : IsDensity σ) :
    σ 0 0 = ((σ 0 0).re : ℂ) ∧ σ 1 1 = ((1 - (σ 0 0).re : ℝ) : ℂ) ∧ σ 1 0 = star (σ 0 1) ∧
    σ.det.re = (σ 0 0).re * (1 - (σ 0 0).re) - Complex.normSq (σ 0 1) ∧
    0 ≤ σ.det.re ∧ (σ * σ).trace.re = 1 - 2 * σ.det.re := by
  obtain ⟨hpsd, htr⟩ := hσ
  have hH := hpsd.isHermitian
  have h00 : (σ 0 0).im = 0 := by
    have := hH.apply 0 0
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have h11 : (σ 1 1).im = 0 := by
    have := hH.apply 1 1
    have h2 := congrArg Complex.im this
    simp at h2; linarith
  have h10 : σ 1 0 = star (σ 0 1) := by
    have := hH.apply 0 1
    have h3 := congrArg star this
    simpa using h3
  have htr' : σ 0 0 + σ 1 1 = 1 := by
    simpa [Matrix.trace_fin_two] using htr
  have e00 : σ 0 0 = ((σ 0 0).re : ℂ) := Complex.ext (by simp) (by simp [h00])
  have e11 : σ 1 1 = ((1 - (σ 0 0).re : ℝ) : ℂ) := by
    have : σ 1 1 = 1 - σ 0 0 := by linear_combination htr'
    rw [this]; apply Complex.ext <;> simp [h00]
  have hdet : σ.det.re = (σ 0 0).re * (1 - (σ 0 0).re) - Complex.normSq (σ 0 1) := by
    rw [Matrix.det_fin_two, h10, e11]
    conv_lhs => rw [e00]
    simp [Complex.normSq_apply, Complex.mul_re]
  have hdn : 0 ≤ σ.det.re := by
    have := hpsd.det_nonneg
    exact (Complex.nonneg_iff.mp this).1
  refine ⟨e00, e11, h10, hdet, hdn, ?_⟩
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h10]
  have := hdet
  conv_lhs => rw [e00, e11]
  simp [Complex.normSq_apply, Complex.mul_re] at this ⊢
  nlinarith

lemma U_star_mul (U : MBasis) : star (U : Mat2) * (U : Mat2) = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp U.2

lemma U_mul_star (U : MBasis) : (U : Mat2) * star (U : Mat2) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp U.2

lemma U_det (U : MBasis) : (U : Mat2).det * (star (U : Mat2)).det = 1 := by
  rw [← Matrix.det_mul, U_mul_star]; simp

lemma conj_density (U : MBasis) (ρ : Mat2) (hρ : IsDensity ρ) :
    IsDensity (star (U : Mat2) * ρ * (U : Mat2)) ∧
    (star (U : Mat2) * ρ * (U : Mat2)).det = ρ.det := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact hρ.1.conjTranspose_mul_mul_same (U : Mat2)
  · have : (star (U : Mat2) * ρ * (U : Mat2)).trace = ρ.trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, U_mul_star, Matrix.mul_one]
    rw [this]; exact hρ.2
  · rw [Matrix.det_mul, Matrix.det_mul]
    have := U_det U
    calc (star (U : Mat2)).det * ρ.det * (U : Mat2).det
        = ρ.det * ((U : Mat2).det * (star (U : Mat2)).det) := by ring
      _ = ρ.det := by rw [this]; ring

lemma prob_sum (U : MBasis) (ρ : Mat2) (hρ : IsDensity ρ) : prob U ρ 0 + prob U ρ 1 = 1 := by
  have h := (conj_density U ρ hρ).1.2
  have h2 := congrArg Complex.re h
  rw [Matrix.trace_fin_two] at h2
  simpa [prob] using h2

lemma dephase_herm (U : MBasis) (ρ : Mat2) : (dephase U ρ).IsHermitian := by
  unfold dephase Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  have : Matrix.conjTranspose (Matrix.diagonal (fun i => ((prob U ρ i : ℝ) : ℂ)))
      = Matrix.diagonal (fun i => ((prob U ρ i : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext i; simp
  rw [this]
  simp [Matrix.star_eq_conjTranspose, Matrix.mul_assoc]

lemma dephase_trace (U : MBasis) (ρ : Mat2) :
    (dephase U ρ).trace = ((prob U ρ 0 + prob U ρ 1 : ℝ) : ℂ) := by
  unfold dephase
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, U_star_mul, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp [Fin.sum_univ_two]

lemma dephase_det (U : MBasis) (ρ : Mat2) :
    (dephase U ρ).det = ((prob U ρ 0 * prob U ρ 1 : ℝ) : ℂ) := by
  unfold dephase
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
  have := U_det U
  simp [Fin.prod_univ_two]
  calc (U : Mat2).det * (↑(prob U ρ 0) * ↑(prob U ρ 1)) * (star (U : Mat2)).det
      = (↑(prob U ρ 0) * ↑(prob U ρ 1)) * ((U : Mat2).det * (star (U : Mat2)).det) := by ring
    _ = _ := by rw [this]; ring

lemma dephase_ent (U : MBasis) (ρ : Mat2) (hρ : IsDensity ρ) :
    ShadowTomography.QuantumLB.vnEntropy (dephase U ρ) = WildeQIT.binaryEntropy (prob U ρ 0) := by
  have hs := prob_sum U ρ hρ
  rw [ent2 _ (dephase_herm U ρ) (prob U ρ 0) (1 - prob U ρ 0)]
  · unfold WildeQIT.binaryEntropy; ring
  · rw [dephase_trace]; simp; linarith
  · rw [dephase_det]; simp; left; linarith

lemma W_facts (U V : MBasis) :
    ‖(star (U : Mat2) * (V : Mat2)) 0 0‖^2 + ‖(star (U : Mat2) * (V : Mat2)) 1 0‖^2 = 1 ∧
    ‖(star (U : Mat2) * (V : Mat2)) 0 0‖^2 + ‖(star (U : Mat2) * (V : Mat2)) 0 1‖^2 = 1 ∧
    ‖(star (U : Mat2) * (V : Mat2)) 1 0‖^2 + ‖(star (U : Mat2) * (V : Mat2)) 1 1‖^2 = 1 ∧
    ‖(star (U : Mat2) * (V : Mat2)) 0 1‖^2 + ‖(star (U : Mat2) * (V : Mat2)) 1 1‖^2 = 1 := by
  set W := star (U : Mat2) * (V : Mat2) with hW
  have h1 : star W * W = 1 := by
    rw [hW, star_mul, star_star]
    calc (star (V : Mat2) * (U : Mat2)) * (star (U : Mat2) * (V : Mat2))
        = star (V : Mat2) * ((U : Mat2) * star (U : Mat2)) * (V : Mat2) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [U_mul_star, Matrix.mul_one]; exact U_star_mul V
  have h2 : W * star W = 1 := by
    rw [hW, star_mul, star_star]
    calc (star (U : Mat2) * (V : Mat2)) * (star (V : Mat2) * (U : Mat2))
        = star (U : Mat2) * ((V : Mat2) * star (V : Mat2)) * (U : Mat2) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [U_mul_star V, Matrix.mul_one]; exact U_star_mul U
  have e : ∀ z : ℂ, ‖z‖^2 = (star z * z).re := by
    intro z; rw [Complex.sq_norm]; simp [Complex.normSq_apply]
  have g := fun i j => congrArg Complex.re (congrFun (congrFun h1 i) j)
  have g' := fun i j => congrArg Complex.re (congrFun (congrFun h2 i) j)
  have a00 := g 0 0; have a11 := g 1 1; have b00 := g' 0 0; have b11 := g' 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, Matrix.one_apply_eq, Complex.add_re] at a00 a11 b00 b11
  simp only [e]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [add_comm, mul_comm] using a00
  · simpa [add_comm, mul_comm] using b00
  · simpa [add_comm, mul_comm] using b11
  · simpa [add_comm, mul_comm] using a11


lemma B_formula (ρ : Mat2) (hρ : IsDensity ρ) (U V : MBasis) :
    prob V ρ 0 = prob U ρ 0 * ‖(star (U : Mat2) * (V : Mat2)) 0 0‖^2
      + (1 - prob U ρ 0) * ‖(star (U : Mat2) * (V : Mat2)) 1 0‖^2
      + 2 * (((star (U : Mat2) * ρ * (U : Mat2)) 0 1) *
          (star ((star (U : Mat2) * (V : Mat2)) 0 0) * (star (U : Mat2) * (V : Mat2)) 1 0)).re := by
  set W := star (U : Mat2) * (V : Mat2) with hW
  set ρU := star (U : Mat2) * ρ * (U : Mat2) with hρU
  have hd := dens_entries ρU (conj_density U ρ hρ).1
  obtain ⟨e00, e11, e10, -, -, -⟩ := hd
  have hprob : prob U ρ 0 = (ρU 0 0).re := rfl
  have hV : star (V : Mat2) * ρ * (V : Mat2) = star W * ρU * W := by
    have : star W * ρU * W = star (V : Mat2) * (((U : Mat2) * star (U : Mat2)) * ρ *
        ((U : Mat2) * star (U : Mat2))) * (V : Mat2) := by
      simp only [hW, hρU, star_mul, star_star, Matrix.mul_assoc]
    rw [this, U_mul_star, Matrix.one_mul, Matrix.mul_one]
  have hB : prob V ρ 0 = ((star W * ρU * W) 0 0).re := by
    unfold prob; rw [hV]
  rw [hB]
  have := e00; have := e11; have := e10
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  rw [e10, e11, e00, hprob]
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sq_norm]
  ring


lemma purity_facts (ρ : Mat2) (hρ : IsDensity ρ) :
    purity ρ = 1 - 2 * ρ.det.re ∧ 0 ≤ 2 * purity ρ - 1 ∧ 2 * purity ρ - 1 ≤ 1 := by
  obtain ⟨-, -, -, hdet, hdn, hpur⟩ := dens_entries ρ hρ
  have hP : purity ρ = 1 - 2 * ρ.det.re := hpur
  refine ⟨hP, ?_, ?_⟩
  · rw [hP]
    have : 0 ≤ Complex.normSq (ρ 0 1) := Complex.normSq_nonneg _
    nlinarith [sq_nonneg (2 * (ρ 0 0).re - 1)]
  · rw [hP]; linarith

lemma ent_rho (ρ : Mat2) (hρ : IsDensity ρ) :
    ShadowTomography.QuantumLB.vnEntropy ρ
      = WildeQIT.binaryEntropy ((1 + Real.sqrt (2 * purity ρ - 1)) / 2) := by
  obtain ⟨hP, h0, h1⟩ := purity_facts ρ hρ
  have hsq := Real.sq_sqrt h0
  set r := Real.sqrt (2 * purity ρ - 1)
  have hH := hρ.1.isHermitian
  rw [ent2 ρ hH ((1 + r) / 2) ((1 - r) / 2)]
  · unfold WildeQIT.binaryEntropy; ring_nf
  · rw [hρ.2]; simp; ring
  · have : ρ.det.re = (1 - r^2) / 4 := by rw [hsq]; rw [hP]; ring
    rw [this]; ring

lemma x_facts (ρ : Mat2) (hρ : IsDensity ρ) (U : MBasis) :
    (2 * prob U ρ 0 - 1)^2 + 4 * Complex.normSq ((star (U : Mat2) * ρ * (U : Mat2)) 0 1)
        = 2 * purity ρ - 1 := by
  obtain ⟨hP, -, -⟩ := purity_facts ρ hρ
  obtain ⟨hd, hdet⟩ := conj_density U ρ hρ
  obtain ⟨-, -, -, hdd, -, -⟩ := dens_entries _ hd
  have : prob U ρ 0 = ((star (U : Mat2) * ρ * (U : Mat2)) 0 0).re := rfl
  rw [this, hP, ← hdet, hdd]; ring

lemma x_bound (ρ : Mat2) (hρ : IsDensity ρ) (U : MBasis) :
    |2 * prob U ρ 0 - 1| ≤ Real.sqrt (2 * purity ρ - 1) := by
  apply Real.abs_le_sqrt
  have := x_facts ρ hρ U
  nlinarith [Complex.normSq_nonneg ((star (U : Mat2) * ρ * (U : Mat2)) 0 1)]

lemma gram_key (ρ : Mat2) (hρ : IsDensity ρ) (U V : MBasis) :
    (2 * prob V ρ 0 - 1 - (2 * overlap U V 0 0 - 1) * (2 * prob U ρ 0 - 1))^2
      ≤ ((2 * purity ρ - 1) - (2 * prob U ρ 0 - 1)^2) * (1 - (2 * overlap U V 0 0 - 1)^2) := by
  have hB := B_formula ρ hρ U V
  obtain ⟨w1, w2, w3, w4⟩ := W_facts U V
  have hx := x_facts ρ hρ U
  set W := star (U : Mat2) * (V : Mat2) with hW
  set β := (star (U : Mat2) * ρ * (U : Mat2)) 0 1
  set A := prob U ρ 0
  have hov : overlap U V 0 0 = ‖W 0 0‖^2 := rfl
  rw [hov]
  set z := β * (star (W 0 0) * W 1 0) with hz
  have hzn : Complex.normSq z = Complex.normSq β * (‖W 0 0‖^2 * ‖W 1 0‖^2) := by
    rw [hz, map_mul, map_mul, Complex.star_def, Complex.normSq_conj, Complex.sq_norm, Complex.sq_norm]
  have hre : z.re ^ 2 ≤ Complex.normSq z := by
    rw [Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
  rw [hzn] at hre
  have hv : ‖W 1 0‖^2 = 1 - ‖W 0 0‖^2 := by linarith
  rw [hv] at hre hB
  have hrr : (2 * purity ρ - 1) - (2 * A - 1)^2 = 4 * Complex.normSq β := by linarith
  rw [hrr]
  set c0 := ‖W 0 0‖^2
  have hy : 2 * prob V ρ 0 - 1 - (2 * c0 - 1) * (2 * A - 1) = 4 * z.re := by
    rw [hB]; ring
  rw [hy]
  nlinarith [hre]

lemma cmax_eq (U V : MBasis) : cmax U V = max (overlap U V 0 0) (1 - overlap U V 0 0) := by
  obtain ⟨w1, w2, w3, w4⟩ := W_facts U V
  have o01 : overlap U V 0 1 = 1 - overlap U V 0 0 := by unfold overlap; linarith
  have o10 : overlap U V 1 0 = 1 - overlap U V 0 0 := by unfold overlap; linarith
  have o11 : overlap U V 1 1 = overlap U V 0 0 := by unfold overlap; linarith
  unfold cmax
  apply le_antisymm
  · apply Finset.sup'_le
    rintro ⟨i, j⟩ -
    fin_cases i <;> fin_cases j <;> simp [o01, o10, o11]
  · apply max_le
    · exact Finset.le_sup' (fun ij : Fin 2 × Fin 2 => overlap U V ij.1 ij.2) (Finset.mem_univ ((0:Fin 2), (0:Fin 2)))
    · rw [← o01]
      exact Finset.le_sup' (fun ij : Fin 2 × Fin 2 => overlap U V ij.1 ij.2) (Finset.mem_univ ((0:Fin 2), (1:Fin 2)))


lemma final_real (r x y κ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hκ : |κ| ≤ 1)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hg : (y - κ * x)^2 ≤ (r^2 - x^2) * (1 - κ^2)) :
    fp ((1 + r) / 2) 0 + fp ((1 + r) / 2) (Real.sqrt ((1 + |κ|) / 2))
      ≤ WildeQIT.binaryEntropy ((1 + x) / 2) + WildeQIT.binaryEntropy ((1 + y) / 2) := by
  rcases hr0.eq_or_lt with hr | hr
  · subst hr
    have hx0 : x = 0 := by have := abs_nonneg x; have : |x| ≤ 0 := hx; exact abs_nonpos_iff.mp this
    have hy0 : y = 0 := by have : |y| ≤ 0 := hy; exact abs_nonpos_iff.mp this
    subst hx0 hy0
    unfold fp
    have e : ∀ z : ℝ, z * ((1 + 0) / 2) + (1 - z) * (1 - (1 + 0) / 2) = 1/2 := by intro z; ring
    rw [e, e]; norm_num
  · -- r > 0
    have hk0 : 0 ≤ |κ| := abs_nonneg κ
    have hk1 := hκ
    set k := |κ| with hk
    -- y' = ε y
    obtain ⟨y', hy'e, hy'b, hg'⟩ : ∃ y' : ℝ, WildeQIT.binaryEntropy ((1 + y) / 2)
          = WildeQIT.binaryEntropy ((1 + y') / 2) ∧ |y'| ≤ r ∧ (y' - k * x)^2 ≤ (r^2 - x^2) * (1 - k^2) := by
      rcases le_total 0 κ with h | h
      · refine ⟨y, rfl, hy, ?_⟩
        rw [hk, abs_of_nonneg h]; exact hg
      · refine ⟨-y, ?_, by simpa using hy, ?_⟩
        · unfold WildeQIT.binaryEntropy
          have : (1 + -y) / 2 = 1 - (1 + y) / 2 := by ring
          rw [this]; ring
        · rw [hk, abs_of_nonpos h]
          have : (-y - -κ * x)^2 = (y - κ * x)^2 := by ring
          rw [this]; have : (-κ)^2 = κ^2 := by ring
          rw [this]; exact hg
    rw [hy'e]
    have hxr := abs_le.mp hx
    have hyr := abs_le.mp hy'b
    set p := (1 + r) / 2 with hp
    set c := (1 + k) / 2 with hc
    have hG : x^2 - 2*k*x*y' + y'^2 ≤ r^2 * (1 - k^2) := by nlinarith [hg']
    have hsum : (x + y')^2 ≤ 2 * r^2 * (1 + k) := by
      rcases hk1.eq_or_lt with h1 | h1
      · rw [h1]; nlinarith [hxr.1, hxr.2, hyr.1, hyr.2]
      · have h1' : 0 < 1 - k := by linarith
        have : (1 - k) * (x + y')^2 ≤ (1 - k) * (2 * r^2 * (1 + k)) := by
          nlinarith [sq_nonneg (x - y'), hG]
        exact le_of_mul_le_mul_left this h1'
    have hdiff : (x - y')^2 ≤ 2 * r^2 * (1 - k) := by
      have h1' : 0 < 1 + k := by linarith
      have : (1 + k) * (x - y')^2 ≤ (1 + k) * (2 * r^2 * (1 - k)) := by
        nlinarith [sq_nonneg (x + y'), hG, hk1, hk0, mul_nonneg (sub_nonneg.mpr hk1) (sq_nonneg (x+y'))]
      exact le_of_mul_le_mul_left this h1'
    have key := min_g_lem p c ((1 + x / r) / 2) ((1 + y' / r) / 2) (by rw [hp]; linarith)
      (by rw [hp]; linarith) (by rw [hc]; linarith) (by rw [hc]; linarith)
      (by have := (abs_le.mp (show |x / r| ≤ 1 by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hx)); linarith)
      (by have := (abs_le.mp (show |x / r| ≤ 1 by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hx)); linarith)
      (by have := (abs_le.mp (show |y' / r| ≤ 1 by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hy'b)); linarith)
      (by have := (abs_le.mp (show |y' / r| ≤ 1 by rw [abs_div, abs_of_pos hr, div_le_one hr]; exact hy'b)); linarith)
      ?_ ?_ ?_
    · have e1 : fp p ((1 + x / r) / 2) = WildeQIT.binaryEntropy ((1 + x) / 2) := by
        unfold fp; congr 1; rw [hp]; field_simp; ring
      have e2 : fp p ((1 + y' / r) / 2) = WildeQIT.binaryEntropy ((1 + y') / 2) := by
        unfold fp; congr 1; rw [hp]; field_simp; ring
      rw [e1, e2] at key; exact key
    · -- lower
      have hh : |(x + y') / (2 * r)| ≤ Real.sqrt c := by
        apply Real.abs_le_sqrt
        rw [div_pow, div_le_iff₀ (by positivity), hc]; nlinarith [hsum]
      have := (abs_le.mp hh).2
      have e : (1 + x / r) / 2 + (1 + y' / r) / 2 = 1 + (x + y') / (2 * r) := by field_simp; ring
      rw [e]; have := (abs_le.mp hh).1; linarith
    · have hh : |(x + y') / (2 * r)| ≤ Real.sqrt c := by
        apply Real.abs_le_sqrt
        rw [div_pow, div_le_iff₀ (by positivity), hc]; nlinarith [hsum]
      have e : (1 + x / r) / 2 + (1 + y' / r) / 2 = 1 + (x + y') / (2 * r) := by field_simp; ring
      rw [e]; have := (abs_le.mp hh).2; linarith
    · have hh : |(x - y') / (2 * r)| ≤ Real.sqrt (1 - c) := by
        apply Real.abs_le_sqrt
        rw [div_pow, div_le_iff₀ (by positivity), hc]; nlinarith [hdiff]
      have e : (1 + x / r) / 2 - (1 + y' / r) / 2 = (x - y') / (2 * r) := by field_simp; ring
      rw [e]; exact hh


lemma kappa_c (c : ℝ) : (1 + |2 * c - 1|) / 2 = max c (1 - c) := by
  rcases le_total c (1 - c) with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_right h]; ring
  · rw [abs_of_nonneg (by linarith), max_eq_left h]; ring

theorem solution (ρ : Mat2) (hρ : IsDensity ρ) (U V : MBasis) :
    WildeQIT.binaryEntropy
          ((Real.sqrt (2 * purity ρ - 1) * (2 * Real.sqrt (cmax U V) - 1) + 1) / 2)
        - ShadowTomography.QuantumLB.vnEntropy ρ
      ≤ relEntCoh U ρ + relEntCoh V ρ := by
  obtain ⟨hP, h0, h1⟩ := purity_facts ρ hρ
  set r := Real.sqrt (2 * purity ρ - 1) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1 : r ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    simpa [hr] using this
  obtain ⟨w1, w2, w3, w4⟩ := W_facts U V
  have hc0 : 0 ≤ overlap U V 0 0 := by unfold overlap; positivity
  have hc1 : overlap U V 0 0 ≤ 1 := by unfold overlap; nlinarith [sq_nonneg ‖(star (U : Mat2) * (V : Mat2)) 1 0‖]
  have hκ : |2 * overlap U V 0 0 - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have key := final_real r (2 * prob U ρ 0 - 1) (2 * prob V ρ 0 - 1) (2 * overlap U V 0 0 - 1)
    hr0 hr1 hκ (x_bound ρ hρ U) (x_bound ρ hρ V) (by rw [hr, Real.sq_sqrt h0]; exact gram_key ρ hρ U V)
  rw [kappa_c, ← cmax_eq] at key
  unfold relEntCoh
  rw [dephase_ent U ρ hρ, dephase_ent V ρ hρ, ent_rho ρ hρ, ← hr]
  have e1 : (1 + (2 * prob U ρ 0 - 1)) / 2 = prob U ρ 0 := by ring
  have e2 : (1 + (2 * prob V ρ 0 - 1)) / 2 = prob V ρ 0 := by ring
  rw [e1, e2] at key
  have f0 : fp ((1 + r) / 2) 0 = WildeQIT.binaryEntropy ((1 + r) / 2) := by
    unfold fp WildeQIT.binaryEntropy; ring_nf
  have f1 : fp ((1 + r) / 2) (Real.sqrt (cmax U V))
      = WildeQIT.binaryEntropy ((r * (2 * Real.sqrt (cmax U V) - 1) + 1) / 2) := by
    unfold fp; congr 1; ring
  rw [f0, f1] at key
  linarith
